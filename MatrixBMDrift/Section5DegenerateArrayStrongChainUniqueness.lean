module

public import MatrixBMDrift.Section5DegenerateArrayStrongChain
public import MatrixBMDrift.Section4RegulatorAgreement

/-! Same-basis pathwise uniqueness for the actual unperturbed array,
including the original individual contact regulators. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
namespace MatrixBMDrift

/-- Two unperturbed arrays on the same Brownian basis with the
same initial array have indistinguishable particle positions. -/
theorem degenerateStrong_array_pathwise_unique
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {P : Measure Ω} {X X' W LP UP LP' UP' : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W LP UP a (degenerateArrayDrift a b))
    (hRef' : IsReflectedHalfArray P X' W LP' UP' a (degenerateArrayDrift a b))
    (hStart : X 0 =ᵐ[P] X' 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω := by
  let : IsProbabilityMeasure P := hRef.1
  have hRows (k : ℕ) (hk : k < 2*n-1) :
      ∀ᵐ ω ∂P, ∀ t, halfArrayRowProcess X k t ω = halfArrayRowProcess X' k t ω := by
    induction k with
    | zero =>
      have hRegular : ScalarDiffusionRegularOn a (wideDrift a b (fun _ => 1)) (Ioi 0) := by
        simpa only [degenerateArray_wideDrift_one] using R
      have hModulus : YamadaWatanabe a (wideDrift a b (fun _ => 1)) := by
        simpa only [degenerateArray_wideDrift_one] using hYW
      exact section4General_supplied_bottom_agreement hn a b (fun _ _ => 1) (fun _ => 0)
        hRegular hModulus (degenerateArrayDrift_eq_levelDrift a b ▸ hRef)
        (degenerateArrayDrift_eq_levelDrift a b ▸ hRef') hStart
    | succ k ih =>
      have hLower := ih (by omega)
      have hGeom := hRef.2.2.2.2.2.2.2.1
      have hGeom' := hRef'.2.2.2.2.2.2.2.1
      by_cases hmod : k % 2 = 0
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        exact section4GeneralRow_agreement_of_supplied hRef hRef' hk (by omega)
          (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
          (by funext z; simp [degenerateArrayDrift])
          (InterlacingWallIndices.equal (m+1)) R.dual hYWD
          (hGeom.mono fun ω h t => (section4_equal_geometry X hm t ω (h.1 t)).2.2)
          (hGeom'.mono fun ω h t => (section4_equal_geometry X' hm t ω (h.1 t)).2.2)
          (hGeom.mono fun ω h => section4_equal_regulators X LP UP hm ω h.2.2)
          (hGeom'.mono fun ω h => section4_equal_regulators X' LP' UP' hm ω h.2.2)
          hStart hLower
      · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
        have hm : m+1 < n := by omega
        exact section4GeneralRow_agreement_of_supplied hRef hRef' hk (by omega)
          (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
          (by funext z; simp [degenerateArrayDrift,show (2*m+1+1)%2=0 by omega])
          (InterlacingWallIndices.unequal (m+1)) R hYW
          (hGeom.mono fun ω h t => (section4_unequal_geometry X hm t ω (h.1 t)).2.2)
          (hGeom'.mono fun ω h t => (section4_unequal_geometry X' hm t ω (h.1 t)).2.2)
          (hGeom.mono fun ω h => section4_unequal_regulators X LP UP hm ω h.2.2)
          (hGeom'.mono fun ω h => section4_unequal_regulators X' LP' UP' hm ω h.2.2)
          hStart hLower
  filter_upwards [ae_all_iff.mpr (fun k : Level n => hRows k.val k.isLt)] with ω hω t
  funext k i
  obtain ⟨k, hk⟩ := k
  obtain ⟨i, hi⟩ := i
  have he := congrFun (hω ⟨k,hk⟩ t) ⟨i,hi⟩
  simpa only [halfArrayRowProcess,halfArrayRow_of_lt _ _ hk] using he


/-- Same initial array and Brownian basis determine positions and both pushes. -/
theorem degenerateStrong_array_pathwise_unique_with_regulators
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {P : Measure Ω} {X Y W L U L' U' : Time → Ω → HalfArray n}
    (hX : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (hY : IsReflectedHalfArray P Y W L' U' a (degenerateArrayDrift a b))
    (hStart : X 0 =ᵐ[P] Y 0) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω ∧ L t ω = L' t ω ∧ U t ω = U' t ω := by
  have h := degenerateStrong_array_pathwise_unique hn R hYW hYWD hX hY hStart
  filter_upwards [h,hX.regulators_agree_of_positions hY h] with ω hp hk t
  exact ⟨hp t,hk t⟩

end MatrixBMDrift
