module

public import MatrixBMDrift.Section5DegenerateArrayEvolution
public import MatrixBMDrift.Section4GeneralStrongCausal

/-! The original supplied degenerate equations give all causal maps.
Only the coefficients and Yamada–Watanabe conditions enter this adapter;
there is no specialization of a strict-rate determinant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Multilevel
namespace MatrixBMDrift

@[simp] theorem degenerateArray_wideDrift_one (a b : ℝ → ℝ) :
    wideDrift a b (fun _ => 1) = b := by
  funext x
  simp [wideDrift]

/-- Equation (43), with the paper's odd levels indexed from zero. -/
def degenerateArrayDrift {n : ℕ} (a b : ℝ → ℝ) (k : Level n) (x : ℝ) : ℝ :=
  if k.val % 2 = 0 then b x else deriv a x-b x

/-- The general local equation API accepts the constant eigenfunction one.
This concerns only coefficients, and invokes no determinant or rate-order theorem. -/
theorem degenerateArrayDrift_eq_levelDrift {n : ℕ} (a b : ℝ → ℝ) :
    degenerateArrayDrift (n := n) a b =
      levelDrift a b (fun _ _ => 1) (gibbsRatePrefix (fun _ => 0) n) := by
  funext k x
  have hk := k.isLt
  have hi : k.val/2+k.val%2 < n := by omega
  simp [degenerateArrayDrift,levelDrift,hi,wideDrift]

/-- Recover the autonomous scalar bottom from its original state and driver. -/
theorem degenerateArray_bottomPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (T : Time) :
    ∃ F : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Iic T → HalfArrayRow 0,
      Measurable F ∧ ∀ᵐ ω ∂P,
        F (halfArrayRowProcess X 0 0 ω,halfArrayDriverPath W 0 ω) =
          fun s : Iic T => halfArrayRowProcess X 0 s.val ω := by

  obtain ⟨V, hV, hRead, hSDER⟩ := section4General_bottom_canonical hn a b (fun _ _ => 1) (fun _ => 0)
    (by rw [degenerateArray_wideDrift_one]; exact R) (degenerateArrayDrift_eq_levelDrift a b ▸ hRef)
  simp only [degenerateArray_wideDrift_one] at hSDER
  let : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let Y := section4Row X 0 (halfArrayRow_width_even 0)
  let B := section4Row W 0 (halfArrayRow_width_even 0)
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ => 0
  have hGeom := (ae_map_iff hV.aemeasurable
    (measurableSet_section4CanonicalAdmissibleWalls section4BottomNoWalls)).mpr
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
  obtain ⟨ρ, L, _, _, hρ, hLip, hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨F, hF, hEq⟩ := section4_original_prefixUpperReadout_of_canonical
    R L 2 hLip hρ (fun z hz z' hz' _ => hNoise z hz z' hz')
    section4BottomNoWalls (P.map V) hSDER
      (hGeom.mono fun _ h t => ⟨(h.1 t).2, (h.1 t).1⟩) (hGeom.mono fun _ h => h.2)
      P V hV rfl Y lower push push B hRead T
  let e := halfArrayRowEquiv (halfArrayRow_width_even 0)
  let read (p : HalfArrayRow 0 × (Time → HalfArrayRow 0)) :
      (Iic T → Row 1) × (Row 1 × (Time → Row 1)) :=
    (fun _ _ => 1, e p.1, fun s => e (p.2 s))
  have hRead' : Measurable read := measurable_const.prodMk
    ((e.measurable.comp measurable_fst).prodMk
      (Measurable.of_eval fun s => e.measurable.comp ((measurable_pi_apply s).comp measurable_snd)))
  refine ⟨fun p s => e.symm (F (read p) s),
    Measurable.of_eval fun s => e.symm.measurable.comp ((measurable_pi_apply s).comp (hF.comp hRead')),
    ?_⟩
  filter_upwards [hEq] with ω hEq
  funext s
  exact (congrArg e.symm (congrFun hEq s)).trans (e.symm_apply_apply _)


/-- Every original upper row has its Borel local causal readout. -/
theorem degenerateArray_upperPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (T : Time) (k : ℕ) (hk : k < 2*n-2) :
    ∃ G : (Iic T → HalfArrayRow k) × (HalfArrayRow (k+1) × (Time → HalfArrayRow (k+1))) →
        Iic T → HalfArrayRow (k+1),
      Measurable G ∧ ∀ᵐ ω ∂P,
        G ((fun s : Iic T => halfArrayRowProcess X k s.val ω),
          halfArrayRowProcess X (k+1) 0 ω,halfArrayDriverPath W (k+1) ω) =
          fun s : Iic T => halfArrayRowProcess X (k+1) s.val ω := by
  have hGeom := hRef.2.2.2.2.2.2.2.1
  by_cases hmod : k % 2 = 0
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m := ⟨k/2,by omega⟩
    have hm : m+1 < n := by omega
    apply section4Row_upperPrefixReadout_of_supplied hRef (by omega) (by omega)
      (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
      (β := fun z => deriv a z-b z)
      (by funext z; simp [degenerateArrayDrift, show (2*m+1)%2≠0 by omega])
      (InterlacingWallIndices.equal (m+1)) R.dual hYWD
    · exact hGeom.mono fun ω h t =>
        ⟨(section4_equal_geometry X hm t ω (h.1 t)).2.2.1,
          (section4_equal_geometry X hm t ω (h.1 t)).2.2.2⟩
    · exact hGeom.mono fun ω h => section4_equal_regulators X Kplus Kminus hm ω h.2.2
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
    have hm : m+1 < n := by omega
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      section4Row_upperPrefixReadout_of_supplied hRef (k := 2*m+2) (l := 2*m+1)
        (by omega) (by omega) (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
        (β := b) (by funext z; simp [degenerateArrayDrift, show (2*m+2)%2=0 by omega])
        (InterlacingWallIndices.unequal (m+1)) R hYW
        (hGeom.mono fun ω h t =>
          ⟨(section4_unequal_geometry X hm t ω (h.1 t)).2.2.1,
            (section4_unequal_geometry X hm t ω (h.1 t)).2.2.2⟩)
        (hGeom.mono fun ω h => section4_unequal_regulators X Kplus Kminus hm ω h.2.2) T

/-- All causal maps are witnessed by the supplied equation and original drivers. -/
def degenerateArray_rowCausalMaps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a (degenerateArrayDrift a b))
    (T : Time) : RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) T (2*n-2) := by
  let bottomFactor := degenerateArray_bottomPrefixReadout hn R hYW hRef T
  let upperFactor := fun k hk => degenerateArray_upperPrefixReadout R hYW hYWD hRef T k hk
  exact {
    bottom := bottomFactor.choose
    bottom_measurable := bottomFactor.choose_spec.1
    bottom_eq := bottomFactor.choose_spec.2
    upper := fun k hk => (upperFactor k hk).choose
    upper_measurable := fun k hk => (upperFactor k hk).choose_spec.1
    upper_eq := fun k hk => (upperFactor k hk).choose_spec.2 }

end MatrixBMDrift
