module

public import MatrixBMDrift.Section4SuppliedCanonicalRow
public import MatrixBMDrift.Section4CanonicalCausalReadout
public import MatrixBMDrift.Section4ArrayDriverBlocks
public import MatrixBMDrift.BesqKilledDualFamily
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import MatrixBMDrift.WideBesselCoefficients
public import MatrixBMDrift.UpstreamAdjacentLinks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! The local row equations of the supplied BESQ array give its actual
causal upper maps; only the bottom prefix factor remains explicit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- The actual supplied row equation supplies a Borel prefix map, in the
original finite row carriers and using its original full driver path. -/
theorem section4Row_upperPrefixReadout_of_supplied
    {Ω : Type*} [MeasurableSpace Ω] {n k l m r : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ} {β : ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus a b)
    (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hu : (k+2)/2 = m) (hd : (l+2)/2 = r+1) (hDrift : b ⟨k,hk⟩ = β)
    (walls : InterlacingWallIndices (Fin m) (Fin (r+1)))
    (R : ScalarDiffusionRegularOn a β (Ioi 0)) (hYW : YamadaWatanabe a β)
    (hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, walls.lower i = some j →
        section4Row X l hd t ω j ≤ section4Row X k hu t ω i) ∧
      (∀ i j, walls.upper i = some j →
        section4Row X k hu t ω i ≤ section4Row X l hd t ω j))
    (hPush : ∀ᵐ ω ∂P, ∀ i,
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.lower i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row Kplus k hu t ω i) ∧
      IsWallRegulator (fun t => section4Row X k hu t ω i)
        ((walls.upper i).map fun j t => section4Row X l hd t ω j)
        (fun t => section4Row Kminus k hu t ω i)) (T : Time) :
    ∃ G : (Iic T → HalfArrayRow l) × (HalfArrayRow k × (Time → HalfArrayRow k)) →
        Iic T → HalfArrayRow k,
      Measurable G ∧ ∀ᵐ ω ∂P,
        G ((fun s : Iic T => halfArrayRowProcess X l s.val ω),
          halfArrayRowProcess X k 0 ω,halfArrayDriverPath W k ω) =
          fun s : Iic T => halfArrayRowProcess X k s.val ω := by
  obtain ⟨V,hV,hRead,hSDER⟩ := section4Row_canonical_of_supplied hRef hk hl hu hd hDrift walls R hBounds hPush
  let : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hGeom := hRef.2.2.2.2.2.2.2.1
  let Val := ReflectedPathValues (Fin m) (Fin (r+1))
  let A : Set Val := {v | v.1.2 ∈ positiveChamber (r+1)}
  have hA : IsOpen A := by
    change IsOpen ((fun v : Val => v.1.2) ⁻¹' positiveChamber (r+1))
    rw [positiveChamber_eq_interiorStrictChamber]
    exact (isOpen_interiorStrictChamber isOpen_Ioi _).preimage (continuous_snd.comp continuous_fst)
  have hLowerA : ∀ᵐ f ∂P.map V, ∀ t, f t ∈ A := by
    apply (ae_map_iff hV.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hA.isLocallyClosed)).mpr
    filter_upwards [hRead,hGeom] with ω hRead hGeom t
    change (V ω t).1.2 ∈ positiveChamber (r+1)
    rw [hRead t]
    exact section4Row_positiveChamber X hl hd t ω (hGeom.1 t)
  let C : Set Val := {v |
    (∀ i j, walls.lower i = some j → v.1.2 j ≤ v.1.1 i) ∧
    (∀ i j, walls.upper i = some j → v.1.1 i ≤ v.1.2 j)}
  have hC : IsClosed C := by
    simp only [C,ofPred_and,ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
          ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
  have hInc : ∀ᵐ f ∂P.map V, ∀ t, f t ∈ C := by
    apply (ae_map_iff hV.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hC.isLocallyClosed)).mpr
    filter_upwards [hRead,hBounds] with ω hRead hBounds t
    change (∀ i j, walls.lower i = some j → (V ω t).1.2 j ≤ (V ω t).1.1 i) ∧
      (∀ i j, walls.upper i = some j → (V ω t).1.1 i ≤ (V ω t).1.2 j)
    rw [hRead t]
    exact hBounds t
  obtain ⟨ρ,L,_,_,hρ,hLip,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨F,hF,hFactor⟩ := section4_original_prefixUpperReadout_of_canonical R L 2 hLip hρ
    (fun z hz z' hz' _ => hNoise z hz z' hz') walls (P.map V) hSDER
    (hLowerA.mono fun _ h t => ⟨(h t).2,(h t).1⟩) hInc P V hV rfl
    (section4Row X k hu) (section4Row X l hd) (section4Row Kplus k hu)
    (section4Row Kminus k hu) (section4Row W k hu) hRead T
  let e := halfArrayRowEquiv hu
  let g := halfArrayRowEquiv hd
  let read (p : (Iic T → HalfArrayRow l) × (HalfArrayRow k × (Time → HalfArrayRow k))) :
      (Iic T → Row (r+1)) × (Row m × (Time → Row m)) :=
    ((fun s => g (p.1 s)),e p.2.1,(fun t => e (p.2.2 t)))
  have hRead' : Measurable read :=
    (Measurable.of_eval fun s => g.measurable.comp ((measurable_pi_apply s).comp measurable_fst)).prodMk
      ((e.measurable.comp measurable_snd.fst).prodMk
        (Measurable.of_eval fun t => e.measurable.comp ((measurable_pi_apply t).comp measurable_snd.snd)))
  let G p s := e.symm (F (read p) s)
  have hG : Measurable G := Measurable.of_eval fun s => e.symm.measurable.comp
    ((measurable_pi_apply s).comp (hF.comp hRead'))
  refine ⟨G,hG,?_⟩
  filter_upwards [hFactor] with ω hFactor
  funext s
  have h := congrFun hFactor s
  exact (congrArg e.symm h).trans (e.symm_apply_apply _)

/-- Every actual upper row of the supplied wide BESQ array has its local
causal prefix map from its lower row and its own initial state and driver. -/
theorem wideBesq_array_upperPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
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
    have hRate : 0 ≤ parameter (m+1) := hr0 ⟨m+1,hm⟩
    apply section4Row_upperPrefixReadout_of_supplied hRef (by omega) (by omega)
      (halfArrayRow_width_odd m) (halfArrayRow_width_even m)
      (β := wideBesqDualDrift ν (parameter (m+1)))
      (funext fun z => section4_levelDrift_odd hm (by omega) _ _ _ parameter z)
      (InterlacingWallIndices.equal (m+1)) (wideBesqDual_regularOn hν hRate)
      (yamadaWatanabe_wideBessel hν hRate).2
    · exact hGeom.mono fun ω h t =>
        ⟨(section4_equal_geometry X hm t ω (h.1 t)).2.2.1,
          (section4_equal_geometry X hm t ω (h.1 t)).2.2.2⟩
    · exact hGeom.mono fun ω h => section4_equal_regulators X Kplus Kminus hm ω h.2.2
  · obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2,by omega⟩
    have hm : m+1 < n := by omega
    have hRate : 0 ≤ parameter (m+1) := hr0 ⟨m+1,hm⟩
    simpa only [Nat.add_assoc, Nat.reduceAdd] using
      section4Row_upperPrefixReadout_of_supplied hRef (k := 2*m+2) (l := 2*m+1)
        (by omega) (by omega) (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m)
        (funext fun z => section4_levelDrift_next_even hm (by omega) _ _ _ parameter z)
        (InterlacingWallIndices.unequal (m+1)) (wideBesq_regularOn hν hRate)
        (yamadaWatanabe_wideBessel hν hRate).1
        (hGeom.mono fun ω h t =>
          ⟨(section4_unequal_geometry X hm t ω (h.1 t)).2.2.1,
            (section4_unequal_geometry X hm t ω (h.1 t)).2.2.2⟩)
        (hGeom.mono fun ω h => section4_unequal_regulators X Kplus Kminus hm ω h.2.2) T

/-- All upper causal maps are consequences of the supplied BESQ equations.
The only explicit causal input is the scalar bottom-row prefix factor. -/
def wideBesq_array_rowCausalMaps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (hBottom : ∀ T : Time,
      ∃ F : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Iic T → HalfArrayRow 0,
        Measurable F ∧ ∀ᵐ ω ∂P,
          F (halfArrayRowProcess X 0 0 ω,halfArrayDriverPath W 0 ω) =
            fun s : Iic T => halfArrayRowProcess X 0 s.val ω) :
    ∀ T : Time, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) T (2*n-2) := by
  intro T
  let upperFactor := fun k hk => wideBesq_array_upperPrefixReadout hν parameter hr0 hRef T k hk
  exact {
    bottom := (hBottom T).choose
    bottom_measurable := (hBottom T).choose_spec.1
    bottom_eq := (hBottom T).choose_spec.2
    upper := fun k hk => (upperFactor k hk).choose
    upper_measurable := fun k hk => (upperFactor k hk).choose_spec.1
    upper_eq := fun k hk => (upperFactor k hk).choose_spec.2 }

end MatrixBMDrift
