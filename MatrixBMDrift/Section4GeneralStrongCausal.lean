module

public import MatrixBMDrift.Section4GeneralStrongUniqueness
public import MatrixBMDrift.Section4ArrayCausalMaps

/-! Causal readouts of supplied general Section 4 arrays on their actual
initial states and original Brownian drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Recover the supplied bottom history from its actual initial state
and Brownian driver alone. -/
theorem section4General_array_bottomPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (T : Time) :
    ∃ F : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Iic T → HalfArrayRow 0,
      Measurable F ∧ ∀ᵐ ω ∂P,
        F (halfArrayRowProcess X 0 0 ω, halfArrayDriverPath W 0 ω) =
          fun s : Iic T => halfArrayRowProcess X 0 s.val ω := by
  let R := hcoef.wideDrift_regularOn (hrD ⟨0,hn⟩) (hr0 ⟨0,hn⟩) hI
  obtain ⟨V, hV, hRead, hSDER⟩ := section4General_bottom_canonical hn D.a D.b D.eigenfunction parameter R hRef
  let : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let Y := section4Row X 0 (halfArrayRow_width_even 0)
  let B := section4Row W 0 (halfArrayRow_width_even 0)
  let lower : Time → Ω → Row 1 := fun _ _ _ => 1
  let push : Time → Ω → Row 1 := fun _ _ => 0
  have hGeom := (ae_map_iff hV.aemeasurable
    (measurableSet_section4CanonicalAdmissibleWalls section4BottomNoWalls)).mpr
    (section4_bottom_canonical_geometry (hRead.mono fun ω h t => by rw [h t]))
  obtain ⟨ρ, L, _, _, hρ, hLip, hNoise⟩ := (hYW ⟨0,hn⟩).1.pinnedCompatibility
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

/-- Every actual upper row of the supplied wide BESQ array has its local
causal prefix map from its lower row and its own initial state and driver. -/
theorem section4General_array_upperPrefixReadout
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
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
      (β := fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction (parameter (m+1))) z)
      (funext fun z => section4_levelDrift_odd hm (by omega) _ _ _ parameter z)
      (InterlacingWallIndices.equal (m+1)) (hcoef.wideDrift_regularOn (hrD ⟨m+1,hm⟩) hRate hI).dual
      (hYW ⟨m+1,hm⟩).2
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
        (InterlacingWallIndices.unequal (m+1)) (hcoef.wideDrift_regularOn (hrD ⟨m+1,hm⟩) hRate hI)
        (hYW ⟨m+1,hm⟩).1
        (hGeom.mono fun ω h t =>
          ⟨(section4_unequal_geometry X hm t ω (h.1 t)).2.2.1,
            (section4_unequal_geometry X hm t ω (h.1 t)).2.2.2⟩)
        (hGeom.mono fun ω h => section4_unequal_regulators X Kplus Kminus hm ω h.2.2) T

/-- All upper causal maps are consequences of the supplied BESQ equations.
The only explicit causal input is the scalar bottom-row prefix factor. -/
def section4General_array_rowCausalMaps
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (parameter : ℕ → ℝ) (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Kplus Kminus : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (hBottom : ∀ T : Time,
      ∃ F : HalfArrayRow 0 × (Time → HalfArrayRow 0) → Iic T → HalfArrayRow 0,
        Measurable F ∧ ∀ᵐ ω ∂P,
          F (halfArrayRowProcess X 0 0 ω,halfArrayDriverPath W 0 ω) =
            fun s : Iic T => halfArrayRowProcess X 0 s.val ω) :
    ∀ T : Time, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) T (2*n-2) := by
  intro T
  let upperFactor := fun k hk => section4General_array_upperPrefixReadout D hI hcoef parameter hr0 hrD hYW hRef T k hk
  exact {
    bottom := (hBottom T).choose
    bottom_measurable := (hBottom T).choose_spec.1
    bottom_eq := (hBottom T).choose_spec.2
    upper := fun k hk => (upperFactor k hk).choose
    upper_measurable := fun k hk => (upperFactor k hk).choose_spec.1
    upper_eq := fun k hk => (upperFactor k hk).choose_spec.2 }

end MatrixBMDrift
