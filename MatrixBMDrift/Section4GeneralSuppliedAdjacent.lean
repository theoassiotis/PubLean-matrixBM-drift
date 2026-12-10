module

public import MatrixBMDrift.Section4GeneralEqualSupplied
public import MatrixBMDrift.Section4GeneralUnequalSupplied
public import MatrixBMDrift.Section4BesqSuppliedAdjacent

/-! The two general adjacent history laws on the actual supplied array space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Read the equal-width general projection and posterior on the original array space. -/
theorem section4General_supplied_even_adjacent_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n, let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (m : ℕ) (hm : m+1 < n) (L : MarkovSemigroup (Row (m+1)))
    (hLower : HasMarkovLaw P (section4Row X (2*m) (halfArrayRow_width_even m)) L)
    (hDensity : HasInteriorDensity L (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+1)))) :
    let lower := section4Row X (2*m) (halfArrayRow_width_even m)
    let upper := section4Row X (2*m+1) (halfArrayRow_width_odd m)
    HasTwoLevelProjection P lower upper (P.map (upper 0))
      (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))
      (dualConditionedDensity D (dualP (parameter (m+1)))
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) ∧
    HasTwoLevelHistoryLaw P lower upper
      (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  dsimp only
  let θ := parameter (m+1)
  let rate := gibbsRatePrefix parameter (m+1)
  have hBelow := orderedParametersBelow_finite_prefix parameter hrate hr0 m hm
  have hCommon : commonTwoLevelAssumptions D rate θ (dualP θ) :=
    ⟨hI,hcoef,hzero,hentrance,hBelow,
      (fun i => hrD ⟨i.val,i.isLt.trans hm⟩),hrD ⟨m+1,hm⟩,
      (hYW ⟨m+1,hm⟩).1,(hYW ⟨m+1,hm⟩).2,hdual ⟨m+1,hm⟩⟩
  let low := section4Row X (2*m) (halfArrayRow_width_even m)
  let up := section4Row X (2*m+1) (halfArrayRow_width_odd m)
  let driver := section4Row W (2*m+1) (halfArrayRow_width_odd m)
  let pushesL := section4Row Kplus (2*m+1) (halfArrayRow_width_odd m)
  let pushesU := section4Row Kminus (2*m+1) (halfArrayRow_width_odd m)
  have hK : (2*m+1) < 2*n-1 := by omega
  have hL : (2*m) < 2*n-1 := by omega
  let w := InterlacingWallIndices.equal (m+1)
  have hR := hRef
  obtain ⟨_, hW, hX₀, _, hDriverInd, _, hAdapt, hGeom, _⟩ := hR
  have hXm (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hLo : ∀ᵐ ω ∂P, Continuous (fun t => low t ω) ∧
      ∀ t, low t ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => ⟨continuous_section4Row X hL _ ω h.2.1,
      fun t => (section4_equal_geometry X hm t ω (h.1 t)).1⟩
  have hUp0 : ∀ᵐ ω ∂P, up 0 ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => (section4_equal_geometry X hm 0 ω (h.1 0)).2.1
  let M₀ := P.map (up 0)
  let : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row X _ (hXm 0)).aemeasurable).mpr inferInstance
  have hM₀ : M₀ (positiveChamber (m+1))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+1) :=
      (ae_map_iff (measurable_section4Row X _ (hXm 0)).aemeasurable
        (measurableSet_positiveChamber (m+1))).mpr hUp0
    exact ae_iff.mp hAE
  have hInit := finiteGibbs_initial_even_twoLevelLaw hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P X hX₀ M hM hLaw m hm hUp0
  obtain ⟨hAut, hFresh₀⟩ := finiteGibbs_adjacent_autonomy_reindexed hn
    D hI hcoef hzero hentrance parameter hrate hr0 hrD P X W Kplus Kminus _ _ hRef
    M hM hLaw C (2*m) (by omega) (halfArrayRowEquiv (halfArrayRow_width_even m)) (halfArrayRowEquiv (halfArrayRow_width_odd m)) L hLower
  have hFresh : IndepFun (fun ω => ((fun t => low t ω), up 0 ω)) (fun ω t => driver t ω) P :=
    hFresh₀.symm.comp measurable_swap measurable_id
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i = some j → low t ω j ≤ up t ω i) ∧
      (∀ i j, w.upper i = some j → up t ω i ≤ low t ω j) :=
    hGeom.mono fun ω h t => (section4_equal_geometry X hm t ω (h.1 t)).2.2
  have hPush := hGeom.mono fun ω h => section4_equal_regulators X Kplus Kminus hm ω h.2.2
  have hDrift : levelDrift D.a D.b D.eigenfunction
      (gibbsRatePrefix parameter n) ⟨(2*m+1), hK⟩ =
      (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction θ) z) :=
    funext fun x => section4_levelDrift_odd hm hK _ _ _ parameter x
  obtain ⟨V, hV, hRead, hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_odd m) (halfArrayRow_width_even m) hDrift w hCommon.dual_regularOn hBounds hPush
  have hResult := hCommon.equal_projection_and_history_of_record M₀ hM₀ P low up driver pushesL pushesU L hLo hAut hDensity hInit
    (fun t => measurable_section4Row X _ (hXm t)) (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_odd m)) hFresh hBounds V hV hRead hSDER
  exact hResult

/-- Read the unequal-width general projection and posterior on the original array space. -/
theorem section4General_supplied_odd_adjacent_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n, let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus D.a
      (levelDrift D.a D.b D.eigenfunction (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (m : ℕ) (hm : m+1 < n) (L : MarkovSemigroup (Row (m+1)))
    (hLower : HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m)) L)
    (hDensity : HasInteriorDensity L (dualConditionedDensity D (dualP (parameter (m+1)))
      (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) :
    let lower := section4Row X (2*m+1) (halfArrayRow_width_odd m)
    let upper := section4Row X (2*m+2) (halfArrayRow_width_even (m+1))
    HasTwoLevelProjection P lower upper (P.map (upper 0))
      (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))
      (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+2))) ∧
    HasTwoLevelHistoryLaw P lower upper
      (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  dsimp only
  let θ := parameter (m+1)
  let rate := gibbsRatePrefix parameter (m+1)
  have hBelow := orderedParametersBelow_finite_prefix parameter hrate hr0 m hm
  have hCommon : commonTwoLevelAssumptions D rate θ (dualP θ) :=
    ⟨hI,hcoef,hzero,hentrance,hBelow,
      (fun i => hrD ⟨i.val,i.isLt.trans hm⟩),hrD ⟨m+1,hm⟩,
      (hYW ⟨m+1,hm⟩).1,(hYW ⟨m+1,hm⟩).2,hdual ⟨m+1,hm⟩⟩
  let low := section4Row X (2*m+1) (halfArrayRow_width_odd m)
  let up := section4Row X (2*m+2) (halfArrayRow_width_even (m+1))
  let driver := section4Row W (2*m+2) (halfArrayRow_width_even (m+1))
  let pushesL := section4Row Kplus (2*m+2) (halfArrayRow_width_even (m+1))
  let pushesU := section4Row Kminus (2*m+2) (halfArrayRow_width_even (m+1))
  have hK : (2*m+2) < 2*n-1 := by omega
  have hL : (2*m+1) < 2*n-1 := by omega
  let w := InterlacingWallIndices.unequal (m+1)
  have hR := hRef
  obtain ⟨_, hW, hX₀, _, hDriverInd, _, hAdapt, hGeom, _⟩ := hR
  have hXm (t : Time) : Measurable (X t) := (hAdapt t).1.mono
    (sup_le (naturalPast_le W hW t) hX₀.comap_le) le_rfl
  have hLo : ∀ᵐ ω ∂P, Continuous (fun t => low t ω) ∧
      ∀ t, low t ω ∈ positiveChamber (m+1) :=
    hGeom.mono fun ω h => ⟨continuous_section4Row X hL _ ω h.2.1,
      fun t => (section4_unequal_geometry X hm t ω (h.1 t)).1⟩
  have hUp0 : ∀ᵐ ω ∂P, up 0 ω ∈ positiveChamber (m+2) :=
    hGeom.mono fun ω h => (section4_unequal_geometry X hm 0 ω (h.1 0)).2.1
  let M₀ := P.map (up 0)
  let : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row X _ (hXm 0)).aemeasurable).mpr inferInstance
  have hM₀ : M₀ (positiveChamber (m+2))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+2) :=
      (ae_map_iff (measurable_section4Row X _ (hXm 0)).aemeasurable
        (measurableSet_positiveChamber (m+2))).mpr hUp0
    exact ae_iff.mp hAE
  have hInit := finiteGibbs_initial_odd_twoLevelLaw hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P X hX₀ M hM hLaw m hm hUp0
  obtain ⟨hAut, hFresh₀⟩ := finiteGibbs_adjacent_autonomy_reindexed hn
    D hI hcoef hzero hentrance parameter hrate hr0 hrD P X W Kplus Kminus _ _ hRef
    M hM hLaw C (2*m+1) (by omega) (halfArrayRowEquiv (halfArrayRow_width_odd m)) (halfArrayRowEquiv (halfArrayRow_width_even (m+1))) L hLower
  have hFresh : IndepFun (fun ω => ((fun t => low t ω), up 0 ω)) (fun ω t => driver t ω) P :=
    hFresh₀.symm.comp measurable_swap measurable_id
  have hBounds : ∀ᵐ ω ∂P, ∀ t,
      (∀ i j, w.lower i = some j → low t ω j ≤ up t ω i) ∧
      (∀ i j, w.upper i = some j → up t ω i ≤ low t ω j) :=
    hGeom.mono fun ω h t => (section4_unequal_geometry X hm t ω (h.1 t)).2.2
  have hPush := hGeom.mono fun ω h => section4_unequal_regulators X Kplus Kminus hm ω h.2.2
  have hDrift : levelDrift D.a D.b D.eigenfunction
      (gibbsRatePrefix parameter n) ⟨(2*m+2), hK⟩ =
      wideDrift D.a D.b (D.eigenfunction θ) :=
    funext fun x => section4_levelDrift_next_even hm hK _ _ _ parameter x
  obtain ⟨V, hV, hRead, hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m) hDrift w hCommon.primal_regularOn hBounds hPush
  have hResult := generalUnequal_projection_and_history_of_record hCommon M₀ hM₀ P low up driver pushesL pushesU L hLo hAut hDensity hInit
    (fun t => measurable_section4Row X _ (hXm t)) (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_even (m+1))) hFresh hBounds V hV hRead hSDER
  rw [show appendParameter rate θ = gibbsRatePrefix parameter (m+2) from
    gibbsRatePrefix_append parameter (m+1)] at hResult
  exact hResult

end MatrixBMDrift
