module

public import MatrixBMDrift.BesqSection4EqualSupplied
public import MatrixBMDrift.BesqSection4UnequalSupplied
public import MatrixBMDrift.Section4SuppliedCanonicalRow
public import MatrixBMDrift.Section4PathDriverGlue

/-! The two alternating adjacent laws of an actual supplied wide BESQ
half-array, including the initial Gibbs readout and fresh drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

theorem orderedParametersBelow_finite_prefix {n : ℕ} (parameter : ℕ → ℝ)
    (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (m : ℕ) (hm : m+1 < n) :
    orderedParametersBelow (gibbsRatePrefix parameter (m+1)) (parameter (m+1)) := by
  refine ⟨hr0 ⟨m+1, hm⟩, ?_, ?_⟩
  · intro i j hij
    exact hrate (show (⟨i.val, i.isLt.trans hm⟩ : Fin n) < ⟨j.val, j.isLt.trans hm⟩ from hij)
  · intro i
    exact ⟨hr0 ⟨i.val, i.isLt.trans hm⟩,
      hrate (show (⟨i.val, i.isLt.trans hm⟩ : Fin n) < ⟨m+1, hm⟩ from i.isLt)⟩

theorem section4Row_driver_indep {Ω : Type*} [MeasurableSpace Ω]
    {n k r : ℕ} {P : Measure Ω} {W : Time → Ω → HalfArray n}
    (hInd : iIndepFun (fun (j : Particle n) ω t => W t ω j.1 j.2) P)
    (hk : k < 2*n-1) (h : (k+2)/2 = r) :
    iIndepFun (fun (i : Fin r) ω t => section4Row W k h t ω i) P := by
  have hinj : Function.Injective (section4Particle hk h) := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun p : Particle n => p.2.val) hij
  simpa only [section4Row_apply W hk h, Function.comp_def] using hInd.precomp hinj

/-- Read the equal-width BESQ projection and posterior on the original array space. -/
theorem wideBesq_supplied_even_adjacent_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (ha : D.a = fun x => 2*x) (hb : D.b = fun _ => 2*(ν+1))
    (hp : D.p = besqDensity ν) (hψ : D.eigenfunction = besselPhi ν)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun x => 2*x)
      (levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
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
      (dualConditionedDensity D (wideBesqKilledDualDensity hν (hr0 ⟨m+1, hm⟩))
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) ∧
    HasTwoLevelHistoryLaw P lower upper
      (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
  dsimp only
  let θ := parameter (m+1)
  let rate := gibbsRatePrefix parameter (m+1)
  have hBelow := orderedParametersBelow_finite_prefix parameter hrate hr0 m hm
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
  have hDrift : levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν)
      (gibbsRatePrefix parameter n) ⟨(2*m+1), hK⟩ =
      wideBesqDualDrift ν θ :=
    funext fun x => section4_levelDrift_odd hm hK _ _ _ parameter x
  obtain ⟨V, hV, hRead, hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_odd m) (halfArrayRow_width_even m) hDrift w (wideBesqDual_regularOn hν hBelow.1) hBounds hPush
  have hResult := wideBesqEqual_projection_and_history_of_record hν rate hBelow
    D ha hb hp hψ M₀ hM₀ P low up driver pushesL pushesU L hLo hAut hDensity hInit
    (fun t => measurable_section4Row X _ (hXm t)) (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_odd m)) hFresh hBounds V hV hRead hSDER
  exact hResult

/-- Read the unequal-width BESQ projection and posterior on the original array space. -/
theorem wideBesq_supplied_odd_adjacent_law
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {ν : ℝ} (hν : 0 ≤ ν)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (ha : D.a = fun x => 2*x) (hb : D.b = fun _ => 2*(ν+1))
    (hp : D.p = besqDensity ν) (hψ : D.eigenfunction = besselPhi ν)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W Kplus Kminus : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W Kplus Kminus (fun x => 2*x)
      (levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν) (gibbsRatePrefix parameter n)))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)
    (C : ∀ t, RowCausalMaps P (halfArrayRowProcess X) (halfArrayDriverPath W) t (2*n-2))
    (m : ℕ) (hm : m+1 < n) (L : MarkovSemigroup (Row (m+1)))
    (hLower : HasMarkovLaw P (section4Row X (2*m+1) (halfArrayRow_width_odd m)) L)
    (hDensity : HasInteriorDensity L (dualConditionedDensity D (wideBesqKilledDualDensity hν (hr0 ⟨m+1, hm⟩))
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
  have hDrift : levelDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν)
      (gibbsRatePrefix parameter n) ⟨(2*m+2), hK⟩ =
      wideDrift (fun x => 2*x) (fun _ => 2*(ν+1)) (besselPhi ν θ) :=
    funext fun x => section4_levelDrift_next_even hm hK _ _ _ parameter x
  obtain ⟨V, hV, hRead, hSDER⟩ := section4Row_canonical_of_supplied hRef hK hL
    (halfArrayRow_width_even (m+1)) (halfArrayRow_width_odd m) hDrift w (wideBesq_regularOn hν hBelow.1) hBounds hPush
  have hResult := wideBesqUnequal_projection_and_history_of_record hν rate hBelow
    D ha hb hp hψ M₀ hM₀ P low up driver pushesL pushesU L hLo hAut hDensity hInit
    (fun t => measurable_section4Row X _ (hXm t)) (fun t => measurable_section4Row X _ (hXm t))
    (section4Row_driver_indep hDriverInd hK (halfArrayRow_width_even (m+1))) hFresh hBounds V hV hRead hSDER
  rw [show appendParameter rate θ = gibbsRatePrefix parameter (m+2) from
    gibbsRatePrefix_append parameter (m+1)] at hResult
  exact hResult

end MatrixBMDrift
