module

public import MatrixBMDrift.Section4StrongBesqParityInputs
public import MatrixBMDrift.Section4GeneralStrongStates

/-! Construct each actual adjacent row from its original initial data,
its fresh drivers, and the law and causal factor of the preceding row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

section Steps

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (parameter : ℕ → ℝ) (hrate : StrictMono (gibbsRatePrefix parameter n))
    (hr0 : ∀ i : Fin n, 0 ≤ parameter i.val)
    (hrD : ∀ i : Fin n, D.IsAdmissibleAt (parameter i.val))
    (hYW : ∀ i : Fin n,
      let b := wideDrift D.a D.b (D.eigenfunction (parameter i.val))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hDual : ∀ i : Fin n, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (parameter i.val))) (dualP (parameter i.val)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → HalfArray n) (W : Time → Ω → HalfArray n)
    (hZ : Measurable Z) (hW : ∀ t, Measurable (W t))
    (hB : ∀ j : Particle n, IsBrownianReal (fun t ω => W t ω j.1 j.2) P)
    (hInd : iIndepFun (fun j : Particle n => fun ω t => W t ω j.1 j.2) P)
    (hFresh : IndepFun Z (fun ω t => W t ω) P)
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map Z = gibbsLaw hn D.a D.b D.eigenfunction (gibbsRatePrefix parameter n) M)

local notation "F₀" => halfArrayDriverFiltration W Z hW hZ
local notation "ℱ" => section4StrongBesqBasis P W Z hW hZ
local notation "Zp" => (fun (_ : Time) => Z)

include hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hDual
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- Construct the equal-width step on the original array basis. -/
theorem section4GeneralStrong_construct_equal
    (m : ℕ) (hm : m+1 < n)
    (Y : Time → Ω → HalfArrayRow (2*m)) (hYraw : StronglyAdapted F₀ Y)
    (hY0 : Y 0 = fun ω => halfArrayRow (Z ω) (2*m))
    (hGeom : ∀ᵐ ω ∂P,
      Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_even m) (Y t ω)) ∧
      ∀ t, halfArrayRowEquiv (halfArrayRow_width_even m) (Y t ω) ∈ positiveChamber (m+1))
    (L : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (Y t ω)) L)
    (hDensity : HasInteriorDensity L (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+1))))
    (hPath : ∃ read : (HalfArrayRow (2*m) × LowerRows HalfArrayRow (2*m)) ×
        DriverPrefix (fun j => Time → HalfArrayRow j) (2*m) → Time → HalfArrayRow (2*m),
      Measurable read ∧ (fun ω => read ((halfArrayRow (Z ω) (2*m),
        lowerRowsAt (halfArrayRowProcess Zp) 0 (2*m) ω),
        driverPrefixAt (halfArrayDriverPath W) (2*m) ω)) =ᵐ[P] (fun ω t => Y t ω)) :
    Nonempty (Section4GeneralStrongTypedStep P F₀
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_even m) (Y t ω))
      (section4Row Zp (2*m+1) (halfArrayRow_width_odd m) 0) (section4Row W (2*m+1) (halfArrayRow_width_odd m))
      D.a (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction (parameter (m+1))) z) (InterlacingWallIndices.equal (m+1))
      (dualConditionedDensity D (dualP (parameter (m+1)))
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1)))) := by
  let e := halfArrayRowEquiv (halfArrayRow_width_even m)
  let low := fun t ω => e (Y t ω)
  let up0 := section4Row Zp (2*m+1) (halfArrayRow_width_odd m) 0
  let upW := section4Row W (2*m+1) (halfArrayRow_width_odd m)
  let B (i : Fin (m+1)) (t : Time) (ω : Ω) := upW t ω i
  have hk : (2*m+1) < 2*n-1 := by omega
  have hR := orderedParametersBelow_finite_prefix parameter hrate hr0 m hm
  have hCommon : commonTwoLevelAssumptions D (gibbsRatePrefix parameter (m+1))
      (parameter (m+1)) (dualP (parameter (m+1))) :=
    ⟨hI,hcoef,hzero,hentrance,hR,(fun i => hrD ⟨i.val,i.isLt.trans hm⟩),
      hrD ⟨m+1,hm⟩,(hYW ⟨m+1,hm⟩).1,(hYW ⟨m+1,hm⟩).2,hDual ⟨m+1,hm⟩⟩
  have hYra : StronglyAdapted F₀ low := fun t =>
    (e.measurable.comp (hYraw t).measurable).stronglyMeasurable
  have hYA : StronglyAdapted ℱ low := fun t =>
    (hYra t).mono (section4StrongBesqBasis_raw_le P W Z hW hZ t)
  have hZa : Measurable[F₀ 0] Z := Measurable.of_comap_le le_sup_right
  have hLabelRa : Measurable[F₀ 0] up0 := measurable_section4Row Zp _ hZa
  have hLabel : StronglyMeasurable[ℱ 0] up0 :=
    (hLabelRa.mono (section4StrongBesqBasis_raw_le P W Z hW hZ 0) le_rfl).stronglyMeasurable
  have hWa : StronglyAdapted F₀ upW := by
    intro t
    have hm : Measurable[naturalPast W t] (W t) := measurable_naturalPast W le_rfl
    exact (measurable_section4Row W _ (hm.mono
      (show naturalPast W t ≤ F₀ t from le_sup_left) le_rfl)).stronglyMeasurable
  have hBrown (i : Fin (m+1)) : IsBrownianReal (B i) P := by
    simpa only [B,upW,section4Row_apply W hk] using hB (section4Particle hk (halfArrayRow_width_odd m) i)
  have hBa (i : Fin (m+1)) : StronglyAdapted ℱ (B i) := by
    intro t
    exact (continuous_apply i).comp_stronglyMeasurable
      ((hWa t).mono (section4StrongBesqBasis_raw_le P W Z hW hZ t))
  have hind (i : Fin (m+1)) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P := by
    simpa only [B,upW,section4Row_apply W hk] using
      section4StrongBesqBasis_increment_indep W Z hW hZ hB hInd hFresh (section4Particle hk (halfArrayRow_width_odd m) i) hst
  have hBI : iIndepFun (fun (i : Fin (m+1)) ω t => B i t ω) P :=
    section4Row_driver_indep hInd hk (halfArrayRow_width_odd m)
  have hInitial := finiteGibbs_initial_inHalfArray hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Zp hZ M hLaw
  have hStart : ∀ᵐ ω ∂P, up0 ω ∈ positiveChamber (m+1) ∧
      InterlacingDiffusions.equalInterlaces (up0 ω) (low 0 ω) := by
    filter_upwards [hInitial] with ω hω
    have g := section4_equal_geometry Zp hm 0 ω hω
    have hEq : low 0 ω = section4Row Zp (2*m) (halfArrayRow_width_even m) 0 ω := by
      simp only [low,hY0]
      rfl
    rw [hEq]
    exact ⟨g.2.1,InterlacingWallIndices.equalInterlaces_of_incidence _ _ g.2.2.1 g.2.2.2⟩
  have hUpPos := hStart.mono fun _ h => h.1
  let M₀ := P.map up0
  let : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row Zp _ hZ).aemeasurable).mpr inferInstance
  have hSupport : M₀ (positiveChamber (m+1))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+1) :=
      (ae_map_iff (measurable_section4Row Zp _ hZ).aemeasurable
        (measurableSet_positiveChamber (m+1))).mpr hUpPos
    exact ae_iff.mp hAE
  have hInitPair := finiteGibbs_initial_even_twoLevelLaw hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Zp hZ M hM hLaw m hm hUpPos
  have hInit : P.map (fun ω => (low 0 ω,up0 ω)) =
      twoLevelLaw M₀ (equalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
    refine (congrArg (fun f => P.map f) ?_).trans hInitPair
    funext ω
    change (e (Y 0 ω),up0 ω) = (e (halfArrayRow (Z ω) (2*m)),up0 ω)
    rw [hY0]
  obtain ⟨hAut,hFreshNew⟩ := section4StrongBesq_adjacent_inputs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Z W hZ hW hInd hFresh M hM hLaw (2*m) (by omega)
    (halfArrayRow_width_even m) (halfArrayRow_width_odd m) Y L hMarkov hY0 hPath
  obtain ⟨U,hU0,hProj,_,hRaw,hReads⟩ := exists_section4GeneralStrongEqualStep
    hCommon (hB := hBrown) (hBa := hBa) (hind := hind)
    (section4StrongBesqBasis_null_initial P W Z hW hZ) low hYA hGeom up0 hLabel hStart
    M₀ hSupport hBI hFreshNew L hAut hDensity hInit
  exact U.general_typed_step F₀ hU0 hYA hYra hWa hLabelRa hBI hFreshNew hRaw hReads hProj

include hn D hI hcoef hzero hentrance parameter hrate hr0 hrD hYW dualP hDual
  P Z W hZ hW hB hInd hFresh M hM hLaw in
/-- Construct the unequal-width step on the original array basis. -/
theorem section4GeneralStrong_construct_unequal
    (m : ℕ) (hm : m+1 < n)
    (Y : Time → Ω → HalfArrayRow (2*m+1)) (hYraw : StronglyAdapted F₀ Y)
    (hY0 : Y 0 = fun ω => halfArrayRow (Z ω) (2*m+1))
    (hGeom : ∀ᵐ ω ∂P,
      Continuous (fun t => halfArrayRowEquiv (halfArrayRow_width_odd m) (Y t ω)) ∧
      ∀ t, halfArrayRowEquiv (halfArrayRow_width_odd m) (Y t ω) ∈ positiveChamber (m+1))
    (L : MarkovSemigroup (Row (m+1)))
    (hMarkov : HasMarkovLaw P (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (Y t ω)) L)
    (hDensity : HasInteriorDensity L (dualConditionedDensity D (dualP (parameter (m+1)))
        (gibbsRatePrefix parameter (m+1)) (parameter (m+1))))
    (hPath : ∃ read : (HalfArrayRow (2*m+1) × LowerRows HalfArrayRow (2*m+1)) ×
        DriverPrefix (fun j => Time → HalfArrayRow j) (2*m+1) → Time → HalfArrayRow (2*m+1),
      Measurable read ∧ (fun ω => read ((halfArrayRow (Z ω) (2*m+1),
        lowerRowsAt (halfArrayRowProcess Zp) 0 (2*m+1) ω),
        driverPrefixAt (halfArrayDriverPath W) (2*m+1) ω)) =ᵐ[P] (fun ω t => Y t ω)) :
    Nonempty (Section4GeneralStrongTypedStep P F₀
      (fun t ω => halfArrayRowEquiv (halfArrayRow_width_odd m) (Y t ω))
      (section4Row Zp (2*m+2) (halfArrayRow_width_even (m+1)) 0) (section4Row W (2*m+2) (halfArrayRow_width_even (m+1)))
      D.a (wideDrift D.a D.b (D.eigenfunction (parameter (m+1)))) (InterlacingWallIndices.unequal (m+1))
      (generalConditionedDensity D.eigenfunction D.p (gibbsRatePrefix parameter (m+2)))) := by
  let e := halfArrayRowEquiv (halfArrayRow_width_odd m)
  let low := fun t ω => e (Y t ω)
  let up0 := section4Row Zp (2*m+2) (halfArrayRow_width_even (m+1)) 0
  let upW := section4Row W (2*m+2) (halfArrayRow_width_even (m+1))
  let B (i : Fin (m+2)) (t : Time) (ω : Ω) := upW t ω i
  have hk : (2*m+2) < 2*n-1 := by omega
  have hR := orderedParametersBelow_finite_prefix parameter hrate hr0 m hm
  have hCommon : commonTwoLevelAssumptions D (gibbsRatePrefix parameter (m+1))
      (parameter (m+1)) (dualP (parameter (m+1))) :=
    ⟨hI,hcoef,hzero,hentrance,hR,(fun i => hrD ⟨i.val,i.isLt.trans hm⟩),
      hrD ⟨m+1,hm⟩,(hYW ⟨m+1,hm⟩).1,(hYW ⟨m+1,hm⟩).2,hDual ⟨m+1,hm⟩⟩
  have hYra : StronglyAdapted F₀ low := fun t =>
    (e.measurable.comp (hYraw t).measurable).stronglyMeasurable
  have hYA : StronglyAdapted ℱ low := fun t =>
    (hYra t).mono (section4StrongBesqBasis_raw_le P W Z hW hZ t)
  have hZa : Measurable[F₀ 0] Z := Measurable.of_comap_le le_sup_right
  have hLabelRa : Measurable[F₀ 0] up0 := measurable_section4Row Zp _ hZa
  have hLabel : StronglyMeasurable[ℱ 0] up0 :=
    (hLabelRa.mono (section4StrongBesqBasis_raw_le P W Z hW hZ 0) le_rfl).stronglyMeasurable
  have hWa : StronglyAdapted F₀ upW := by
    intro t
    have hm : Measurable[naturalPast W t] (W t) := measurable_naturalPast W le_rfl
    exact (measurable_section4Row W _ (hm.mono
      (show naturalPast W t ≤ F₀ t from le_sup_left) le_rfl)).stronglyMeasurable
  have hBrown (i : Fin (m+2)) : IsBrownianReal (B i) P := by
    simpa only [B,upW,section4Row_apply W hk] using hB (section4Particle hk (halfArrayRow_width_even (m+1)) i)
  have hBa (i : Fin (m+2)) : StronglyAdapted ℱ (B i) := by
    intro t
    exact (continuous_apply i).comp_stronglyMeasurable
      ((hWa t).mono (section4StrongBesqBasis_raw_le P W Z hW hZ t))
  have hind (i : Fin (m+2)) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P := by
    simpa only [B,upW,section4Row_apply W hk] using
      section4StrongBesqBasis_increment_indep W Z hW hZ hB hInd hFresh (section4Particle hk (halfArrayRow_width_even (m+1)) i) hst
  have hBI : iIndepFun (fun (i : Fin (m+2)) ω t => B i t ω) P :=
    section4Row_driver_indep hInd hk (halfArrayRow_width_even (m+1))
  have hInitial := finiteGibbs_initial_inHalfArray hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Zp hZ M hLaw
  have hStart : ∀ᵐ ω ∂P, up0 ω ∈ positiveChamber (m+2) ∧
      InterlacingDiffusions.unequalInterlaces (up0 ω) (low 0 ω) := by
    filter_upwards [hInitial] with ω hω
    have g := section4_unequal_geometry Zp hm 0 ω hω
    have hEq : low 0 ω = section4Row Zp (2*m+1) (halfArrayRow_width_odd m) 0 ω := by
      simp only [low,hY0]
      rfl
    rw [hEq]
    exact ⟨g.2.1,InterlacingWallIndices.unequalInterlaces_of_incidence _ _ g.2.2.1 g.2.2.2⟩
  have hUpPos := hStart.mono fun _ h => h.1
  let M₀ := P.map up0
  let : IsProbabilityMeasure M₀ := (Measure.isProbabilityMeasure_map_iff
    (measurable_section4Row Zp _ hZ).aemeasurable).mpr inferInstance
  have hSupport : M₀ (positiveChamber (m+2))ᶜ = 0 := by
    have hAE : ∀ᵐ y ∂M₀, y ∈ positiveChamber (m+2) :=
      (ae_map_iff (measurable_section4Row Zp _ hZ).aemeasurable
        (measurableSet_positiveChamber (m+2))).mpr hUpPos
    exact ae_iff.mp hAE
  have hInitPair := finiteGibbs_initial_odd_twoLevelLaw hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Zp hZ M hM hLaw m hm hUpPos
  have hInit : P.map (fun ω => (low 0 ω,up0 ω)) =
      twoLevelLaw M₀ (unequalLevelLink D (gibbsRatePrefix parameter (m+1)) (parameter (m+1))) := by
    refine (congrArg (fun f => P.map f) ?_).trans hInitPair
    funext ω
    change (e (Y 0 ω),up0 ω) = (e (halfArrayRow (Z ω) (2*m+1)),up0 ω)
    rw [hY0]
  obtain ⟨hAut,hFreshNew⟩ := section4StrongBesq_adjacent_inputs hn D hI hcoef hzero hentrance
    parameter hrate hr0 hrD P Z W hZ hW hInd hFresh M hM hLaw (2*m+1) (by omega)
    (halfArrayRow_width_odd m) (halfArrayRow_width_even (m+1)) Y L hMarkov hY0 hPath
  obtain ⟨U,hU0,hProj,_,hRaw,hReads⟩ := exists_section4GeneralStrongUnequalStep
    hCommon (hB := hBrown) (hBa := hBa) (hind := hind)
    (section4StrongBesqBasis_null_initial P W Z hW hZ) low hYA hGeom up0 hLabel hStart
    M₀ hSupport hBI hFreshNew L hAut hDensity hInit
  rw [← gibbsRatePrefix_append parameter (m+1)]
  exact U.general_typed_step F₀ hU0 hYA hYra hWa hLabelRa hBI hFreshNew hRaw hReads hProj

end Steps

end MatrixBMDrift
