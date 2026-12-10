module

public import MatrixBMDrift.BesqSection4EqualReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedEqualDoobLaw

/-! Fixed-upper canonical equal systems inherit the actual pair law from
the pinned supplied comparison, using their actual lower finite laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev BesqEqualBundle (n : ℕ) := C(Time, ReflectedPathValues (Fin (n+1)) (Fin (n+1)))

theorem wideBesqEqual_canonical_fixedUpper_markovFDD
    {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1))
    (hRate : orderedParametersBelow rate θ)
    (μ : Measure (BesqEqualBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ (fun z => 2*z) (wideBesqDualDrift ν θ) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (x₀ y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : BesqEqualLive (n+1))
    (hInitial : ∀ᵐ f ∂μ, ∀ i, (f 0).1.1 i = x₀.val i)
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hIndependent : iIndepFun (fun i (f : BesqEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hFresh : IndepFun (fun f : BesqEqualBundle n => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) μ)
    (hLowerFDD : HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn y₀ id (f t).1.2)
      ((wideBesqEqualLink ν rate θ x₀).map liveYProjection)
      (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily) :
    HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn z₀ id (f t).1)
      (wideBesqEqualLink ν rate θ x₀) (wideBesqEqualPairTransitionFamily hν rate hRate x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1)) := by
  let R := wideBesqDual_regularOn hν hRate.1
  let lower (t : Time) (f : BesqEqualBundle n) := observationIn y₀ id (f t).1.2
  have hRead : Measurable (observationIn y₀ id) := measurable_observationIn
    (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id
  have hLowerRead : ∀ᵐ f ∂μ, ∀ t, (lower t f).val = (f t).1.2 :=
    hY.mono fun f hf t => observationIn_coe_of_mem y₀ id _ (hf t)
  have hEval : StronglyAdapted (canonicalFiltration (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))))
      (fun t (f : BesqEqualBundle n) => f t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hDObs : Measurable (fun (p : C(Time,Row (n+1))) i t => p t i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  have hYObs : Measurable (fun (p : C(Time,Row (n+1))) t => p t) :=
    Measurable.of_eval ContinuousMap.measurable_eval
  let A : SuppliedTransformedSystem μ (fun i t f => canonicalReflectedDriver i (f t))
      hSDER.driver_isBrownian canonicalFiltration
      (fun i => canonicalFiltration_adapted (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))) (canonicalReflectedDriver (κ := Fin (n+1)) i))
      hSDER.driver_increment_indep (fun z => 2*z) (wideBesqDualDrift ν θ) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)) x₀.val := {
    upper := fun t f => (f t).1.1
    lower := lower
    upper_initial := hInitial
    upper_adapted := fun t => continuous_fst.comp_stronglyMeasurable
      (continuous_fst.comp_stronglyMeasurable (hEval t))
    lower_adapted := fun t =>
      (hRead.comp ((canonicalReflectedLowerRow.continuous.comp_stronglyMeasurable (hEval t)).measurable)).stronglyMeasurable
    upper_continuous := Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous
    lower_continuous := hLowerRead.mono fun f hf =>
      (canonicalReflectedLowerRow.continuous.comp f.continuous).congr (fun t => (hf t).symm)
    ranked_incidence := by
      filter_upwards [hInc,hLowerRead] with f hi hy t
      rw [hy t]
      exact hi t
    drivers_independent := hIndependent.comp (fun i => fun p t => p t)
      (fun i => Measurable.of_eval ContinuousMap.measurable_eval)
    lower_independent_of_drivers := by
      apply (hFresh.symm.comp hYObs hDObs).congr _ EventuallyEq.rfl
      exact hLowerRead.mono fun _ h => (funext h).symm
    upper_prefix := fun T => by
      let S := hSDER.toRankedPrefix isOpen_Ioi.measurableSet R.drift (fun _ => T)
        (hInc.mono fun _ h t _ => h t)
      exact ⟨{
        lower := S.lower
        upper := S.upper
        equation := S.equation
        path_eq := S.path_eq
        lower_rank := by
          intro i
          filter_upwards [S.lower_rank i,hLowerRead] with f h hf
          exact h.mono fun t ht => by rw [hf t]; exact ht
        upper_rank := by
          intro i
          filter_upwards [S.upper_rank i,hLowerRead] with f h hf
          exact h.mono fun t ht => by rw [hf t]; exact ht }⟩ }
  let V := A.complete
  let _ : IsProbabilityMeasure μ.completion := completion_probability μ
  let M := (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily
  let J := wideBesqEqualPairTransitionFamily hν rate hRate x₀
  have hFDDc : HasMarkovFiniteDimensionalLaws μ.completion V.lower
      ((wideBesqEqualLink ν rate θ x₀).map liveYProjection) M :=
    (hasMarkovFiniteDimensionalLaws_completion_iff μ A.lower
      (fun t => ((A.lower_adapted t).mono (canonicalFiltration.le t)).measurable) _ _).mpr hLowerFDD
  have hYm (t : Time) : StronglyMeasurable (V.lower t) :=
    (V.lower_adapted t).mono ((completedPrefixFiltration canonicalFiltration μ).le t)
  let _ : IsProbabilityMeasure ((wideBesqEqualLink ν rate θ x₀).map liveYProjection) := by
    rw [← hFDDc.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hYm 0).measurable.aemeasurable).2 inferInstance
  have hLowerMarkov := hasNaturalMarkovProperty_of_markovFDD μ.completion _ M V.lower hYm hFDDc
  have hLowerInit : μ.completion.map (V.lower 0) =
      Measure.map liveYProjection (wideBesqEqualLink ν rate θ ∘ₘ Measure.dirac x₀) := by
    rw [Measure.dirac_bind (wideBesqEqualLink ν rate θ).measurable]
    exact hFDDc.initial
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    (yamadaWatanabe_wideBessel hν hRate.1).1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    (yamadaWatanabe_wideBessel hν hRate.1).2.pinnedCompatibility
  have hDouble : LipschitzOnWith Lb
      (fun z => deriv (fun y : ℝ => 2*y) z - wideBesqDualDrift ν θ z) (Ioi 0) := by
    rw [← wideBesq_doubleDual_drift]
    exact hb
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqEqual_static_inputs hν hRate
  let hBC (i : Fin (n+1)) := completedPrefixDriver_isBrownian (hSDER.driver_isBrownian i)
    (canonicalFiltration_adapted (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))) (canonicalReflectedDriver (κ := Fin (n+1)) i))
  let hBaC (i : Fin (n+1)) := completedPrefixFiltration_adapted (P := μ)
    (canonicalFiltration_adapted (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))) (canonicalReflectedDriver (κ := Fin (n+1)) i))
  let hindC (i : Fin (n+1)) := completedPrefixDriver_increment_indep (hSDER.driver_increment_indep i)
  obtain ⟨z₁,hPhysical,_,hInitialJ,_,⟨MJ,hObs,hKJ,hJ⟩⟩ :=
    suppliedEqualDoob_markov_of_nonregular_BC (wideBesqDualFamily hν hRate.1)
      (wideBesqPrimalAsDualFamily hν hRate.1) R constructedScalarFiltration_null_initial zero_lt_one
      (by norm_num : (0 : ℝ) < 1/2) x₀ (∑ i, (rate i - θ))
      (fun x => ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val))
      (Ω := NullMeasurableSpace (BesqEqualBundle n) μ) (P := μ.completion)
      (hB := hBC) (hBa := hBaC) (hind := hindC)
      zero_lt_one (wideBesqDual_lower_nonentrance hν hRate.1) (wideBesqDual_upper_nonarrival hν hRate.1)
      Ly Lb 2 hyb hDouble hρ (fun s hs r hr _ => hNoise s hs r hr)
      hh hPos (wideBesqEqual_lower_eigen hν hRate) hNorm
      V M hYm hLowerMarkov (fun _ _ _ => rfl) hLowerInit
  let Obs (t : Time) (f : NullMeasurableSpace (BesqEqualBundle n) μ) :=
    observationIn z₁ id (V.observation t f)
  have hJ' : HasNaturalMarkovProperty μ.completion Obs hObs J := by
    intro s t hst f hf N hN
    have he := hJ s t hst f hf N hN
    rw [hKJ s t] at he
    rw [show J.kernel s t = wideBesqEqualPairKernel hν hRate.1 rate (t-s) from
      wideBesqEqualPairTransitionFamily_kernel hν rate hRate x₀ s t]
    exact he
  have hFDD : HasMarkovFiniteDimensionalLaws μ.completion Obs (wideBesqEqualLink ν rate θ x₀) J :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event μ.completion _ J
      (Filtration.natural Obs hObs) Obs
      (fun t => (Filtration.stronglyAdapted_natural hObs t).measurable)
      (hInitialJ.trans (Measure.dirac_bind (wideBesqEqualLink ν rate θ).measurable x₀))
      (fun s t hst D hD => natural_markov_future_law μ.completion J Obs hObs hJ' s t hst D hD)
  have hLowerReadc : ∀ᵐ f ∂μ.completion, ∀ t, (lower t f).val = (f t).1.2 := hLowerRead
  have he (t : Time) : Obs t =ᵐ[μ.completion]
      (fun f : NullMeasurableSpace (BesqEqualBundle n) μ => observationIn z₀ id ((fun g : BesqEqualBundle n => g t) f).1) := by
    filter_upwards [hPhysical,hLowerReadc] with f hW hL
    have hx : (Obs t f).val = ((fun g : BesqEqualBundle n => g t) f).1 := by
      exact (hW t).2.2.trans (Prod.ext rfl (hL t))
    have hMem : ((fun g : BesqEqualBundle n => g t) f).1 ∈ interlacingLiveSet (equalInitialWeak (n+1)) (Ioi 0) (Ioi 0) :=
      hx ▸ (Obs t f).property
    exact Subtype.ext (hx.trans (observationIn_coe_of_mem z₀ id _ hMem).symm)
  have hLive : MeasurableSet (BesqEqualLive (n+1)) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed
  refine ⟨(hasMarkovFiniteDimensionalLaws_completion_iff μ
    (fun t f => observationIn z₀ id ((fun g : BesqEqualBundle n => g t) f).1)
    (fun t => (measurable_observationIn hLive z₀ measurable_id).comp
      (measurable_fst.comp (ContinuousMap.measurable_eval t))) _ _).mp
      (hFDD.congr_observations he),?_⟩
  exact hPhysical.mono fun f hW t => (hW t).1

end MatrixBMDrift
