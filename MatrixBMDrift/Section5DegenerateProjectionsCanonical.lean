module

public import MatrixBMDrift.Section5DegenerateProjectionsReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureSystem
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedEqualDoobLaw

/-! Fixed-upper canonical degenerate systems retain their actual harmonic pair laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev DegenerateEqualBundle (n : ℕ) := C(Time, ReflectedPathValues (Fin (n+1)) (Fin (n+1)))


theorem degenerateEqual_canonical_fixedUpper_markovFDD
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateEqualBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a ((fun z => deriv a z-b z)) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (x₀ y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateEqualPair n)
    (hInitial : ∀ᵐ f ∂μ, ∀ i, (f 0).1.1 i = x₀.val i)
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hIndependent : iIndepFun (fun i (f : DegenerateEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hFresh : IndepFun (fun f : DegenerateEqualBundle n => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) μ)
    (hLowerFDD : HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn y₀ id (f t).1.2)
      ((degenerateEqualLink a b n x₀).map liveYProjection)
      (degeneratePrimalSemigroup R hE n).transitionFamily) :
    HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn z₀ id (f t).1)
      (degenerateEqualLink a b n x₀) (degenerateEqualPairTransitionFamily R hE hYW hYWD x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1)) := by
  let RD := R.dual
  let lower (t : Time) (f : DegenerateEqualBundle n) := observationIn y₀ id (f t).1.2
  have hRead : Measurable (observationIn y₀ id) := measurable_observationIn
    (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id
  have hLowerRead : ∀ᵐ f ∂μ, ∀ t, (lower t f).val = (f t).1.2 :=
    hY.mono fun f hf t => observationIn_coe_of_mem y₀ id _ (hf t)
  have hEval : StronglyAdapted (canonicalFiltration (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))))
      (fun t (f : DegenerateEqualBundle n) => f t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hDObs : Measurable (fun (p : C(Time,Row (n+1))) i t => p t i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t)
  have hYObs : Measurable (fun (p : C(Time,Row (n+1))) t => p t) :=
    Measurable.of_eval ContinuousMap.measurable_eval
  let A : SuppliedTransformedSystem μ (fun i t f => canonicalReflectedDriver i (f t))
      hSDER.driver_isBrownian canonicalFiltration
      (fun i => canonicalFiltration_adapted (E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))) (canonicalReflectedDriver (κ := Fin (n+1)) i))
      hSDER.driver_increment_indep a ((fun z => deriv a z-b z)) (Ioi 0)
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
      let S := hSDER.toRankedPrefix isOpen_Ioi.measurableSet RD.drift (fun _ => T)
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
  let M := (degeneratePrimalSemigroup R hE n).transitionFamily
  let J := degenerateEqualPairTransitionFamily R hE hYW hYWD x₀
  have hFDDc : HasMarkovFiniteDimensionalLaws μ.completion V.lower
      ((degenerateEqualLink a b n x₀).map liveYProjection) M :=
    (hasMarkovFiniteDimensionalLaws_completion_iff μ A.lower
      (fun t => ((A.lower_adapted t).mono (canonicalFiltration.le t)).measurable) _ _).mpr hLowerFDD
  have hYm (t : Time) : StronglyMeasurable (V.lower t) :=
    (V.lower_adapted t).mono ((completedPrefixFiltration canonicalFiltration μ).le t)
  let _ : IsProbabilityMeasure ((degenerateEqualLink a b n x₀).map liveYProjection) := by
    rw [← hFDDc.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hYm 0).measurable.aemeasurable).2 inferInstance
  have hLowerMarkov := hasNaturalMarkovProperty_of_markovFDD μ.completion _ M V.lower hYm hFDDc
  have hLowerInit : μ.completion.map (V.lower 0) =
      ((degenerateEqualLink a b n) x₀).map liveYProjection := hFDDc.initial
  have hMLower : HasMarkovLaw μ.completion V.lower (degeneratePrimalSemigroup R hE n) :=
    hasMarkovLaw_of_naturalMarkov μ.completion V.lower hYm _ hLowerMarkov
  obtain ⟨z₁,hPhysical,_,hInitialJ,_,⟨MJ,hObs,hKJ,hJ⟩⟩ :=
    degenerateEqual_supplied_fixedUpper R hE hYW hYWD x₀ V hMLower hLowerInit
  let Obs (t : Time) (f : NullMeasurableSpace (DegenerateEqualBundle n) μ) :=
    observationIn z₁ id (V.observation t f)
  have hJ' : HasNaturalMarkovProperty μ.completion Obs hObs J := by
    intro s t hst f hf N hN
    have he := hJ s t hst f hf N hN
    rw [hKJ s t] at he
    rw [show J.kernel s t = degenerateEqualPairKernel R hE n (t-s) from
      degenerateEqualPairTransitionFamily_kernel R hE hYW hYWD x₀ s t]
    exact he
  have hFDD : HasMarkovFiniteDimensionalLaws μ.completion Obs (degenerateEqualLink a b n x₀) J :=
    hasMarkovFiniteDimensionalLaws_of_earlier_event μ.completion _ J
      (Filtration.natural Obs hObs) Obs
      (fun t => (Filtration.stronglyAdapted_natural hObs t).measurable)
      hInitialJ
      (fun s t hst D hD => natural_markov_future_law μ.completion J Obs hObs hJ' s t hst D hD)
  have hLowerReadc : ∀ᵐ f ∂μ.completion, ∀ t, (lower t f).val = (f t).1.2 := hLowerRead
  have he (t : Time) : Obs t =ᵐ[μ.completion]
      (fun f : NullMeasurableSpace (DegenerateEqualBundle n) μ => observationIn z₀ id ((fun g : DegenerateEqualBundle n => g t) f).1) := by
    filter_upwards [hPhysical,hLowerReadc] with f hW hL
    have hx : (Obs t f).val = ((fun g : DegenerateEqualBundle n => g t) f).1 := by
      exact (hW t).2.2.trans (Prod.ext rfl (hL t))
    have hMem : ((fun g : DegenerateEqualBundle n => g t) f).1 ∈ interlacingLiveSet (equalInitialWeak (n+1)) (Ioi 0) (Ioi 0) :=
      hx ▸ (Obs t f).property
    exact Subtype.ext (hx.trans (observationIn_coe_of_mem z₀ id _ hMem).symm)
  have hLive : MeasurableSet (DegenerateEqualPair n) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed
  refine ⟨(hasMarkovFiniteDimensionalLaws_completion_iff μ
    (fun t f => observationIn z₀ id ((fun g : DegenerateEqualBundle n => g t) f).1)
    (fun t => (measurable_observationIn hLive z₀ measurable_id).comp
      (measurable_fst.comp (ContinuousMap.measurable_eval t))) _ _).mp
      (hFDD.congr_observations he),?_⟩
  exact hPhysical.mono fun f hW t => (hW t).1

end MatrixBMDrift
