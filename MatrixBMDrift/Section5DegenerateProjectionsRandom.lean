module

public import MatrixBMDrift.Section5DegenerateProjectionsCanonical
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import InterlacingDiffusions.Kernel.ConditionalPairInputs
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairDisintegrationSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! Arbitrary upper initial distributions for the unperturbed equal-width law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
open ContinuousPathHorizon

namespace MatrixBMDrift

private theorem degenerateTransitionFamily_eq_of_kernels {A : Type*} [MeasurableSpace A]
    {P Q : MarkovTransitionFamily A} (h : P.kernel = Q.kernel) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem exists_degenerateEqual_lower_path_kernel
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → C(Time, Row (n+1))) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+1)) (hLabel : Measurable label)
    (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hPhysical : ∀ᵐ ω ∂μ, ∀ t, path ω t ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hAut : HasMarkovLawIn μ (fun t ω => observationIn y₀ id (path ω t))
      (degeneratePrimalSemigroup R hE n)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (path ω t)) s ⊔
        MeasurableSpace.comap label inferInstance))
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((degenerateEqualLink a b n).map liveYProjection) μ) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+1)) C(Time, Row (n+1)),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ μ ∧
      ∀ᵐ x ∂μ.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((degenerateEqualLink a b n x).map liveYProjection)
        (degeneratePrimalSemigroup R hE n).transitionFamily := by
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let : Nonempty A := ⟨y₀⟩
  let : StandardBorelSpace A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet.standardBorel
  let obs (t : Time) (f : C(Time, Row (n+1))) : A := observationIn y₀ id (f t)
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      y₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  let init : Ω → A := obs 0 ∘ path
  have hInit : Measurable init := (hObs 0).comp hPath
  let rev := condDistrib label init μ
  let : IsMarkovKernel rev := inferInstance
  have hInitRev : HasCondDistrib label init rev μ :=
    ⟨(hInit.prodMk hLabel).aemeasurable,
      (compProd_map_condDistrib hInit.aemeasurable hLabel.aemeasurable).symm⟩
  have hRead : ∀ᵐ ω ∂μ, ∀ t, (obs t (path ω)).val = path ω t :=
    hPhysical.mono fun _ hw t => observationIn_coe_of_mem y₀ id _ (hw t)
  have hReverse := HasMarkovLawIn.hasCondDistrib_initial_label_given_path μ path hPath
    label hLabel obs hObs Subtype.val measurable_subtype_coe hRead
    (degeneratePrimalSemigroup R hE n) hAut rev hInitRev
  have hM := hasMarkovLaw_map_observation path hPath obs hObs (hAut.mono fun _ => le_sup_left)
  have hMarkov : HasNaturalMarkovProperty (μ.map path) obs
      (fun t => (hObs t).stronglyMeasurable) (degeneratePrimalSemigroup R hE n).transitionFamily :=
    fun _ _ hst f hf C hC => hM.condExp_bounded f hf C hC hst
  let Λ := degenerateEqualLink a b n
  let : IsMarkovKernel Λ := degenerateEqualLink_markov R hE n
  let : IsMarkovKernel (Λ.map liveYProjection) := Kernel.IsMarkovKernel.map Λ measurable_liveYProjection
  let w := degenerateSpeed a b
  let H := degeneratePrimalWeight a b n
  obtain ⟨base, hBase, hDom⟩ := exists_sigmaFinite_domination_normalizedPhysicalWeightedFibre
    isOpen_Ioi (isClosed_equalInterlacing (n+1)) w
    (measurable_degenerateSpeed R)
    (fun _ => ENNReal.ofReal_ne_top) (H ∘ liveYProjection)
  let : SigmaFinite base := hBase
  have hD : ∀ᵐ x ∂μ.map label, (Λ.map liveYProjection) x ≪ base :=
    ae_of_all _ fun x => (Kernel.map_apply _ measurable_liveYProjection x).symm ▸ hDom x
  obtain ⟨κ, hκ, hLaw, hFDD⟩ := exists_condDistrib_markov_path_given_initial_label_of_dominated_link
    μ path hPath.aemeasurable label obs (fun t => (hObs t).stronglyMeasurable)
    (degeneratePrimalSemigroup R hE n).transitionFamily hMarkov
    (Λ.map liveYProjection) rev hLink hReverse base hD
  exact ⟨κ, hκ, hLaw, hFDD.mono fun x h => (Kernel.map_apply _ measurable_liveYProjection x) ▸ h⟩

/-- The general equal-width pair has its actual Doob transitions under every
strict positive upper start distribution on the canonical path space.
The random upper input is handled by the pinned conditional SDER and
driver-law disintegration theorems. -/
theorem degenerateEqual_canonical_randomUpper_of_autonomous
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateEqualBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a (fun z => deriv a z-b z) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (x₀ y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateEqualPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateEqualBundle n => (observationIn x₀ Prod.fst (f 0).1, canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i (f : DegenerateEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degeneratePrimalSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
          inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2)
      (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
      ((degenerateEqualLink a b n).map liveYProjection) μ) :
    HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn z₀ id (f t).1)
      (degenerateEqualLink a b n ∘ₘ μ.map (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1))
      (degenerateEqualPairTransitionFamily R hE hYW hYWD x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1)) := by
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))
  let : StandardBorelSpace A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet.standardBorel
  let read (v : E) : A := observationIn x₀ Prod.fst v.1
  let label (f : DegenerateEqualBundle n) := read (f 0)
  let ν₀ := μ.map label
  have hMeasA : MeasurableSet A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
  have hRead : Measurable read := (measurable_observationIn hMeasA x₀ measurable_fst).comp measurable_fst
  have hLabel : Measurable label := hRead.comp (ContinuousMap.measurable_eval 0)
  let _: IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  let path (f : DegenerateEqualBundle n) := canonicalReflectedLowerRow.comp f
  have hPath : Measurable path := canonicalReflectedLowerRow.continuous_postcomp.measurable
  obtain ⟨κ, hκ, hPathLaw, hLowerFDD⟩ :=
    exists_degenerateEqual_lower_path_kernel R hE μ path hPath label hLabel y₀ hY hAut hLink
  let : IsMarkovKernel κ := hκ
  let : StandardBorelSpace (DegenerateEqualBundle n) := by
    let : PolishSpace (DegenerateEqualBundle n) := by constructor
    infer_instance
  let C := condDistrib (id : DegenerateEqualBundle n → DegenerateEqualBundle n) label μ
  let : IsMarkovKernel C := inferInstance
  have hC : HasCondDistrib id label C μ :=
    ⟨(hLabel.prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib hLabel.aemeasurable measurable_id.aemeasurable).symm⟩
  have hMix : μ = C ∘ₘ ν₀ := measure_eq_comp_of_condDistrib_id μ label C hC
  have lift {p : DegenerateEqualBundle n → Prop} (hp : ∀ᵐ f ∂μ, p f) :
      ∀ᵐ x ∂ν₀, ∀ᵐ f ∂C x, p f := Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  let driver (i : Fin (n+1)) (f : DegenerateEqualBundle n) := (canonicalReflectedDriver i).comp f
  have hDriver (i : Fin (n+1)) : Measurable (driver i) :=
    (canonicalReflectedDriver i).continuous_postcomp.measurable
  have hEq := hSDER.ae_initial_disintegration μ read hRead C hC
    (fun i => hFresh.comp (measurable_pi_apply i) measurable_fst)
  have hInputs := ae_pair_inputs_of_initial_disintegration μ label hLabel path hPath driver hDriver
    κ C hC hPathLaw hFresh hIndependent
  have hInit := ae_label_eq_of_condDistrib_id μ label hLabel C hC
  let Z (t : Time) (f : DegenerateEqualBundle n) := observationIn z₀ id (f t).1
  let J := degenerateEqualPairTransitionFamily R hE hYW hYWD x₀
  let Λ := degenerateEqualLink a b n
  let : IsMarkovKernel Λ := degenerateEqualLink_markov R hE n
  have hOut : ∀ᵐ x ∂ν₀, HasMarkovFiniteDimensionalLaws (C x) Z (Λ x) J ∧
      ∀ᵐ f ∂C x, ∀ t, (f t).1.1 ∈ A := by
    filter_upwards [hEq, hInputs, hInit, lift hInitial, lift hY, lift hInc, hLowerFDD]
      with x hS hI hx hx' hy hi hf
    have hStart : ∀ᵐ f ∂C x, ∀ i, (f 0).1.1 i = x.val i := by
      filter_upwards [hx, hx'] with f he hm i
      have hh : (f 0).1.1 = x.val :=
        (observationIn_coe_of_mem x₀ Prod.fst (f 0).1 hm).symm.trans (congrArg Subtype.val he)
      exact congrFun hh i
    have hLowerObs (t : Time) : Measurable (fun f : C(Time, Row (n+1)) => observationIn y₀ id (f t)) :=
      (measurable_observationIn hMeasA y₀ measurable_id).comp (ContinuousMap.measurable_eval t)
    have hFDD : HasMarkovFiniteDimensionalLaws (C x) (fun t f => observationIn y₀ id (f t).1.2)
        ((Λ x).map liveYProjection) (degeneratePrimalSemigroup R hE n).transitionFamily := by
      change HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((Λ x).map liveYProjection) (degeneratePrimalSemigroup R hE n).transitionFamily at hf
      rw [← hI.1.map_eq] at hf
      exact hf.comp_measurable hPath hLowerObs
    let join (p : Fin (n+1) → C(Time, ℝ)) : C(Time, Row (n+1)) :=
      ⟨fun t i => p i t, continuous_pi fun i => (p i).continuous⟩
    have hJoin : Measurable join := ContinuousMap.measurable_iff_eval.mpr fun t =>
      Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
    have hFresh' : IndepFun (fun f : DegenerateEqualBundle n => canonicalReflectedDriverVector.comp f) path (C x) := by
      have h := hI.2.2.comp hJoin measurable_id
      have hEq : join ∘ (fun f i => driver i f) =
          fun f => canonicalReflectedDriverVector.comp f := by
        funext f
        ext t i
        rfl
      rw [hEq] at h
      exact h
    have hJ : degenerateEqualPairTransitionFamily R hE hYW hYWD x = J :=
      degenerateTransitionFamily_eq_of_kernels (funext fun s => funext fun t =>
        (degenerateEqualPairTransitionFamily_kernel R hE hYW hYWD x s t).trans
          (degenerateEqualPairTransitionFamily_kernel R hE hYW hYWD x₀ s t).symm)
    simpa only [hJ] using degenerateEqual_canonical_fixedUpper_markovFDD R hE hYW hYWD
      (C x) hS x y₀ z₀ hStart hy hi hI.2.1 hFresh' hFDD
  have hZ (t : Time) : Measurable (Z t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_equalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨?_, ?_⟩
  · nth_rewrite 1 [hMix]
    exact hasMarkovFiniteDimensionalLaws_initialMixture ν₀ C Λ Z hZ J (hOut.mono fun _ h => h.1)
  · let upper : C(E, Row (n+1)) := ⟨fun v => v.1.1, continuous_fst.comp continuous_fst⟩
    have hAll : MeasurableSet {f : DegenerateEqualBundle n | ∀ t, (f t).1.1 ∈ A} :=
      upper.continuous_postcomp.measurable
        (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
          (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).isLocallyClosed)
    exact hMix ▸ Measure.ae_comp_of_ae_ae hAll (hOut.mono fun _ h => h.2)

end MatrixBMDrift
