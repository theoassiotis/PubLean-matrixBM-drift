module

public import MatrixBMDrift.BesqSection4EqualCanonical
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import InterlacingDiffusions.Kernel.ConditionalPairInputs
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairDisintegrationSDER
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureVolume
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel

/-! Disintegrate the canonical equal BESQ system at its original upper
start and use the checked fixed-upper comparison on the actual fibres. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

namespace MatrixBMDrift

private theorem transitionFamily_eq_of_kernels {A : Type*} [MeasurableSpace A]
    {P Q : MarkovTransitionFamily A} (h : P.kernel = Q.kernel) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem exists_equal_lower_path_kernel
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hRate : orderedParametersBelow rate θ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → C(Time, Row (n+1))) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+1)) (hLabel : Measurable label)
    (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hPhysical : ∀ᵐ ω ∂μ, ∀ t, path ω t ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hAut : HasMarkovLawIn μ (fun t ω => observationIn y₀ id (path ω t))
      (wideBesqEqualLowerSemigroup hν rate hRate)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (path ω t)) s ⊔
        MeasurableSpace.comap label inferInstance))
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((wideBesqEqualLink ν rate θ).map liveYProjection) μ) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+1)) C(Time, Row (n+1)),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ μ ∧
      ∀ᵐ x ∂μ.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((wideBesqEqualLink ν rate θ x).map liveYProjection)
        (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily := by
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
    (wideBesqEqualLowerSemigroup hν rate hRate) hAut rev hInitRev
  have hM := hasMarkovLaw_map_observation path hPath obs hObs (hAut.mono fun _ => le_sup_left)
  have hMarkov : HasNaturalMarkovProperty (μ.map path) obs
      (fun t => (hObs t).stronglyMeasurable) (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily :=
    fun _ _ hst f hf C hC => hM.condExp_bounded f hf C hC hst
  let Λ := wideBesqEqualLink ν rate θ
  let : IsMarkovKernel Λ := (wideBesqEqual_weightedDoob_intertwining hν rate hRate 0).1
  let : IsMarkovKernel (Λ.map liveYProjection) := Kernel.IsMarkovKernel.map Λ measurable_liveYProjection
  let a : ℝ → ℝ := fun z => 2*z
  let b := wideBesqDualDrift ν θ
  let w := actualPhysicalDualSpeed (Ioi 0) a b 1 (1/2)
  let H (x : A) := ENNReal.ofReal (relativeDeterminantH (besselPhi ν) rate θ x.val)
  obtain ⟨base, hBase, hDom⟩ := exists_sigmaFinite_domination_normalizedPhysicalWeightedFibre
    isOpen_Ioi (isClosed_equalInterlacing (n+1)) w
    (measurable_actualPhysicalDualSpeed (wideBesqDual_regularOn hν hRate.1) zero_lt_one (1/2))
    actualPhysicalDualSpeed_ne_top (H ∘ liveYProjection)
  let : SigmaFinite base := hBase
  have hD : ∀ᵐ x ∂μ.map label, (Λ.map liveYProjection) x ≪ base :=
    ae_of_all _ fun x => (Kernel.map_apply _ measurable_liveYProjection x).symm ▸ hDom x
  obtain ⟨κ, hκ, hLaw, hFDD⟩ := exists_condDistrib_markov_path_given_initial_label_of_dominated_link
    μ path hPath.aemeasurable label obs (fun t => (hObs t).stronglyMeasurable)
    (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily hMarkov
    (Λ.map liveYProjection) rev hLink hReverse base hD
  exact ⟨κ, hκ, hLaw, hFDD.mono fun x h => (Kernel.map_apply _ measurable_liveYProjection x) ▸ h⟩

/-- The equal-width BESQ pair has its actual Doob transitions under every
strict positive upper start distribution on the canonical path space.
The random upper input is handled by the pinned conditional SDER and
driver-law disintegration theorems. -/
theorem wideBesqEqual_canonical_randomUpper_of_autonomous
    {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1))
    (hRate : orderedParametersBelow rate θ)
    (μ : Measure (BesqEqualBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ (fun z => 2*z) (wideBesqDualDrift ν θ) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (x₀ y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : BesqEqualLive (n+1))
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : BesqEqualBundle n => (observationIn x₀ Prod.fst (f 0).1, canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i (f : BesqEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (wideBesqEqualLowerSemigroup hν rate hRate)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (fun f : BesqEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
          inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2)
      (fun f : BesqEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
      ((wideBesqEqualLink ν rate θ).map liveYProjection) μ) :
    HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn z₀ id (f t).1)
      (wideBesqEqualLink ν rate θ ∘ₘ μ.map (fun f : BesqEqualBundle n => observationIn x₀ Prod.fst (f 0).1))
      (wideBesqEqualPairTransitionFamily hν rate hRate x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1)) := by
  let A := interiorStrictChamber (Ioi (0 : ℝ)) (n+1)
  let E := ReflectedPathValues (Fin (n+1)) (Fin (n+1))
  let : StandardBorelSpace A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet.standardBorel
  let read (v : E) : A := observationIn x₀ Prod.fst v.1
  let label (f : BesqEqualBundle n) := read (f 0)
  let ν₀ := μ.map label
  have hMeasA : MeasurableSet A := (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
  have hRead : Measurable read := (measurable_observationIn hMeasA x₀ measurable_fst).comp measurable_fst
  have hLabel : Measurable label := hRead.comp (ContinuousMap.measurable_eval 0)
  let _: IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  let path (f : BesqEqualBundle n) := canonicalReflectedLowerRow.comp f
  have hPath : Measurable path := canonicalReflectedLowerRow.continuous_postcomp.measurable
  obtain ⟨κ, hκ, hPathLaw, hLowerFDD⟩ :=
    exists_equal_lower_path_kernel hν rate hRate μ path hPath label hLabel y₀ hY hAut hLink
  let : IsMarkovKernel κ := hκ
  let : StandardBorelSpace (BesqEqualBundle n) := by
    let : PolishSpace (BesqEqualBundle n) := by constructor
    infer_instance
  let C := condDistrib (id : BesqEqualBundle n → BesqEqualBundle n) label μ
  let : IsMarkovKernel C := inferInstance
  have hC : HasCondDistrib id label C μ :=
    ⟨(hLabel.prodMk measurable_id).aemeasurable,
      (compProd_map_condDistrib hLabel.aemeasurable measurable_id.aemeasurable).symm⟩
  have hMix : μ = C ∘ₘ ν₀ := measure_eq_comp_of_condDistrib_id μ label C hC
  have lift {p : BesqEqualBundle n → Prop} (hp : ∀ᵐ f ∂μ, p f) :
      ∀ᵐ x ∂ν₀, ∀ᵐ f ∂C x, p f := Measure.ae_ae_of_ae_comp (hMix ▸ hp)
  let driver (i : Fin (n+1)) (f : BesqEqualBundle n) := (canonicalReflectedDriver i).comp f
  have hDriver (i : Fin (n+1)) : Measurable (driver i) :=
    (canonicalReflectedDriver i).continuous_postcomp.measurable
  have hEq := hSDER.ae_initial_disintegration μ read hRead C hC
    (fun i => hFresh.comp (measurable_pi_apply i) measurable_fst)
  have hInputs := ae_pair_inputs_of_initial_disintegration μ label hLabel path hPath driver hDriver
    κ C hC hPathLaw hFresh hIndependent
  have hInit := ae_label_eq_of_condDistrib_id μ label hLabel C hC
  let Z (t : Time) (f : BesqEqualBundle n) := observationIn z₀ id (f t).1
  let J := wideBesqEqualPairTransitionFamily hν rate hRate x₀
  let Λ := wideBesqEqualLink ν rate θ
  let : IsMarkovKernel Λ := (wideBesqEqual_weightedDoob_intertwining hν rate hRate 0).1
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
        ((Λ x).map liveYProjection) (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily := by
      change HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((Λ x).map liveYProjection) (wideBesqEqualLowerSemigroup hν rate hRate).transitionFamily at hf
      rw [← hI.1.map_eq] at hf
      exact hf.comp_measurable hPath hLowerObs
    let join (p : Fin (n+1) → C(Time, ℝ)) : C(Time, Row (n+1)) :=
      ⟨fun t i => p i t, continuous_pi fun i => (p i).continuous⟩
    have hJoin : Measurable join := ContinuousMap.measurable_iff_eval.mpr fun t =>
      Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
    have hFresh' : IndepFun (fun f : BesqEqualBundle n => canonicalReflectedDriverVector.comp f) path (C x) := by
      have h := hI.2.2.comp hJoin measurable_id
      have hEq : join ∘ (fun f i => driver i f) =
          fun f => canonicalReflectedDriverVector.comp f := by
        funext f
        ext t i
        rfl
      rw [hEq] at h
      exact h
    have hJ : wideBesqEqualPairTransitionFamily hν rate hRate x = J :=
      transitionFamily_eq_of_kernels (funext fun s => funext fun t =>
        (wideBesqEqualPairTransitionFamily_kernel hν rate hRate x s t).trans
          (wideBesqEqualPairTransitionFamily_kernel hν rate hRate x₀ s t).symm)
    simpa only [hJ] using wideBesqEqual_canonical_fixedUpper_markovFDD hν rate hRate
      (C x) hS x y₀ z₀ hStart hy hi hI.2.1 hFresh' hFDD
  have hZ (t : Time) : Measurable (Z t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_equalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨?_, ?_⟩
  · nth_rewrite 1 [hMix]
    exact hasMarkovFiniteDimensionalLaws_initialMixture ν₀ C Λ Z hZ J (hOut.mono fun _ h => h.1)
  · let upper : C(E, Row (n+1)) := ⟨fun v => v.1.1, continuous_fst.comp continuous_fst⟩
    have hAll : MeasurableSet {f : BesqEqualBundle n | ∀ t, (f t).1.1 ∈ A} :=
      upper.continuous_postcomp.measurable
        (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
          (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).isLocallyClosed)
    exact hMix ▸ Measure.ae_comp_of_ae_ae hAll (hOut.mono fun _ h => h.2)

end MatrixBMDrift
