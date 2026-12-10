module

public import MatrixBMDrift.Section5DegenerateProjectionsTheorems

/-! Read the arbitrary-initial-law projection on the original supplied space
from its actual measurable canonical reflected record. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
namespace MatrixBMDrift

theorem degenerateEqual_supplied_of_canonical_record
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → DegenerateEqualBundle n) (hV : Measurable V)
    (μ : Measure (DegenerateEqualBundle n)) [IsProbabilityMeasure μ]
    (hμ : μ = P.map V)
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
    let Z (t : Time) (ω : Ω) := observationIn z₀ id (V ω t).1
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    let M := μ.map (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1)
    (∀ᵐ ω ∂P, ∀ t, (Y t ω).val = (V ω t).1.1 ∧ (Z t ω).val = (V ω t).1) ∧
    P.map (Y 0) = M ∧ HasMarkovLaw P Y (degenerateDualSemigroup R hE n) ∧
    (∀ T : Time, P.map (Z T) = degenerateEqualLink a b n ∘ₘ
      ((degenerateDualSemigroup R hE n).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun ω (s : Iic T) => Y s.val ω)
      ((degenerateEqualLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+1) =>
          p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) P := by
  intro Z Y M
  have hLabel : Measurable (fun f : DegenerateEqualBundle n => observationIn x₀ Prod.fst (f 0).1) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  obtain ⟨hPhysical,_,_,_,_⟩ := proposition55_degenerate_canonical R hE hYW hYWD μ hSDER
    x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  have hPhysicalRaw : ∀ᵐ ω ∂P, ∀ t,
      (Y t ω).val = (V ω t).1.1 ∧ (Z t ω).val = (V ω t).1 := by
    have hp := ae_of_ae_map hV.aemeasurable (hμ ▸ hPhysical)
    simpa only [Y, Z, Function.comp_apply] using hp
  obtain ⟨hFDD,_⟩ := degenerateEqual_canonical_randomUpper_of_autonomous
    R hE hYW hYWD μ hSDER x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  let obs (t : Time) (f : DegenerateEqualBundle n) := observationIn z₀ id (f t).1
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_equalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  have hRawFDD : HasMarkovFiniteDimensionalLaws P Z (degenerateEqualLink a b n ∘ₘ M)
      (degenerateEqualPairTransitionFamily R hE hYW hYWD x₀) := by
    rw [hμ] at hFDD
    simpa only [obs, Z, M, hμ, Function.comp_def] using hFDD.comp_measurable hV hObs
  refine ⟨hPhysicalRaw,?_⟩
  exact degenerateEqual_projection_of_pairLaw R hE P M x₀
    (degenerateEqualPairTransitionFamily R hE hYW hYWD x₀)
    (degenerateEqualPairTransitionFamily_kernel R hE hYW hYWD x₀) Z
    (fun t => (hObs t).comp hV) hRawFDD

theorem degenerateUnequal_supplied_of_canonical_record
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → DegenerateUnequalBundle n) (hV : Measurable V)
    (μ : Measure (DegenerateUnequalBundle n)) [IsProbabilityMeasure μ]
    (hμ : μ = P.map V)
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateUnequalBundle n => (degenerateUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degenerateDualSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (degenerateUnequalUpperLabel x₀) inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (degenerateUnequalUpperLabel x₀)
      ((degenerateUnequalLink a b n).map liveYProjection) μ) :
    let Z (t : Time) (ω : Ω) := observationIn z₀ id (V ω t).1
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    let M := μ.map (degenerateUnequalUpperLabel x₀)
    (∀ᵐ ω ∂P, ∀ t, (Y t ω).val = (V ω t).1.1 ∧ (Z t ω).val = (V ω t).1) ∧
    P.map (Y 0) = M ∧ HasMarkovLaw P Y (degeneratePrimalSemigroup R hE (n+1)) ∧
    (∀ T : Time, P.map (Z T) = degenerateUnequalLink a b n ∘ₘ
      ((degeneratePrimalSemigroup R hE (n+1)).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun ω (s : Iic T) => Y s.val ω)
      ((degenerateUnequalLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+2) =>
          p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) P := by
  intro Z Y M
  have hLabel : Measurable (degenerateUnequalUpperLabel x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  obtain ⟨hPhysical,_,_,_,_⟩ := proposition54_degenerate_canonical R hE hYW hYWD μ hSDER
    x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  have hPhysicalRaw : ∀ᵐ ω ∂P, ∀ t,
      (Y t ω).val = (V ω t).1.1 ∧ (Z t ω).val = (V ω t).1 := by
    have hp := ae_of_ae_map hV.aemeasurable (hμ ▸ hPhysical)
    simpa only [Y, Z, Function.comp_apply] using hp
  obtain ⟨hFDD,_⟩ := degenerateUnequal_canonical_randomUpper_of_autonomous
    R hE hYW hYWD μ hSDER x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  let obs (t : Time) (f : DegenerateUnequalBundle n) := observationIn z₀ id (f t).1
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_unequalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  have hRawFDD : HasMarkovFiniteDimensionalLaws P Z (degenerateUnequalLink a b n ∘ₘ M)
      (degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀) := by
    rw [hμ] at hFDD
    simpa only [obs, Z, M, hμ, Function.comp_def] using hFDD.comp_measurable hV hObs
  refine ⟨hPhysicalRaw,?_⟩
  exact degenerateUnequal_projection_of_pairLaw R hE P M x₀
    (degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀)
    (degenerateUnequalPairTransitionFamily_kernel R hE hYW hYWD x₀) Z
    (fun t => (hObs t).comp hV) hRawFDD

end MatrixBMDrift
