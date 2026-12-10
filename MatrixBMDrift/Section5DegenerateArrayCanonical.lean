module

public import MatrixBMDrift.Section5DegenerateArrayPairs

/-! The existing physical canonical SDE projections provide the adjacent
path-law inputs of the degenerate finite-array induction. The original
canonical independence, autonomy and initial-link assumptions stay explicit. -/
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

/-- Read the supplied canonical equation on the actual two native rows. -/
theorem degenerateEqualArrayPairLaw_of_canonical
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → DegenerateEqualBundle n) (hV : Measurable V)
    (μ : Measure (DegenerateEqualBundle n)) [IsProbabilityMeasure μ]
    (hμ : μ = P.map V)
    (hSDER : HasCanonicalReflectedSDER μ a (fun z => deriv a z-b z) (Ioi 0)
      (InterlacingWallIndices.equal (n+1)))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateEqualPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.equal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.equal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateEqualBundle n => (observationIn (degenerateArraySeed (n+1)) Prod.fst (f 0).1, canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i (f : DegenerateEqualBundle n) => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degeneratePrimalSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (fun f : DegenerateEqualBundle n => observationIn (degenerateArraySeed (n+1)) Prod.fst (f 0).1)
          inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2)
      (fun f : DegenerateEqualBundle n => observationIn (degenerateArraySeed (n+1)) Prod.fst (f 0).1)
      ((degenerateEqualLink a b n).map liveYProjection) μ)
    (lower : Time → Ω → Row (n+1)) (upper : Time → Ω → Row (n+1))
    (hRead : ∀ᵐ ω ∂P, ∀ t, (V ω t).1 = (upper t ω,lower t ω)) :
    Nonempty (DegenerateEqualArrayPairLaw R hE P n lower upper) := by
  let x₀ := (degenerateArraySeed (n+1))
  let label (f : DegenerateEqualBundle n) := observationIn x₀ Prod.fst (f 0).1
  have hLabel : Measurable label :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  letI : IsProbabilityMeasure (μ.map label) :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  obtain ⟨hFDD,_⟩ := degenerateEqual_canonical_randomUpper_of_autonomous
    R hE hYW hYWD μ hSDER x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  obtain ⟨hPhysical,_,_,_,_⟩ := degenerateEqual_supplied_of_canonical_record
    R hE hYW hYWD P V hV μ hμ hSDER x₀ y₀ z₀
    hInitial hY hInc hFresh hIndependent hAut hLink
  let obs (t : Time) (f : DegenerateEqualBundle n) := observationIn z₀ id (f t).1
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_equalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨{
    initial := μ.map label
    probability := inferInstance
    transition := degenerateEqualPairTransitionFamily R hE hYW hYWD x₀
    transition_eq := degenerateEqualPairTransitionFamily_kernel R hE hYW hYWD x₀
    pair := fun t ω => obs t (V ω)
    measurable := fun t => (hObs t).comp hV
    law := ?_
    actual := ?_ }⟩
  · rw [hμ] at hFDD
    simpa only [obs,label,
      Function.comp_def,hμ] using hFDD.comp_measurable hV hObs
  · filter_upwards [hPhysical,hRead] with ω hp hr t
    constructor
    · change (obs t (V ω)).val.2 = lower t ω
      rw [(hp t).2,hr t]
    · change (physicalUpperProjection x₀ (obs t (V ω))).val = upper t ω
      calc
        _ = (V ω t).1.1 := (hp t).1
        _ = upper t ω := congrArg Prod.fst (hr t)

/-- Read the supplied canonical equation on the actual two native rows. -/
theorem degenerateUnequalArrayPairLaw_of_canonical
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → DegenerateUnequalBundle n) (hV : Measurable V)
    (μ : Measure (DegenerateUnequalBundle n)) [IsProbabilityMeasure μ]
    (hμ : μ = P.map V)
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateUnequalBundle n => (degenerateUnequalUpperLabel (degenerateArraySeed (n+2)) f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degenerateDualSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (degenerateUnequalUpperLabel (degenerateArraySeed (n+2))) inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (degenerateUnequalUpperLabel (degenerateArraySeed (n+2)))
      ((degenerateUnequalLink a b n).map liveYProjection) μ)
    (lower : Time → Ω → Row (n+1)) (upper : Time → Ω → Row (n+2))
    (hRead : ∀ᵐ ω ∂P, ∀ t, (V ω t).1 = (upper t ω,lower t ω)) :
    Nonempty (DegenerateUnequalArrayPairLaw R hE P n lower upper) := by
  let x₀ := (degenerateArraySeed (n+2))
  let label (f : DegenerateUnequalBundle n) := observationIn x₀ Prod.fst (f 0).1
  have hLabel : Measurable label :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  letI : IsProbabilityMeasure (μ.map label) :=
    (Measure.isProbabilityMeasure_map_iff hLabel.aemeasurable).mpr inferInstance
  obtain ⟨hFDD,_⟩ := degenerateUnequal_canonical_randomUpper_of_autonomous
    R hE hYW hYWD μ hSDER x₀ y₀ z₀ hInitial hY hInc hFresh hIndependent hAut hLink
  obtain ⟨hPhysical,_,_,_,_⟩ := degenerateUnequal_supplied_of_canonical_record
    R hE hYW hYWD P V hV μ hμ hSDER x₀ y₀ z₀
    hInitial hY hInc hFresh hIndependent hAut hLink
  let obs (t : Time) (f : DegenerateUnequalBundle n) := observationIn z₀ id (f t).1
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (interlacingLiveSet_measurableSet
      (isClosed_unequalInterlacing (n+1)) isOpen_Ioi.isLocallyClosed isOpen_Ioi.isLocallyClosed)
      z₀ measurable_id).comp (measurable_fst.comp (ContinuousMap.measurable_eval t))
  refine ⟨{
    initial := μ.map label
    probability := inferInstance
    transition := degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀
    transition_eq := degenerateUnequalPairTransitionFamily_kernel R hE hYW hYWD x₀
    pair := fun t ω => obs t (V ω)
    measurable := fun t => (hObs t).comp hV
    law := ?_
    actual := ?_ }⟩
  · change HasMarkovFiniteDimensionalLaws μ (fun t f => observationIn z₀ id (f t).1)
      (degenerateUnequalLink a b n ∘ₘ μ.map label)
      (degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀) at hFDD
    rw [hμ] at hFDD
    simpa only [obs,label,degenerateUnequalPairObservation,degenerateUnequalUpperLabel,
      Function.comp_def,hμ] using hFDD.comp_measurable hV hObs
  · filter_upwards [hPhysical,hRead] with ω hp hr t
    constructor
    · change (obs t (V ω)).val.2 = lower t ω
      rw [(hp t).2,hr t]
    · change (physicalUpperProjection x₀ (obs t (V ω))).val = upper t ω
      calc
        _ = (V ω t).1.1 := (hp t).1
        _ = upper t ω := congrArg Prod.fst (hr t)

end MatrixBMDrift
