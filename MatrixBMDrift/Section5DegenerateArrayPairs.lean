module

public import MatrixBMDrift.Section5DegenerateArrayLinks
public import MatrixBMDrift.Section4HistoryKernelCompatibility

/-! Native row laws from supplied linked two-level path laws. The pair
finite-dimensional law is an explicit intermediate input; the canonical
SDE theorems of Section5DegenerateProjections produce this input. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

namespace MatrixBMDrift

/-- Supplied actual pair path law, including identification with both
native row processes. This is a conditional input, not a construction. -/
structure DegenerateEqualArrayPairLaw
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (P : Measure Ω) (m : ℕ)
    (lower : Time → Ω → Row (m+1)) (upper : Time → Ω → Row (m+1)) where
  initial : Measure (interiorStrictChamber (Ioi 0) (m+1))
  probability : IsProbabilityMeasure initial
  transition : MarkovTransitionFamily (DegenerateEqualPair m)
  transition_eq : ∀ s t, transition.kernel s t = degenerateEqualPairKernel R hE m (t-s)
  pair : Time → Ω → DegenerateEqualPair m
  measurable : ∀ t, Measurable (pair t)
  law : HasMarkovFiniteDimensionalLaws P pair (degenerateEqualLink a b m ∘ₘ initial) transition
  actual : ∀ᵐ ω ∂P, ∀ t,
    (liveYProjection (pair t ω)).val = lower t ω ∧
    (physicalUpperProjection (degenerateArraySeed (m+1)) (pair t ω)).val = upper t ω

/-- The supplied linked path law gives the exact native upper semigroup
and the lower-row conditional law given the complete upper history. -/
theorem DegenerateEqualArrayPairLaw.native_projection
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    {R : ScalarDiffusionRegularOn a b (Ioi 0)}
    {hE : EntranceZeroNaturalInfinity a b} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {lower : Time → Ω → Row (m+1)} {upper : Time → Ω → Row (m+1)}
    (H : DegenerateEqualArrayPairLaw R hE P m lower upper)
    (hlower : ∀ t, Measurable (lower t)) (hupper : ∀ t, Measurable (upper t)) :
    HasMarkovLaw P upper (degenerateArrayDualSemigroup R hE m) ∧
    (∀ᵐ ω ∂P, ∀ t, upper t ω ∈ positiveChamber (m+1)) ∧
    ∀ t, HasCondDistrib (lower t) (fun ω (s : Iic t) => upper s.val ω)
      ((degenerateArraySameLink a b m).comap
        (fun p : Iic t → Row (m+1) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P := by
  letI := H.probability
  letI := degenerateEqualLink_markov R hE m
  letI := degenerateArraySameLink_markov R hE m
  let Q := degenerateDualSemigroup R hE m
  let Λ := degenerateEqualLink a b m
  let u : DegenerateEqualPair m → interiorStrictChamber (Ioi 0) (m+1) :=
    physicalUpperProjection (degenerateArraySeed (m+1))
  have hu : Measurable u := measurable_physicalUpperProjection isOpen_Ioi _
  have hSupport (x : interiorStrictChamber (Ioi 0) (m+1)) : ∀ᵐ z ∂Λ x, u z = x := by
    exact ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi
      (isClosed_equalInterlacing (m+1)) (measurable_degenerateSpeed R)
      (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degeneratePrimalWeight a b m).comp measurable_liveYProjection)
      (degenerateArraySeed (m+1)) x
  have hComm (s t : Time) (_hst : s ≤ t) :
      Λ ∘ₖ Q.kernel (t-s) = H.transition.kernel s t ∘ₖ Λ := by
    rw [H.transition_eq s t]
    exact (degenerateEqual_weightedDoob_intertwining R hE m (t-s)).2.2.2
  have hZu (t : Time) : StronglyMeasurable (u ∘ H.pair t) :=
    (hu.comp (H.measurable t)).stronglyMeasurable
  obtain ⟨_,hMarkov,_⟩ := linked_rows_markov_and_history_posterior P H.initial
    Q.transitionFamily H.transition Λ u hu id measurable_id hSupport hComm
    H.pair H.measurable hZu H.law
  have hActual (t : Time) : Subtype.val ∘ u ∘ H.pair t =ᵐ[P] upper t :=
    H.actual.mono fun ω h => (h t).2
  refine ⟨?_,?_,?_⟩
  · exact hasMarkovLaw_extendThrough P upper (fun t => (hupper t).stronglyMeasurable)
      (fun t => u ∘ H.pair t) hZu Q Subtype.val (degenerateArrayRetraction (m+1))
      measurable_subtype_coe (measurable_degenerateArrayRetraction (m+1))
      (fun _ => degenerateArrayRetraction_coe _) hActual hMarkov
  · filter_upwards [H.actual] with ω h t
    rw [← (h t).2, positiveChamber_eq_interiorStrictChamber]
    exact (u (H.pair t ω)).property
  · intro t
    exact hasCondDistrib_ambientRows_of_linked_pair P H.initial Q H.transition Λ
      Subtype.val (degenerateArrayRetraction (m+1)) measurable_subtype_coe
      (measurable_degenerateArrayRetraction (m+1)) (fun _ => degenerateArrayRetraction_coe _)
      u hu (fun z => (liveYProjection z).val)
      (measurable_subtype_coe.comp measurable_liveYProjection) hSupport hComm
      H.pair H.measurable H.law lower upper hlower
      (fun t => (hupper t).stronglyMeasurable)
      (fun t => H.actual.mono fun ω h => (h t).1) hActual
      (degenerateArraySameLink a b m)
      (fun x => by rw [degenerateArraySameLink_coe]; exact (Kernel.map_apply _
        (measurable_subtype_coe.comp measurable_liveYProjection) x).symm) t

/-- Supplied actual pair path law, including identification with both
native row processes. This is a conditional input, not a construction. -/
structure DegenerateUnequalArrayPairLaw
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b) (P : Measure Ω) (m : ℕ)
    (lower : Time → Ω → Row (m+1)) (upper : Time → Ω → Row (m+2)) where
  initial : Measure (interiorStrictChamber (Ioi 0) (m+2))
  probability : IsProbabilityMeasure initial
  transition : MarkovTransitionFamily (DegenerateUnequalPair m)
  transition_eq : ∀ s t, transition.kernel s t = degenerateUnequalPairKernel R hE m (t-s)
  pair : Time → Ω → DegenerateUnequalPair m
  measurable : ∀ t, Measurable (pair t)
  law : HasMarkovFiniteDimensionalLaws P pair (degenerateUnequalLink a b m ∘ₘ initial) transition
  actual : ∀ᵐ ω ∂P, ∀ t,
    (liveYProjection (pair t ω)).val = lower t ω ∧
    (physicalUpperProjection (degenerateArraySeed (m+2)) (pair t ω)).val = upper t ω

/-- The supplied linked path law gives the exact native upper semigroup
and the lower-row conditional law given the complete upper history. -/
theorem DegenerateUnequalArrayPairLaw.native_projection
    {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ → ℝ}
    {R : ScalarDiffusionRegularOn a b (Ioi 0)}
    {hE : EntranceZeroNaturalInfinity a b} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {lower : Time → Ω → Row (m+1)} {upper : Time → Ω → Row (m+2)}
    (H : DegenerateUnequalArrayPairLaw R hE P m lower upper)
    (hlower : ∀ t, Measurable (lower t)) (hupper : ∀ t, Measurable (upper t)) :
    HasMarkovLaw P upper (degenerateArrayPrimalSemigroup R hE (m+1)) ∧
    (∀ᵐ ω ∂P, ∀ t, upper t ω ∈ positiveChamber (m+2)) ∧
    ∀ t, HasCondDistrib (lower t) (fun ω (s : Iic t) => upper s.val ω)
      ((degenerateArrayGrowLink a b m).comap
        (fun p : Iic t → Row (m+2) => p ⟨t,le_rfl⟩) (measurable_pi_apply _)) P := by
  letI := H.probability
  letI := degenerateUnequalLink_markov R hE m
  letI := degenerateArrayGrowLink_markov R hE m
  let Q := degeneratePrimalSemigroup R hE (m+1)
  let Λ := degenerateUnequalLink a b m
  let u : DegenerateUnequalPair m → interiorStrictChamber (Ioi 0) (m+2) :=
    physicalUpperProjection (degenerateArraySeed (m+2))
  have hu : Measurable u := measurable_physicalUpperProjection isOpen_Ioi _
  have hSupport (x : interiorStrictChamber (Ioi 0) (m+2)) : ∀ᵐ z ∂Λ x, u z = x := by
    exact ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi
      (isClosed_unequalInterlacing (m+1)) (measurable_degenerateScale R)
      (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degenerateDualWeight a b m).comp measurable_liveYProjection)
      (degenerateArraySeed (m+2)) x
  have hComm (s t : Time) (_hst : s ≤ t) :
      Λ ∘ₖ Q.kernel (t-s) = H.transition.kernel s t ∘ₖ Λ := by
    rw [H.transition_eq s t]
    exact (degenerateUnequal_weightedDoob_intertwining R hE m (t-s)).2.2.2
  have hZu (t : Time) : StronglyMeasurable (u ∘ H.pair t) :=
    (hu.comp (H.measurable t)).stronglyMeasurable
  obtain ⟨_,hMarkov,_⟩ := linked_rows_markov_and_history_posterior P H.initial
    Q.transitionFamily H.transition Λ u hu id measurable_id hSupport hComm
    H.pair H.measurable hZu H.law
  have hActual (t : Time) : Subtype.val ∘ u ∘ H.pair t =ᵐ[P] upper t :=
    H.actual.mono fun ω h => (h t).2
  refine ⟨?_,?_,?_⟩
  · exact hasMarkovLaw_extendThrough P upper (fun t => (hupper t).stronglyMeasurable)
      (fun t => u ∘ H.pair t) hZu Q Subtype.val (degenerateArrayRetraction (m+2))
      measurable_subtype_coe (measurable_degenerateArrayRetraction (m+2))
      (fun _ => degenerateArrayRetraction_coe _) hActual hMarkov
  · filter_upwards [H.actual] with ω h t
    rw [← (h t).2, positiveChamber_eq_interiorStrictChamber]
    exact (u (H.pair t ω)).property
  · intro t
    exact hasCondDistrib_ambientRows_of_linked_pair P H.initial Q H.transition Λ
      Subtype.val (degenerateArrayRetraction (m+2)) measurable_subtype_coe
      (measurable_degenerateArrayRetraction (m+2)) (fun _ => degenerateArrayRetraction_coe _)
      u hu (fun z => (liveYProjection z).val)
      (measurable_subtype_coe.comp measurable_liveYProjection) hSupport hComm
      H.pair H.measurable H.law lower upper hlower
      (fun t => (hupper t).stronglyMeasurable)
      (fun t => H.actual.mono fun ω h => (h t).1) hActual
      (degenerateArrayGrowLink a b m)
      (fun x => by rw [degenerateArrayGrowLink_coe]; exact (Kernel.map_apply _
        (measurable_subtype_coe.comp measurable_liveYProjection) x).symm) t

end MatrixBMDrift
