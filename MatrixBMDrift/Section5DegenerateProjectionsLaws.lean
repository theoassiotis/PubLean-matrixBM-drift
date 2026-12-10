module

public import MatrixBMDrift.Section5DegenerateProjectionsRandom
public import MatrixBMDrift.Section5DegenerateProjectionsPaths

/-! The complete typed-carrier projection and evolved pair laws of Propositions 5.4–5.5. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
namespace MatrixBMDrift
variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)

/-- The actual linked pair law gives the literal upper harmonic semigroup,
its full history posterior, and the evolved normalized pair law. -/
theorem degenerateEqual_projection_of_pairLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (interiorStrictChamber (Ioi 0) (n+1))) [IsProbabilityMeasure M]
    (x₀ : interiorStrictChamber (Ioi 0) (n+1))
    (J : MarkovTransitionFamily (DegenerateEqualPair n))
    (hJ : ∀ s t, J.kernel s t = degenerateEqualPairKernel R hE n (t-s))
    (Z : Time → Ω → DegenerateEqualPair n) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws P Z (degenerateEqualLink a b n ∘ₘ M) J) :
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    P.map (Y 0) = M ∧ HasMarkovLaw P Y (degenerateDualSemigroup R hE n) ∧
    (∀ T : Time, P.map (Z T) = degenerateEqualLink a b n ∘ₘ
      ((degenerateDualSemigroup R hE n).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun ω (s : Iic T) => Y s.val ω)
      ((degenerateEqualLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+1) => p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) P := by
  let Q := degenerateDualSemigroup R hE n
  let Λ := degenerateEqualLink a b n
  let upper : DegenerateEqualPair n → interiorStrictChamber (Ioi 0) (n+1) :=
    physicalUpperProjection x₀
  have hUpper : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  let : IsMarkovKernel Λ := degenerateEqualLink_markov R hE n
  have hSupport (x : interiorStrictChamber (Ioi 0) (n+1)) : ∀ᵐ z ∂Λ x, upper z=x := by
    exact ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi (isClosed_equalInterlacing (n+1))
      (measurable_degenerateSpeed R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degeneratePrimalWeight a b n).comp measurable_liveYProjection) x₀ x
  have hComm (s t : Time) (_hst : s ≤ t) : Λ ∘ₖ Q.kernel (t-s) = J.kernel s t ∘ₖ Λ := by
    rw [hJ s t]
    exact (degenerateEqual_weightedDoob_intertwining R hE n (t-s)).2.2.2
  have hY (t : Time) : StronglyMeasurable (upper ∘ Z t) := (hUpper.comp (hZ t)).stronglyMeasurable
  obtain ⟨hInitial,hMarkov,hHistory⟩ := linked_rows_markov_and_history_posterior
    P M Q.transitionFamily J Λ upper hUpper id measurable_id hSupport hComm Z hZ hY hFDD
  refine ⟨hInitial,hasMarkovLaw_of_naturalMarkov P _ hY Q hMarkov,?_,?_⟩
  · intro T
    exact linked_pair_marginal Q J Λ Z
      (fun t => by simpa only [tsub_zero] using hComm 0 t (show 0 ≤ t from bot_le)) hFDD T
  · intro T
    simpa only [Kernel.map_id, Function.id_comp, Λ, upper, Function.comp_apply] using hHistory T

/-- The actual linked pair law gives the literal upper harmonic semigroup,
its full history posterior, and the evolved normalized pair law. -/
theorem degenerateUnequal_projection_of_pairLaw
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (interiorStrictChamber (Ioi 0) (n+2))) [IsProbabilityMeasure M]
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (J : MarkovTransitionFamily (DegenerateUnequalPair n))
    (hJ : ∀ s t, J.kernel s t = degenerateUnequalPairKernel R hE n (t-s))
    (Z : Time → Ω → DegenerateUnequalPair n) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasMarkovFiniteDimensionalLaws P Z (degenerateUnequalLink a b n ∘ₘ M) J) :
    let Y (t : Time) := physicalUpperProjection x₀ ∘ Z t
    P.map (Y 0) = M ∧ HasMarkovLaw P Y (degeneratePrimalSemigroup R hE (n+1)) ∧
    (∀ T : Time, P.map (Z T) = degenerateUnequalLink a b n ∘ₘ
      ((degeneratePrimalSemigroup R hE (n+1)).kernel T ∘ₘ M)) ∧
    ∀ T : Time, HasCondDistrib (Z T) (fun ω (s : Iic T) => Y s.val ω)
      ((degenerateUnequalLink a b n).comap
        (fun p : Iic T → interiorStrictChamber (Ioi 0) (n+2) => p ⟨T,by change T ≤ T; exact le_rfl⟩)
        (measurable_pi_apply (⟨T,by change T ≤ T; exact le_rfl⟩ : Iic T))) P := by
  let Q := degeneratePrimalSemigroup R hE (n+1)
  let Λ := degenerateUnequalLink a b n
  let upper : DegenerateUnequalPair n → interiorStrictChamber (Ioi 0) (n+2) :=
    physicalUpperProjection x₀
  have hUpper : Measurable upper := measurable_physicalUpperProjection isOpen_Ioi x₀
  let : IsMarkovKernel Λ := degenerateUnequalLink_markov R hE n
  have hSupport (x : interiorStrictChamber (Ioi 0) (n+2)) : ∀ᵐ z ∂Λ x, upper z=x := by
    exact ae_normalizedPhysicalWeightedFibreKernel_projection isOpen_Ioi (isClosed_unequalInterlacing (n+1))
      (measurable_degenerateScale R) (fun _ => ENNReal.ofReal_ne_top)
      ((measurable_degenerateDualWeight a b n).comp measurable_liveYProjection) x₀ x
  have hComm (s t : Time) (_hst : s ≤ t) : Λ ∘ₖ Q.kernel (t-s) = J.kernel s t ∘ₖ Λ := by
    rw [hJ s t]
    exact (degenerateUnequal_weightedDoob_intertwining R hE n (t-s)).2.2.2
  have hY (t : Time) : StronglyMeasurable (upper ∘ Z t) := (hUpper.comp (hZ t)).stronglyMeasurable
  obtain ⟨hInitial,hMarkov,hHistory⟩ := linked_rows_markov_and_history_posterior
    P M Q.transitionFamily J Λ upper hUpper id measurable_id hSupport hComm Z hZ hY hFDD
  refine ⟨hInitial,hasMarkovLaw_of_naturalMarkov P _ hY Q hMarkov,?_,?_⟩
  · intro T
    exact linked_pair_marginal Q J Λ Z
      (fun t => by simpa only [tsub_zero] using hComm 0 t (show 0 ≤ t from bot_le)) hFDD T
  · intro T
    simpa only [Kernel.map_id, Function.id_comp, Λ, upper, Function.comp_apply] using hHistory T

end MatrixBMDrift
