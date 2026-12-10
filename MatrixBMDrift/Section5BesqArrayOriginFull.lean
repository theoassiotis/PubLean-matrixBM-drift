module

public import MatrixBMDrift.Section5BesqArrayOriginLaw
public import MatrixBMDrift.Section5BesqArrayRestartGibbs

/-! The literal zero-start continuous full BESQ array law, with actual
reflected Gibbs-started solutions on all positive elapsed-time tails. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic PositiveTimePathLaw

namespace MatrixBMDrift

/-- The literal zero-start full array has the original continuous
conditioned top law and, at every positive time, the entire law of a
strongly constructed reflected Gibbs array as its elapsed-time tail. -/
theorem exists_besq_halfArray_origin_actual_tails
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {Q : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K Q)
    (hQ : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val)) :
    ∃ (P : Measure C(Time,HalfArray n)) (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a),
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (p t.val)) ∧
      (∀ a, P.map (restrict a ∘ puncture) = (A a).measure.map (A a).path) ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val) = besqZeroEntranceGibbs hn δ μ a.val) ∧
      P.map (fun q => (topRowContinuousMap hn).comp q) = origin.punctured.map origin.attach := by
  apply exists_besq_halfArray_origin_actual_tails_of_restart hn δ hδ μ hμ origin hQ
  intro a A s
  let ν := δ/2-1
  let η := wideBesqZeroEntranceMeasure ν μ a.val
  have hν : 0 ≤ ν := by dsimp [ν]; linarith
  let : IsProbabilityMeasure η := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ a.val a.property
  let : IsProbabilityMeasure A.measure := A.reflected.1
  have hη : η (positiveChamber n)ᶜ = 0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) a.val a.property).2.1
  obtain ⟨X,L,U,_,hRef,hRestart⟩ :=
    A.reflected.besq_deterministicRestart_of_initialGibbs hn δ hδ μ hμ η hη A.initial_law s
  exact ⟨X,besqArrayRestartDriver A.driver s,L,U,hRef,hRestart⟩

/-- Continuous zero-start BESQ half-array positions, with exact Gibbs
marginals, original positive-time reflected tails, and conditioned top
finite-dimensional laws in each elapsed-time tail. -/
theorem exists_besq_halfArray_originPathLaw
    {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ (P : Measure C(Time,HalfArray n)) (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
      (Q : MarkovSemigroup (Row n)),
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p 0 = 0 ∧ ∀ t : PositiveTime, InHalfArray (p t.val)) ∧
      (∀ a, P.map (restrict a ∘ puncture) = (A a).measure.map (A a).path) ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val) = besqZeroEntranceGibbs hn δ μ a.val) ∧
      ∀ a : PositiveTime, HasMarkovFiniteDimensionalLaws (P.map (restrict a ∘ puncture))
        (fun t p => topRow hn (p t)) (wideBesqZeroEntranceMeasure (δ/2-1) μ a.val) Q.transitionFamily := by
  obtain ⟨D,hD,hI,hp,hψ,i,Q,ha,hb,hQ,⟨origin⟩⟩ := exists_besq_originalOriginPathLaw δ hδ μ hμ
  obtain ⟨P,A,hP,hC,hT,hM,hTop⟩ := exists_besq_halfArray_origin_actual_tails hn δ hδ μ hμ origin hQ
  refine ⟨P,A,Q,hQ,hP,hC,hT,hM,?_⟩
  intro a
  rw [hT a]
  exact (besq_gibbs_entrance_record_laws hn δ hδ μ hμ Q hQ a
    (A a).initial_law (A a).reflected (A a).path (A a).measurable_path (A a).path_ae).2.2.2

end MatrixBMDrift
