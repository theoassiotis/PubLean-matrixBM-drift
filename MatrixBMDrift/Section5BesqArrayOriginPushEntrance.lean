module
public import MatrixBMDrift.Section5BesqArrayOriginPushBesq
public import MatrixBMDrift.Section5BesqEntranceCollapseGibbs

/-! Separate compact push estimates for the literal supplied BESQ array. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The separate lower push estimate applies to the actual positive-time
zero-entrance Gibbs initialization, with no unspecified initial-law premise. -/
theorem IsReflectedHalfArray.besq_entrance_lower_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) (hs : 0 < s)
    (hInitial : P.map (X 0) = besqZeroEntranceGibbs hn δ μ s)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : lowerNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator L i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  let M := wideBesqZeroEntranceMeasure (δ/2-1) μ s
  let : IsProbabilityMeasure M := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ s hs
  obtain ⟨Q,hQ,_,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  have hM : M (positiveChamber n)ᶜ = 0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) s hs).2.1
  exact hRef.besq_gibbs_lower_compact_push_expectation hn δ hδ μ hμ M hM hInitial i j hij hNeighbor m

/-- The separate upper push estimate applies to the actual positive-time
zero-entrance Gibbs initialization, with no unspecified initial-law premise. -/
theorem IsReflectedHalfArray.besq_entrance_upper_compact_push_expectation
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {P : Measure Ω} [IsProbabilityMeasure P] {X W L U : Time → Ω → HalfArray n}
    (hRef : IsReflectedHalfArray P X W L U (fun z => 2*z)
      (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)))
    (s : Time) (hs : 0 < s)
    (hInitial : P.map (X 0) = besqZeroEntranceGibbs hn δ μ s)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i = some (j.1.val,j.2.val)) (m : ℕ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ T : Time,
      (∫⁻ ω, ENNReal.ofReal (∫ t in Icc 0 T, arrayContactCutoff m (X t ω)
        ∂(localTimeArrayRegulator U i ω).measure) ∂P) ≤ A*ENNReal.ofReal (T:ℝ) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  let M := wideBesqZeroEntranceMeasure (δ/2-1) μ s
  let : IsProbabilityMeasure M := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ s hs
  obtain ⟨Q,hQ,_,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  have hM : M (positiveChamber n)ᶜ = 0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) s hs).2.1
  exact hRef.besq_gibbs_upper_compact_push_expectation hn δ hδ μ hμ M hM hInitial i j hij hNeighbor m

end MatrixBMDrift
