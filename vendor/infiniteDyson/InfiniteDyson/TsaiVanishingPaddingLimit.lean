module

public import InfiniteDyson.TsaiPaddedGapLimit

/-! Removing the dyadic floor in Tsai, arXiv:1405.6692v3,
Propositions 2.6 and 5.6. The compact lower density and the local positive
bound of the gap infimum are the two geometric premises of the passage. -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace InfiniteDyson

/-- Greatest solutions are monotone with respect to the initial gaps,
even when their positive lower densities differ. -/
theorem ae_antitone_of_greatestLowerDensityGapSolutions
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {β : ℝ} {x : ℕ → ℤ → ℝ} {Q : ℕ → Particles Ω}
    (hx : ∀ i, Antitone (fun n => realGaps (x n) i))
    (hQ : ∀ n, GreatestLowerDensityGapSolution P F B (Q n) β (x n)) :
    ∀ᵐ ω ∂P, ∀ i t, Antitone (fun n => Q n i t ω) := by
  have hPair (n m : ℕ) : ∀ᵐ ω ∂P, n ≤ m → ∀ i t, Q m i t ω ≤ Q n i t ω := by
    by_cases hnm : n ≤ m
    · obtain ⟨ρ, hρ, hSol⟩ := (hQ m).1
      exact ((hQ n).2 ρ hρ (x m) (Q m) (fun i => hx i hnm) hSol).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hnm h).elim
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hPair n))] with ω hω
  exact fun i t _ _ hnm => hω _ _ hnm i t

theorem ae_tendsto_of_decreasing_greatestLowerDensityGapSolutions
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {β : ℝ} {x : ℕ → ℤ → ℝ} {Q : ℕ → Particles Ω}
    (hx : ∀ i, Antitone (fun n => realGaps (x n) i))
    (hQ : ∀ n, GreatestLowerDensityGapSolution P F B (Q n) β (x n)) :
    ∀ᵐ ω ∂P, ∀ i t, Tendsto (fun n => Q n i t ω) atTop
      (𝓝 (tsaiGapArrayLimit (fun n i t => Q n i t ω) i t)) := by
  choose ρ _hρ hSol using fun n => (hQ n).1
  filter_upwards [ae_antitone_of_greatestLowerDensityGapSolutions hx hQ,
    ae_all_iff.mpr (fun n => (hSol n).2)] with ω hω hS
  exact tendsto_tsaiGapArrayLimit (fun n => (hS n).2.1) hω

/-- A decreasing sequence of greatest solutions still dominates every
lower-density solution from smaller initial gaps. Dominated passage makes
its compactly positive infimum an adapted solution with the stated density. -/
theorem greatestLowerDensityGapSolution_of_decreasing_greatest
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} (hB : BrownianFamily P F B) {β ρ : ℝ} (hρ : 0 < ρ)
    {x : ℕ → ℤ → ℝ} {x₀ : ℤ → ℝ} {Q : ℕ → Particles Ω}
    (hx : ∀ i, Antitone (fun n => realGaps (x n) i))
    (hx₀ : ∀ i, Tendsto (fun n => realGaps (x n) i) atTop (𝓝 (realGaps x₀ i)))
    (hQ : ∀ n, GreatestLowerDensityGapSolution P F B (Q n) β (x n))
    (hDensity : ∀ᵐ ω ∂P,
      UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t))
    (hLocal : ∀ᵐ ω ∂P, ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T,
      ε ≤ tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) :
    GreatestLowerDensityGapSolution P F B
      (fun i t ω => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) β x₀ := by
  classical
  choose ρn _hρn hSol using fun n => (hQ n).1
  constructor
  · refine ⟨ρ, hρ, lowerDensityGapSolution_of_tsaiGapArrayLimit hB hρ hx₀ (σ := id) tendsto_id
      (fun n => (hSol n).1) ?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (hSol n).2),
      ae_all_iff.mpr (fun n => (hSol n).ae_tsaiForcedGapEquation),
      ae_antitone_of_greatestLowerDensityGapSolutions hx hQ, hDensity, hLocal] with ω hS hE hA hD hL
    exact ⟨fun n => (hS n).1, fun n => (hS n).2.1, hA, Eventually.of_forall hE, hD, hL⟩
  intro ρR hρR y R hy hR
  have hStart (n : ℕ) (i : ℤ) : realGaps x₀ i ≤ realGaps (x n) i :=
    le_of_tendsto (hx₀ i) ((eventually_ge_atTop n).mono fun _ h => hx i h)
  have hComp (n : ℕ) := (hQ n).2 ρR hρR y R (fun i => (hy i).trans (hStart n i)) hR
  filter_upwards [ae_all_iff.mpr hComp] with ω hω
  exact fun i t => le_ciInf (fun n => hω n i t)

/-- The preceding result for the source's literal dyadic padding. -/
theorem greatestLowerDensityGapSolution_of_dyadicPadding
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} (hB : BrownianFamily P F B) {β ρ : ℝ} (hρ : 0 < ρ)
    {x : ℤ → ℝ} (hx : ∀ i, 0 ≤ realGaps x i) {Q : ℕ → Particles Ω}
    (hQ : ∀ n, GreatestLowerDensityGapSolution P F B (Q n) β (paddedGapPositions x (dyadicGapPadding n)))
    (hDensity : ∀ᵐ ω ∂P,
      UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t))
    (hLocal : ∀ᵐ ω ∂P, ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T,
      ε ≤ tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) :
    GreatestLowerDensityGapSolution P F B
      (fun i t ω => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) β x := by
  apply greatestLowerDensityGapSolution_of_decreasing_greatest hB hρ _ _ hQ hDensity hLocal
  · intro i n m hnm
    simp only [realGaps_paddedGapPositions]
    exact max_le_max_left _ (dyadicGapPadding_antitone hnm)
  · intro i
    simp only [realGaps_paddedGapPositions]
    simpa only [max_eq_left (hx i)] using (tendsto_const_nhds.max dyadicGapPadding_tendsto_zero :
      Tendsto (fun n => max (realGaps x i) (dyadicGapPadding n)) atTop (𝓝 (max (realGaps x i) 0)))

end InfiniteDyson

end
