module

public import InfiniteDyson.RegularGapEnvelopeAssembly
public import InfiniteDyson.TsaiBlockDensity

/-! Explicit external inputs used in the lower half of Proposition 8.15,
Assiotis–Li, arXiv:2609.26386v1. These are propositions, not axioms.
Only Tsai's comparison, density propagation and regular gap uniqueness
are supplied; the paper-specific envelope limit is not an input. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u

/-- Tsai, Propositions 2.5–2.6 and comparison, in the form used in
Assiotis–Li Lemma 8.14(i). Both systems retain their own regular densities. -/
def TsaiRegularGapComparisonInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B : Particles Ω) (β κ p ρ₁ ρ₂ γ₁ γ₂ : ℝ)
    (x₁ x₂ : ℤ → ℝ) (X₁ X₂ : Particles Ω),
    1 ≤ β → 0 < κ → κ < 1 → 1 < p → 0 < ρ₁ → 0 < ρ₂ →
    BrownianFamily P F B →
    RegularDysonSolution P F B β κ ρ₁ p γ₁ x₁ X₁ →
    RegularDysonSolution P F B β κ ρ₂ p γ₂ x₂ X₂ →
    (∀ i, realGaps x₁ i ≤ realGaps x₂ i) →
    ∀ᵐ ω ∂P, ∀ i t, realGaps (fun j => X₁ j t ω) i ≤ realGaps (fun j => X₂ j t ω) i

/-- The precise compact-time block lower bound needed by Tsai's
Lemma 6.4: (6.26) of arXiv:1405.6692v3, referred to as (6.26) in the
pinned Assiotis–Li proof. The integer label `b` represents `b+1/2`.
Mass form avoids introducing division by an empty block. -/
def UniformTsaiBlockLowerDensity (κ γ : ℝ) (l : Time → ℤ → ℝ) : Prop :=
  ∀ T : Time, ∃ K : ℕ, 2 ≤ K ∧ ∀ k ≥ K, ∀ b : ℤ, ∀ t ≤ T,
    γ * (tsaiGapBlock (1/κ) k b).card ≤
      intervalGapMass (l t) (tsaiBlockBoundary (1/κ) k b) (tsaiBlockBoundary (1/κ) k (b+1))

/-- Tsai Lemma 6.4, with alpha=κ and gamma=ρ/2, as invoked in
Assiotis–Li Proposition 8.15, immediately after (8.20). Its conclusion
is only the density-discrepancy bound; moment regularity is proved separately. -/
def TsaiGapDensityPropagationInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B Q : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    RegularGaps κ ρ p (realGaps x) →
    LowerDensityGapSolution P F B Q β (ρ/2) x →
    (∀ᵐ ω ∂P, UniformTsaiBlockLowerDensity κ (ρ/2) (fun t i => Q i t ω)) →
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ D : ℝ, ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      Real.rpow |(m : ℝ)| κ * |gapAverage (fun i => Q i t ω) 1 m - ρ| ≤ D

/-- Tsai regular gap pathwise uniqueness, Theorem 1.2 and Proposition 2.2,
restated in Assiotis–Li Proposition 8.9. This is uniqueness in the regular
gap class, with the original adaptation and common gap noise retained. -/
def TsaiRegularGapUniquenessInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B Q R : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p → BrownianFamily P F B →
    LowerDensityGapSolution P F B Q β (ρ/2) x →
    LowerDensityGapSolution P F B R β (ρ/2) x →
    (∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => Q i t ω))) →
    (∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => R i t ω))) →
    ∀ᵐ ω ∂P, ∀ i t, Q i t ω = R i t ω

end
end InfiniteDyson
