module

public import InfiniteDyson.LowerEnvelopeCanonicalIdentity
public import InfiniteDyson.TsaiParticleUniqueness
public import InfiniteDyson.TsaiDensityPropagation

/-! Assiotis–Li v1, Proposition 8.15 and Theorem B. The paper-specific
upper and lower envelope limits are checked. Tsai's cited results
remain explicit premises until their formalisation is chosen. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace InfiniteDyson

universe u

/-- The greatest padded solution and the vanishing-padding limit of
Proposition 8.9(iii), used only at rational times with dyadic padding.
The reference path is any supplied unshifted regular solution at `x`. -/
def TsaiRegularGreatestPaddingInput : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (B Y : Particles Ω) (β κ ρ p : ℝ) (x : ℤ → ℝ),
    1 ≤ β → 0 < κ → κ < 1 → 0 < ρ → 1 < p →
    BrownianFamily P F B → RegularGaps κ ρ p (realGaps x) →
    RegularDysonSolution P F B β κ ρ p 0 x Y →
    ∃ E : ℕ → Particles Ω,
      (∀ k, GreatestLowerDensityGapSolution P F B (E k) β
        (paddedGapPositions x (dyadicGapPadding k))) ∧
      ∀ (i : ℤ) (r : ℚ), ∀ᵐ ω ∂P,
        Tendsto (fun k => E k i (r : ℝ).toNNReal ω) atTop
          (𝓝 (realGaps (fun j => Y j (r : ℝ).toNNReal ω) i))

/-- The earlier envelope limit input is proved from the source's named
external comparison, regularity, existence, uniqueness, and padding facts. -/
theorem tsaiRegularEnvelopeLimitInput_of_tsai
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hGapUnique : TsaiRegularGapUniquenessInput.{u})
    (hPadding : TsaiRegularGreatestPaddingInput.{u}) : TsaiRegularEnvelopeLimitInput.{u} := by
  intro Ω m P hP F B β κ ρ p x a hβ hκ hκ₁ hρ hp hB hx ha
  obtain ⟨Y, hY⟩ := hExist P F B β κ ρ p x hβ hκ hκ₁ hρ hp hB hx
  obtain ⟨E, hGreatest, hLimit⟩ := hPadding P F B Y β κ ρ p x hβ hκ hκ₁ hρ hp hB hx hY
  obtain ⟨N₀, density, L, hPos, _, hL, hLower⟩ :=
    exists_lower_envelope_canonical_approximation hExist hComparison hDensity hGapUnique
      hβ hκ hκ₁ hρ hp hB hx ha hY
  exact ⟨Y, hY, dyadicGapPadding, E, tsaiGreatestPaddingApproximation_dyadic hGreatest hLimit,
    N₀, density, L, fun N _ => hPos N, hL, hLower⟩




theorem theoremB_of_tsai
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hGapUnique : TsaiRegularGapUniquenessInput.{u})
    (hPadding : TsaiRegularGreatestPaddingInput.{u})
    (hDysonUnique : TsaiRegularDysonUniquenessInput.{u}) : TheoremB.{u} :=
  theoremB_of_tsai_envelopes hExist
    (tsaiRegularEnvelopeLimitInput_of_tsai hExist hComparison hDensity hGapUnique hPadding)
    hDysonUnique

/-- Theorem B with particle uniqueness derived from the regular gap uniqueness input. -/
theorem theoremB_of_tsai_gap_inputs
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hGapUnique : TsaiRegularGapUniquenessInput.{u})
    (hPadding : TsaiRegularGreatestPaddingInput.{u}) : TheoremB.{u} :=
  theoremB_of_tsai hExist hComparison hDensity hGapUnique hPadding
    (tsaiRegularDysonUniquenessInput_of_gapUniqueness hGapUnique)

/-- Theorem B from the Tsai construction, comparison, regular gap
uniqueness, and greatest-padding statements. Compact-time density
propagation and particle uniqueness are proved in the receiving project. -/
theorem theoremB_of_tsai_regular_gap_theory
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hGapUnique : TsaiRegularGapUniquenessInput.{u})
    (hPadding : TsaiRegularGreatestPaddingInput.{u}) : TheoremB.{u} :=
  theoremB_of_tsai_gap_inputs hExist hComparison tsaiGapDensityPropagationInput hGapUnique hPadding


end InfiniteDyson
