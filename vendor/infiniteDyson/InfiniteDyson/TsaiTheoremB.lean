module

public import InfiniteDyson.TsaiPaddedGreatest
public import InfiniteDyson.TsaiPaddedLimitPositivityDyadic
public import InfiniteDyson.TsaiVanishingPaddingDensity

/-! The remaining external estimates for Theorem B of Assiotis–Li,
arXiv:2609.26386v1, supplied by the checked Tsai construction. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InfiniteDyson

universe u

/-- The compact block-density bound of Tsai Proposition 6.3 for the
dyadic infimum, with the tail anchors derived from the stationary barriers. -/
theorem tsaiDyadicPaddingBlockDensityInput : TsaiDyadicPaddingBlockDensityInput.{u} := by
  intro Ω m P hP F B β κ ρ p x E hβ hκ hκ₁ hρ hp hB hx hE
  have hA (n : ℕ) :=
    (hE n).ae_tsaiCompactTailAnchors hB hβ (dyadicGapPadding_pos n) (fun i => by
      rw [realGaps_paddedGapPositions]
      exact le_max_right _ _)
  have hD := ae_tsai_dyadicPadding_limit_densities hB hβ hκ hκ₁ hρ hx E hE (ae_all_iff.mpr hA)
  exact hD.mono fun _ h => h.1

/-- Theorem B of Assiotis and Li, arXiv:2609.26386v1, with all
proof inputs discharged. -/
theorem theoremB : TheoremB.{u} :=
  theoremB_of_tsai_dyadic_padding tsaiBoundedBelowGreatestGapInput
    tsaiDyadicPaddingBlockDensityInput tsaiDyadicPaddingLocalPositivityInput

end InfiniteDyson
