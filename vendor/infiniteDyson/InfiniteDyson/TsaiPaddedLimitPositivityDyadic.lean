module

public import InfiniteDyson.TsaiPaddedLimitPositivitySolutions
public import InfiniteDyson.TsaiRegularGapAssembly

/-! The exact dyadic-padding positivity input used in the canonical
Theorem B assembly, discharged by the checked Proposition 5.6 argument. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u

/-- The actual dyadic infimum has a strictly positive lower bound at each
fixed label on every compact time interval. No positivity input remains. -/
theorem tsaiDyadicPaddingLocalPositivityInput : TsaiDyadicPaddingLocalPositivityInput.{u} := by
  classical
  intro Ω m P hP F B β κ ρ p x E hβ _hκ _hκ1 hρ _hp hB hx hE hDensity
  choose δ _hδ hSol using fun n => (hE n).1
  have hAnti := ae_antitone_of_greatestLowerDensityGapSolutions
    (x := fun n => paddedGapPositions x (dyadicGapPadding n))
    (fun i n m hnm => by
      simp only [realGaps_paddedGapPositions]
      exact max_le_max_left _ (dyadicGapPadding_antitone hnm)) hE
  have hInitial : ∀ᵐ ω ∂P, ∀ i,
      0 < tsaiGapArrayLimit (fun n j v => E n j v ω) i 0 := by
    filter_upwards [ae_all_iff.mpr (fun n => (hSol n).ae_tsaiForcedGapEquation),
      ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hEq hZero
    intro i
    apply (hx.1 i).trans_le
    apply le_ciInf
    intro n
    have he := hEq n i 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero,
      hZero i, hZero (i+1), sub_self, realGaps_paddedGapPositions] at he
    change realGaps x i ≤ E n i 0 ω
    rw [he]
    exact le_max_left _ _
  exact ae_tsaiGapArrayLimit_compact_lower_of_solutions hB hβ (half_pos hρ)
    hSol hAnti hDensity hInitial

end
end InfiniteDyson
