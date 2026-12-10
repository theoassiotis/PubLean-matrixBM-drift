module

public import MatrixBMDrift.Section5BesqArrayRestartAttachment
public import InterlacingDiffusions.Stochastic.PositiveTimeSummablePushShells

/-! A sufficient, genuinely separate-regulator estimate for attachment.
The stopped chart payoffs may depend on a countable chart, but eventually
must read the actual individual regulator shell increments. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
namespace MatrixBMDrift
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- Summable expected stopped shell payoffs give precisely the separate
finite-push hypothesis used by `besqArrayJointRecord_attach_of_finite_pushes`.
No bound on a signed difference of pushes is substituted for this condition. -/
theorem besqArrayJointRecord_finite_pushes_of_summable_shells
    {n : ℕ} {𝒞 : Type*} [Countable 𝒞]
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hPos : ∀ k, 0 < a k)
    (hMono : ∀ᵐ p ∂ν, ∀ i : Particle n,
      Monotone (fun t : PositiveTime => (p t).2.1 i) ∧
      Monotone (fun t : PositiveTime => (p t).2.2.1 i))
    (payL payU : Particle n → 𝒞 → ℕ → C(PositiveTime,BesqArrayJointRecord n) → ℝ≥0∞)
    (hPayL : ∀ i c k, Measurable (payL i c k))
    (hPayU : ∀ i c k, Measurable (payU i c k))
    (hSumL : ∀ i c, (∑' k, ∫⁻ p, payL i c k p ∂ν) < ∞)
    (hSumU : ∀ i c, (∑' k, ∫⁻ p, payU i c k p ∂ν) < ∞)
    (hAgreeL : ∀ i, ∀ᵐ p ∂ν, ∃ (c : 𝒞) (j : ℕ), ∀ k ≥ j,
      payL i c k p = ENNReal.ofReal ((p ⟨a k,hPos k⟩).2.1 i-
        (p ⟨a (k+1),hPos (k+1)⟩).2.1 i))
    (hAgreeU : ∀ i, ∀ᵐ p ∂ν, ∃ (c : 𝒞) (j : ℕ), ∀ k ≥ j,
      payU i c k p = ENNReal.ofReal ((p ⟨a k,hPos k⟩).2.2.1 i-
        (p ⟨a (k+1),hPos (k+1)⟩).2.2.1 i)) :
    ∀ᵐ p ∂ν, ∀ i : Particle n,
      BddBelow (range (fun k => (p ⟨a k,hPos k⟩).2.1 i)) ∧
      BddBelow (range (fun k => (p ⟨a k,hPos k⟩).2.2.1 i)) := by
  have hL (i : Particle n) := ae_bddBelow_of_summable_chart_push_shells ν
    (fun k p => (p ⟨a k,hPos k⟩).2.1 i)
    (hMono.mono fun p hp _ _ h => (hp i).1 (hAnti h))
    (payL i) (hPayL i) (hSumL i) (hAgreeL i)
  have hU (i : Particle n) := ae_bddBelow_of_summable_chart_push_shells ν
    (fun k p => (p ⟨a k,hPos k⟩).2.2.1 i)
    (hMono.mono fun p hp _ _ h => (hp i).2 (hAnti h))
    (payU i) (hPayU i) (hSumU i) (hAgreeU i)
  filter_upwards [ae_all_iff.mpr hL,ae_all_iff.mpr hU] with p hl hu i
  exact ⟨hl i,hu i⟩

end MatrixBMDrift
