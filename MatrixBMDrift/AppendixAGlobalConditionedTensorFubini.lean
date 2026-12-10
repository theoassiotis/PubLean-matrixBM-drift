module
public import MatrixBMDrift.AppendixAGlobalConditionedProduct
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Deterministic bounded Fubini tools for the independent compact tests -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Bounded continuous path observables have continuous restricted expectations. -/
theorem tensor_continuous_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℝ → Ω → ℝ)
    (hm : ∀ r, Measurable (F r)) (hc : ∀ w, Continuous (fun r => F r w))
    (C : ℝ) (hb : ∀ r w, ‖F r w‖ ≤ C) :
    Continuous (fun r => ∫ w, F r w ∂μ) :=
  continuous_of_dominated (fun r => (hm r).aestronglyMeasurable)
    (fun r => ae_of_all _ (hb r)) (integrable_const C)
    (ae_of_all _ hc)

/-- The bounded deterministic-time integral can be exchanged with expectation. -/
theorem tensor_integral_swap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℝ → Ω → ℝ)
    (hm : ∀ r, Measurable (F r)) (hc : ∀ w, Continuous (fun r => F r w))
    (C : ℝ) (hb : ∀ r w, ‖F r w‖ ≤ C) (a b : ℝ) (hab : a ≤ b) :
    Integrable (fun w => ∫ r in a..b, F r w) μ ∧
      (∫ w, (∫ r in a..b, F r w) ∂μ) = ∫ r in a..b, ∫ w, F r w ∂μ := by
  have hm' : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod μ) :=
    (integrable_const C).mono' hm'.aestronglyMeasurable
      (ae_of_all _ (fun p => hb p.1 p.2))
  simp only [intervalIntegral.integral_of_le hab]
  exact ⟨hi.swap.integral_prod_left, integral_integral_swap hi |>.symm⟩

/-- A finite product of differentiable scalar expectation equations obeys the
sum-of-factor generator equation. This is ordinary deterministic calculus. -/
theorem tensor_product_integral_equation {n : ℕ} (m g : Fin n → ℝ → ℝ)
    (s t : ℝ) (hst : s ≤ t) (hm : ∀ i, Continuous (m i))
    (hg : ∀ i, Continuous (g i))
    (he : ∀ i r, s ≤ r → m i r = m i s + ∫ u in s..r, g i u) :
    (∏ i, m i t) - (∏ i, m i s) =
      ∫ r in s..t, ∑ i, (∏ j ∈ Finset.univ.erase i, m j r) * g i r := by
  classical
  have hd (r : ℝ) (hr : r ∈ Ioo s t) (i : Fin n) : HasDerivAt (m i) (g i r) r := by
    have heq : m i =ᶠ[𝓝 r] (fun v => m i s + ∫ u in s..v, g i u) := by
      filter_upwards [eventually_gt_nhds hr.1] with v hv
      exact he i v hv.le
    exact ((hg i).integral_hasStrictDerivAt s r).hasDerivAt.const_add _ |>.congr_of_eventuallyEq heq
  have hp : Continuous (fun r => ∏ i, m i r) := continuous_finsetProd _ (fun i _ => hm i)
  have hq : Continuous (fun r => ∑ i, (∏ j ∈ Finset.univ.erase i, m j r) * g i r) :=
    continuous_finsetSum _ (fun i _ => (continuous_finsetProd _ (fun j _ => hm j)).mul (hg i))
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hp.continuousOn
  · intro r hr
    simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd (fun i (_ : i ∈ Finset.univ) => hd r hr i)
  · exact hq.intervalIntegrable _ _

end MatrixBMDrift
