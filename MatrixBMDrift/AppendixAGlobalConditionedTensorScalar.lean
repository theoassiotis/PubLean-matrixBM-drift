module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorFubini

/-! # Scalar history equations prepared for deterministic tensorization -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem HasDiffusionTestMartingaleIdentities.restricted_expectation_equation
    {μ : Measure RealPath} [IsProbabilityMeasure μ] {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities μ a b f)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f))
    (C B : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (hB : ∀ x, ‖diffusionGenerator a b f x‖ ≤ B)
    (s : Time) (V : Set RealPath)
    (hV : MeasurableSet[naturalPast scalarObservation s] V) (r : ℝ) (hsr : (s : ℝ) ≤ r) :
    (∫ w in V, f (w.val r.toNNReal) ∂μ) = (∫ w in V, f (w.val s) ∂μ) +
      ∫ u in (s : ℝ)..r, ∫ w in V, diffusionGenerator a b f (w.val u.toNNReal) ∂μ := by
  let F := fun r : ℝ => fun w : RealPath => f (w.val r.toNNReal)
  let G := fun r : ℝ => fun w : RealPath => diffusionGenerator a b f (w.val r.toNNReal)
  have hFm (u : ℝ) : Measurable (F u) := hf.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  have hGm (u : ℝ) : Measurable (G u) := hG.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  have hGc (w : RealPath) : Continuous (fun u => G u w) := hG.comp (w.property.comp continuous_real_toNNReal)
  have hiF (u : ℝ) : Integrable (F u) (μ.restrict V) :=
    (integrable_const C).mono' (hFm u).aestronglyMeasurable (ae_of_all _ (fun w => hC _))
  have hgi : Continuous (fun u => ∫ w in V, G u w ∂μ) :=
    tensor_continuous_integral (μ.restrict V) G hGm hGc B (fun _ w => hB _)
  have hr0 : 0 ≤ r := s.coe_nonneg.trans hsr
  have he := hM.2 s r.toNNReal V (by exact_mod_cast (show (s : ℝ) ≤ (r.toNNReal : ℝ) by simpa [Real.toNNReal_of_nonneg hr0] using hsr)) hV
  have hexpand (u : ℝ) (hu : 0 ≤ u) :
      (∫ w in V, diffusionTestCompensator a b f u.toNNReal w ∂μ) =
      (∫ w in V, F u w ∂μ) - (∫ w in V, F 0 w ∂μ) -
        ∫ v in 0..u, ∫ w in V, G v w ∂μ := by
    have hi := tensor_integral_swap (μ.restrict V) G hGm hGc B (fun _ w => hB _) 0 u hu
    have hh : (∫ w in V, F u w - F 0 w - (∫ v in 0..u, G v w) ∂μ) =
        (∫ w in V, F u w ∂μ) - (∫ w in V, F 0 w ∂μ) -
          ∫ v in 0..u, ∫ w in V, G v w ∂μ := by
      rw [integral_sub (f := fun w => F u w - F 0 w) ((hiF u).sub (hiF 0)) hi.1,
        integral_sub (hiF u) (hiF 0), hi.2]
    simpa only [diffusionTestCompensator, Real.coe_toNNReal', max_eq_left hu,
      F, G, Real.toNNReal_zero] using hh
  have heR := hexpand r hr0
  have heS := hexpand (s : ℝ) s.coe_nonneg
  simp only [Real.toNNReal_coe] at heS
  rw [heR,heS] at he
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hgi.intervalIntegrable (μ := volume) 0 s) (hgi.intervalIntegrable (μ := volume) (s : ℝ) r)
  have hh : (∫ w in V, F r w ∂μ) = (∫ w in V, F s w ∂μ) +
      ∫ u in (s : ℝ)..r, ∫ w in V, G u w ∂μ := by linarith
  simpa only [F, G, Real.toNNReal_coe] using hh

end MatrixBMDrift
