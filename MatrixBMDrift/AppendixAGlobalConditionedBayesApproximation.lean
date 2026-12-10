module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensor
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Random-time Bayes transport through genuine countable stopping approximations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Optional sampling at a bounded countable clock transports a bounded
progressively measurable observable against the terminal martingale weight. -/
theorem appendix_countable_stopped_weight_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (W U : Time → Ω → ℝ) (hW : Martingale W ℱ P) (hU : IsStronglyProgressive ℱ U)
    (C : ℝ) (hC : ∀ t w, ‖U t w‖ ≤ C)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime ℱ τ) (T : Time)
    (hT : ∀ w, τ w ≤ T) (hcount : (range τ).Countable) :
    (∫ w, W T w * stoppedValue U τ w ∂P) =
      ∫ w, stoppedValue W τ w * stoppedValue U τ w ∂P := by
  have hm := (measurable_stoppedValue hU hτ).stronglyMeasurable
  have hi : Integrable (W T * stoppedValue U τ) P :=
    (hW.integrable T).mul_bdd ((hm.mono (hτ.measurableSpace_le_of_le hT)).aestronglyMeasurable)
      (ae_of_all _ (fun w => hC _ w))
  have hce := condExp_mul_of_stronglyMeasurable_right hm hi (hW.integrable T)
  have hopt := hW.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  calc
    _ = ∫ w, P[W T * stoppedValue U τ | hτ.measurableSpace] w ∂P :=
      (integral_condExp (hτ.measurableSpace_le_of_le hT)).symm
    _ = _ := integral_congr_ae (hce.trans (hopt.symm.mul EventuallyEq.rfl))

/-- A bounded martingale weight can be transported to an actual random-time
limit using genuine bounded countable stopping clocks. Pointwise convergence
of the weight is needed only at that clock, not on every full trajectory. -/
theorem appendix_bayes_stopped_limit {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (W U : Time → Ω → ℝ) (hW : Martingale W ℱ P) (hU : IsStronglyProgressive ℱ U)
    (C B : ℝ) (hC : ∀ t w, ‖U t w‖ ≤ C) (hB : ∀ t w, ‖W t w‖ ≤ B)
    (T : Time) (τ : ℕ → Ω → WithTop Time) (hτ : ∀ k, IsStoppingTime ℱ (τ k))
    (hT : ∀ k w, τ k w ≤ T) (hcount : ∀ k, (range (τ k)).Countable)
    (Z V : Ω → ℝ)
    (hlimP : ∀ᵐ w ∂P, Tendsto (fun k => stoppedValue U (τ k) w) atTop (𝓝 (Z w)))
    (hlimQ : ∀ᵐ w ∂Q, Tendsto (fun k => stoppedValue U (τ k) w) atTop (𝓝 (Z w)))
    (hlimW : ∀ᵐ w ∂P, Tendsto (fun k => stoppedValue W (τ k) w) atTop (𝓝 (V w)))
    (hBayes : ∀ F : Ω → ℝ, StronglyMeasurable[ℱ T] F →
      (∫ w, F w ∂Q) = ∫ w, W T w * F w ∂P) :
    Integrable Z Q ∧ Integrable (fun w => V w * Z w) P ∧
      (∫ w, Z w ∂Q) = ∫ w, V w * Z w ∂P := by
  have hm (k) : StronglyMeasurable[ℱ T] (stoppedValue U (τ k)) :=
    stronglyMeasurable_stoppedValue_of_le hU (hτ k) (hT k)
  have hbound (k) (w) : ‖stoppedValue U (τ k) w‖ ≤ C := hC _ w
  have hZm : AEStronglyMeasurable Z Q := aestronglyMeasurable_of_tendsto_ae _
    (fun k => ((hm k).mono (ℱ.le T)).aestronglyMeasurable) hlimQ
  have hZb : ∀ᵐ w ∂Q, ‖Z w‖ ≤ C := hlimQ.mono (fun w hw =>
    le_of_tendsto hw.norm (Eventually.of_forall (fun k => hbound k w)))
  have hZi : Integrable Z Q := (integrable_const C).mono' hZm hZb
  have hPi (k) : Integrable (stoppedValue W (τ k)) P :=
    bounded_countable_stopped_integrable ℱ W hW (τ k) (hτ k) T (hT k) (hcount k)
  have hpmeas (k) : AEStronglyMeasurable (fun w => stoppedValue W (τ k) w * stoppedValue U (τ k) w) P :=
    (hPi k).aestronglyMeasurable.mul (((hm k).mono (ℱ.le T)).aestronglyMeasurable)
  have hpbound (k) : ∀ᵐ w ∂P,
      ‖stoppedValue W (τ k) w * stoppedValue U (τ k) w‖ ≤ B*C := by
    apply ae_of_all
    intro w
    rw [norm_mul]
    exact mul_le_mul (hB _ w) (hbound k w) (norm_nonneg _)
      ((norm_nonneg (W 0 w)).trans (hB 0 w))
  have hplim : ∀ᵐ w ∂P, Tendsto (fun k => stoppedValue W (τ k) w * stoppedValue U (τ k) w)
      atTop (𝓝 (V w*Z w)) := by
    filter_upwards [hlimW,hlimP] with w hw hu
    exact hw.mul hu
  have hVm : AEStronglyMeasurable (fun w => V w*Z w) P :=
    aestronglyMeasurable_of_tendsto_ae _ hpmeas hplim
  have hVb : ∀ᵐ w ∂P, ‖V w*Z w‖ ≤ B*C := by
    filter_upwards [hplim,ae_all_iff.mpr hpbound] with w hw hb
    exact le_of_tendsto hw.norm (Eventually.of_forall hb)
  have hVi : Integrable (fun w => V w*Z w) P := (integrable_const _).mono' hVm hVb
  have hqconv := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => ((hm k).mono (ℱ.le T)).aestronglyMeasurable) (integrable_const C)
    (fun k => ae_of_all _ (hbound k)) hlimQ
  have hpconv := tendsto_integral_of_dominated_convergence (fun _ => B*C) hpmeas
    (integrable_const _) hpbound hplim
  have he (k) : (∫ w, stoppedValue U (τ k) w ∂Q) =
      ∫ w, stoppedValue W (τ k) w * stoppedValue U (τ k) w ∂P :=
    (hBayes _ (hm k)).trans (appendix_countable_stopped_weight_integral P ℱ W U hW hU C hC
      (τ k) (hτ k) T (hT k) (hcount k))
  simp_rw [he] at hqconv
  exact ⟨hZi,hVi,(tendsto_nhds_unique hqconv hpconv)⟩

end MatrixBMDrift
