module

public import MatrixBMDrift.AppendixAGlobalConditionedIntegratingFactorClock

/-! Stop a genuine generator-test martingale, and cancel its complex
multiplicative drift by the canonical exponential integrating factor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBMDrift

/-- Deterministic finite-horizon bound on a time primitive of a bounded
process, valid at every sample point. -/
theorem appendix_norm_timePrimitive_le {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ≥0 → Ω → E) (C : ℝ) (hC : ∀ t ω, ‖A t ω‖ ≤ C) {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ‖appendixTimePrimitive A t ω‖ ≤ C * (T : ℝ) := by
  have hC0 := (norm_nonneg _).trans (hC 0 ω)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hC r.toNNReal ω)).trans ?_
  rw [sub_zero,abs_of_nonneg t.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hC0

/-- If a bounded continuous test has drift equal to a bounded continuous
rate times that test up to the stopping clock, its exact stopped
exponential correction is a martingale. -/
theorem appendix_stopped_exponential_integrating_factor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (q : Ω → ℝ≥0) (hq : Measurable q)
    (hqStop : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, q ω ≤ T)
    (A Z : ℝ≥0 → Ω → ℂ) (hAa : StronglyAdapted ℱ A) (hZa : StronglyAdapted ℱ Z)
    (hAc : ∀ ω, Continuous fun t => A t ω) (hZc : ∀ ω, Continuous fun t => Z t ω)
    (CA CZ : ℝ) (hCA : ∀ t ω, ‖A t ω‖ ≤ CA) (hCZ : ∀ t ω, ‖Z t ω‖ ≤ CZ)
    (hM : Martingale (fun t ω => Z (min t (q ω)) ω -
      appendixTimePrimitive (fun r ω => A r ω * Z r ω) (min t (q ω)) ω) ℱ P) :
    Martingale (fun t ω => Complex.exp (-(appendixTimePrimitive A (min t (q ω)) ω)) *
      Z (min t (q ω)) ω) ℱ P := by
  let cut (X : ℝ≥0 → Ω → ℂ) (t : ℝ≥0) (ω : Ω) := X (min t (q ω)) ω
  let E := cut (appendixTimePrimitive A)
  let H (t : ℝ≥0) (ω : Ω) := Complex.exp (-(E t ω))
  let G (t : ℝ≥0) (ω : Ω) := if t < q ω then -(H t ω * A t ω) else 0
  let C := cut (appendixTimePrimitive (fun r ω => A r ω * Z r ω))
  let Y := cut Z
  let M (t : ℝ≥0) (ω : Ω) := Y t ω - C t ω
  have haCut {X : ℝ≥0 → Ω → ℂ} (ha : StronglyAdapted ℱ X)
      (hc : ∀ ω, Continuous fun t => X t ω) : StronglyAdapted ℱ (cut X) := by
    have he : stoppedProcess X (fun ω => (q ω : WithTop ℝ≥0)) = cut X := by
      funext t ω
      rcases le_total t (q ω) with hl | hr
      · rw [stoppedProcess_eq_of_le (u := X) (τ := fun z => (q z : WithTop ℝ≥0))
          (show (t : WithTop ℝ≥0) ≤ q ω from WithTop.coe_le_coe.mpr hl)]
        exact congrArg (fun s => X s ω) (min_eq_left hl).symm
      · rw [stoppedProcess_eq_of_ge (u := X) (τ := fun z => (q z : WithTop ℝ≥0))
          (show (q ω : WithTop ℝ≥0) ≤ t from WithTop.coe_le_coe.mpr hr)]
        exact congrArg (fun s => X s ω) (min_eq_right hr).symm
    rw [← he]
    exact (ha.isStronglyProgressive_of_continuous hc).stronglyAdapted_stoppedProcess hqStop
  have hcCut {X : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun t => X t ω) (ω : Ω) :
      Continuous (fun t => cut X t ω) := (hc ω).comp (continuous_id.min continuous_const)
  have hEa : StronglyAdapted ℱ E := haCut
    (appendixTimePrimitive_adapted A (hAa.isStronglyProgressive_of_continuous hAc))
    (appendixTimePrimitive_continuous A hAc)
  have hEc (ω : Ω) : Continuous (fun t => E t ω) := hcCut (appendixTimePrimitive_continuous A hAc) ω
  have hHa : StronglyAdapted ℱ H := fun t => Complex.continuous_exp.comp_stronglyMeasurable (hEa t).neg
  have hHc (ω : Ω) : Continuous (fun t => H t ω) := Complex.continuous_exp.comp (hEc ω).neg
  have hMa : Martingale M ℱ P := hM
  have hMc (ω : Ω) : Continuous (fun t => M t ω) := (hcCut hZc ω).sub
    (hcCut (appendixTimePrimitive_continuous _ (fun ω => (hAc ω).mul (hZc ω))) ω)
  have hjoint {X : ℝ≥0 → Ω → ℂ} (ha : ∀ t, StronglyMeasurable (X t))
      (hc : ∀ ω, Continuous fun t => X t ω) : Measurable (Function.uncurry X) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc ha).measurable
  have hMm : Measurable (Function.uncurry M) := hjoint
    (fun t => (hMa.stronglyMeasurable t).mono (ℱ.le t)) hMc
  have hGa : StronglyAdapted ℱ G := by
    intro t
    have hS : MeasurableSet[ℱ t] {ω | t < q ω} := by
      simpa only [WithTop.coe_lt_coe] using hqStop.measurableSet_gt t
    exact ((hHa t).mul (hAa t)).neg.indicator hS
  have hGm : Measurable (Function.uncurry G) := by
    have hmH := hjoint (fun t => (hHa t).mono (ℱ.le t)) hHc
    have hmA := hjoint (fun t => (hAa t).mono (ℱ.le t)) hAc
    exact Measurable.ite (measurableSet_lt measurable_fst (hq.comp measurable_snd))
      (hmH.mul hmA).neg measurable_const
  have hCb (t : ℝ≥0) (ω : Ω) : ‖C t ω‖ ≤ (CA*CZ) * (T : ℝ) :=
    appendix_norm_timePrimitive_le (fun r ω => A r ω * Z r ω) (CA*CZ)
      (fun t ω => by
        rw [norm_mul]
        exact mul_le_mul (hCA t ω) (hCZ t ω) (norm_nonneg _) ((norm_nonneg _).trans (hCA t ω)))
      ((min_le_right _ _).trans (hT ω)) ω
  have hMb (t : ℝ≥0) (ω : Ω) : ‖M t ω‖ ≤ CZ + (CA*CZ) * (T : ℝ) :=
    (norm_sub_le _ _).trans (add_le_add (hCZ _ _) (hCb t ω))
  have hHb (t : ℝ≥0) (ω : Ω) : ‖H t ω‖ ≤ Real.exp (CA * (T : ℝ)) := by
    have hE := appendix_norm_timePrimitive_le A CA hCA ((min_le_right t (q ω)).trans (hT ω)) ω
    change ‖Complex.exp (-(E t ω))‖ ≤ _
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    exact ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hE))
  have hGb (t : ℝ≥0) (ω : Ω) : ‖G t ω‖ ≤ Real.exp (CA * (T : ℝ))*CA := by
    dsimp [G]
    split_ifs
    · rw [norm_neg,norm_mul]
      exact mul_le_mul (hHb t ω) (hCA t ω) (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans (hCA t ω))
  apply appendix_complex_martingale_of_integrating_factor hMa hMm _ hMb H G C Y
    hHa _ hHb hGa hGm _ hGb ?_ ?_ (haCut hZa hZc) CZ (fun t ω => hCZ _ _) ?_
  · intro s t hst
    exact ae_of_all _ fun ω =>
      (appendix_complex_stopped_factor_pathwise (fun r => A r ω) (fun r => Z r ω)
        (hAc ω) (hZc ω) (q ω) s t hst).1
  · intro s t hst
    exact ae_of_all _ fun ω =>
      (appendix_complex_stopped_factor_pathwise (fun r => A r ω) (fun r => Z r ω)
        (hAc ω) (hZc ω) (q ω) s t hst).2
  · intro t
    exact ae_of_all _ fun ω => by dsimp [M]; ring

end MatrixBMDrift
