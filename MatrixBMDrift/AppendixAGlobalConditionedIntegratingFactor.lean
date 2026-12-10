module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-! Integration by parts against a bounded adapted finite-variation
weight, obtained directly from conditional expectation and Fubini. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace MatrixBMDrift

/-- A bounded complex weight known at the earlier time kills the mean
of the actual martingale increment on any earlier event. -/
theorem appendix_complex_martingale_weighted_increment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℂ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (H : Ω → ℂ) (hH : StronglyMeasurable[ℱ s] H) (C : ℝ) (hC : ∀ ω, ‖H ω‖ ≤ C) :
    (∫ ω in A, H ω * (M t ω - M s ω) ∂P) = 0 := by
  let F : Ω → ℂ := M t - M s
  have hi : Integrable F P := (hM.integrable t).sub (hM.integrable s)
  have h_prod : Integrable (fun ω => H ω * F ω) P :=
    hi.bdd_mul ((hH.mono (ℱ.le s)).aestronglyMeasurable) (ae_of_all _ hC)
  have hDiff : P[F | ℱ s] =ᵐ[P] 0 := by
    apply (condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s)).trans
    filter_upwards [hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with ω ht hs
    simp [ht, hs]
  have hMul := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hH h_prod hi
  change (∫ ω in A, H ω * F ω ∂P) = 0
  rw [← setIntegral_condExp (ℱ.le s) h_prod hA]
  have hZero : P[fun ω => H ω * F ω | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [hMul,hDiff] with ω hm hd
    change _ = (0 : ℂ)
    exact hm.trans (by simp [hd])
  exact (setIntegral_congr_ae (ℱ.le s A hA) (hZero.mono fun _ hh _ => hh)).trans
    (by simp)

/-- Deterministic Fubini version of the integration-by-parts increment
for a bounded adapted complex weight with a Lebesgue-time density. -/
theorem appendix_complex_martingale_integral_weighted_increment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℂ} (hM : Martingale M ℱ P)
    (hMm : Measurable (Function.uncurry M)) (B : ℝ) (hB : ∀ t ω, ‖M t ω‖ ≤ B)
    (G : ℝ≥0 → Ω → ℂ) (hG : StronglyAdapted ℱ G) (hGm : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ t ω, ‖G t ω‖ ≤ C) {s t : ℝ≥0}
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    IntegrableOn (fun ω => ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω * (M t ω-M r.toNNReal ω))
      A P ∧
    (∫ ω in A, (∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω * (M t ω-M r.toNNReal ω)) ∂P) = 0 := by
  let ν := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  let F (r : ℝ) (ω : Ω) := G r.toNNReal ω * (M t ω-M r.toNNReal ω)
  have hc : Measurable (fun p : ℝ × Ω => (p.1.toNNReal,p.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hFm : Measurable (Function.uncurry F) :=
    (hGm.comp hc).mul (((hM.stronglyMeasurable t).mono (ℱ.le t)).measurable.comp
      measurable_snd |>.sub (hMm.comp hc))
  have hC0 (r : ℝ) (ω : Ω) : 0 ≤ C := (norm_nonneg _).trans (hC r.toNNReal ω)
  have hB0 (ω : Ω) : 0 ≤ B := (norm_nonneg _).trans (hB t ω)
  let : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hProd : Integrable (Function.uncurry F) (ν.prod (P.restrict A)) := by
    apply Integrable.of_bound hFm.aestronglyMeasurable (C * (B+B))
    exact ae_of_all _ fun ⟨r,ω⟩ => by
      change ‖G r.toNNReal ω * (M t ω - M r.toNNReal ω)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hC _ _) ((norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _)))
        (norm_nonneg _) (hC0 r ω)
  have hSlice : ∀ᵐ r ∂ν, (∫ ω in A, F r ω ∂P) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : s ≤ r.toNNReal := by exact_mod_cast hr.1.le.trans (Real.le_coe_toNNReal r)
    have ht : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr hr.2
    exact appendix_complex_martingale_weighted_increment hM ht (ℱ.mono hs A hA)
      (G r.toNNReal) (hG r.toNNReal) C (hC r.toNNReal)
  refine ⟨hProd.swap.integral_prod_left,?_⟩
  change (∫ ω, (∫ r, F r ω ∂ν) ∂P.restrict A) = 0
  rw [← integral_integral_swap hProd, integral_congr_ae hSlice, integral_zero]

/-- The event-tested integration-by-parts identity for a bounded
adapted weight whose increments are time integrals of its density. -/
theorem appendix_complex_martingale_finiteVariation_weight
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℂ} (hM : Martingale M ℱ P)
    (hMm : Measurable (Function.uncurry M)) (B : ℝ) (hB : ∀ t ω, ‖M t ω‖ ≤ B)
    (H G : ℝ≥0 → Ω → ℂ) (hH : StronglyAdapted ℱ H) (D : ℝ) (hD : ∀ t ω, ‖H t ω‖ ≤ D)
    (hG : StronglyAdapted ℱ G) (hGm : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ t ω, ‖G t ω‖ ≤ C) {s t : ℝ≥0} (hst : s ≤ t)
    (hPrimitive : ∀ᵐ ω ∂P, H t ω - H s ω = ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    IntegrableOn (fun ω => H t ω * M t ω - H s ω * M s ω -
      ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω * M r.toNNReal ω) A P ∧
    (∫ ω in A, (H t ω * M t ω - H s ω * M s ω -
      ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω * M r.toNNReal ω) ∂P) = 0 := by
  let I := Ioc (s : ℝ) (t : ℝ)
  let R (ω : Ω) := H s ω * (M t ω-M s ω)
  let S (ω : Ω) := ∫ r in I, G r.toNNReal ω * (M t ω-M r.toNNReal ω)
  have hR : Integrable R P := ((hM.integrable t).sub (hM.integrable s)).bdd_mul
    (((hH s).mono (ℱ.le s)).aestronglyMeasurable) (ae_of_all _ (hD s))
  obtain ⟨hS,hS0⟩ := appendix_complex_martingale_integral_weighted_increment hM hMm B hB
    G hG hGm C hC (s := s) (t := t) hA
  have hR0 : (∫ ω in A, R ω ∂P) = 0 :=
    appendix_complex_martingale_weighted_increment hM hst hA (H s) (hH s) D (hD s)
  have hId : ∀ᵐ ω ∂P, H t ω * M t ω - H s ω * M s ω -
      (∫ r in I, G r.toNNReal ω * M r.toNNReal ω) = R ω + S ω := by
    filter_upwards [hPrimitive] with ω hp
    have hGr : Measurable (fun r : ℝ => G r.toNNReal ω) :=
      hGm.comp (continuous_real_toNNReal.measurable.prodMk measurable_const)
    have hMr : Measurable (fun r : ℝ => M r.toNNReal ω) :=
      hMm.comp (continuous_real_toNNReal.measurable.prodMk measurable_const)
    have hGi : IntegrableOn (fun r : ℝ => G r.toNNReal ω) I :=
      Integrable.of_bound hGr.aestronglyMeasurable C (ae_of_all _ fun r => hC _ _)
    have hGM : IntegrableOn (fun r : ℝ => G r.toNNReal ω * M r.toNNReal ω) I :=
      hGi.mul_bdd hMr.aestronglyMeasurable (ae_of_all _ fun r => hB _ _)
    change _ = _ + ∫ r in I, G r.toNNReal ω * (M t ω-M r.toNNReal ω)
    rw [show (fun r : ℝ => G r.toNNReal ω * (M t ω-M r.toNNReal ω)) =
      (fun r : ℝ => G r.toNNReal ω * M t ω - G r.toNNReal ω * M r.toNNReal ω) from
      funext fun r => mul_sub _ _ _]
    rw [integral_sub (hGi.mul_const _) hGM, integral_mul_const, ← hp]
    dsimp [R]
    ring
  refine ⟨(hR.integrableOn.add hS).congr
    (ae_mono Measure.restrict_le_self (hId.mono fun _ h => h.symm)),?_⟩
  rw [integral_congr_ae (ae_mono Measure.restrict_le_self hId),
    integral_add hR.integrableOn hS, hR0,hS0,zero_add]

/-- Once the deterministic product rule cancels the compensator, the
integrating factor times the original process is a genuine martingale. -/
theorem appendix_complex_martingale_of_integrating_factor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℂ} (hM : Martingale M ℱ P)
    (hMm : Measurable (Function.uncurry M)) (B : ℝ) (hB : ∀ t ω, ‖M t ω‖ ≤ B)
    (H G C Z : ℝ≥0 → Ω → ℂ) (hH : StronglyAdapted ℱ H) (DH : ℝ) (hDH : ∀ t ω, ‖H t ω‖ ≤ DH)
    (hG : StronglyAdapted ℱ G) (hGm : Measurable (Function.uncurry G))
    (DG : ℝ) (hDG : ∀ t ω, ‖G t ω‖ ≤ DG)
    (hPrimitive : ∀ s t : ℝ≥0, s ≤ t →
      ∀ᵐ ω ∂P, H t ω-H s ω = ∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω)
    (hCancel : ∀ s t : ℝ≥0, s ≤ t →
      ∀ᵐ ω ∂P, H t ω*C t ω-H s ω*C s ω =
        -(∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω*M r.toNNReal ω))
    (hZ : StronglyAdapted ℱ Z) (DZ : ℝ) (hDZ : ∀ t ω, ‖Z t ω‖ ≤ DZ)
    (hDec : ∀ t, ∀ᵐ ω ∂P, Z t ω = M t ω + C t ω) :
    Martingale (fun t ω => H t ω * Z t ω) ℱ P := by
  let W := fun t ω => H t ω * Z t ω
  have hWa : StronglyAdapted ℱ W := fun t => (hH t).mul (hZ t)
  have hi (t : ℝ≥0) : Integrable (W t) P := by
    apply Integrable.of_bound ((hWa t).mono (ℱ.le t)).aestronglyMeasurable (DH*DZ)
    exact ae_of_all _ fun ω => by
      rw [show W t ω = H t ω * Z t ω from rfl, norm_mul]
      exact mul_le_mul (hDH t ω) (hDZ t ω) (norm_nonneg _) ((norm_nonneg _).trans (hDH t ω))
  refine ⟨hWa,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) _ (hWa s).aestronglyMeasurable
  intro A hA _
  have hWeight := (appendix_complex_martingale_finiteVariation_weight hM hMm B hB H G hH DH hDH
    hG hGm DG hDG hst (hPrimitive s t hst) hA).2
  have hEq : ∀ᵐ ω ∂P, W t ω - W s ω = H t ω*M t ω-H s ω*M s ω -
      (∫ r in Ioc (s : ℝ) (t : ℝ), G r.toNNReal ω*M r.toNNReal ω) := by
    filter_upwards [hDec s,hDec t,hCancel s t hst] with ω hs ht hc
    dsimp only [W]
    rw [hs,ht,mul_add,mul_add]
    linear_combination hc
  have h := integral_congr_ae (ae_mono (Measure.restrict_le_self (s := A)) hEq)
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,hWeight,sub_eq_zero] at h
  exact h.symm

end MatrixBMDrift
