module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorRegularity

/-! # The actual coupled compact test under the independent path law -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

private theorem tensor_marked_product {n : ℕ} (f G : Fin n → ℝ) (i : Fin n) :
    (∏ j, if j = i then G j else f j) = (∏ j ∈ Finset.univ.erase i, f j) * G i := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase] at hj
  simp only [hj.1,ite_false]

/-- Integrability of the genuine coupled compensator follows from bounded scalar
state tests and generators, rather than a vector martingale assumption. -/
theorem integrable_appendixTensorCompensator {n : ℕ}
    (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (f G : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (G i))
    (C B : Fin n → ℝ) (hC : ∀ i x, ‖f i x‖ ≤ C i) (hB : ∀ i x, ‖G i x‖ ≤ B i)
    (t : Time) : Integrable (appendixTensorCompensator f G t) (Measure.pi μ) := by
  have hi (u : Time) : Integrable (fun w : EnsemblePath n => appendixTensorTest f (observe u w))
      (Measure.pi μ) :=
    (integrable_const (∏ i, C i)).mono'
      (((continuous_appendixTensorTest f hf).measurable.comp (measurable_observe u)).aestronglyMeasurable)
      (ae_of_all _ (fun w => norm_appendixTensorTest_le f C hC _))
  have hm (r : ℝ) : Measurable (fun w : EnsemblePath n => appendixTensorGenerator f G (observe r.toNNReal w)) :=
    (continuous_appendixTensorGenerator f G hf hG).measurable.comp (measurable_observe _)
  have hc (w : EnsemblePath n) : Continuous (fun r : ℝ => appendixTensorGenerator f G (observe r.toNNReal w)) :=
    (continuous_appendixTensorGenerator f G hf hG).comp
      (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal))
  have hiG := tensor_integral_swap (Measure.pi μ) _ hm hc _
    (fun _ _ => norm_appendixTensorGenerator_le f G C B hC hB _) 0 t t.coe_nonneg
  exact ((hi t).sub (hi 0)).sub hiG.1

/-- Conditional deterministic Fubini on every full-history rectangle gives the
sum-of-factor generator identity for the coupled state product. -/
theorem independent_tensor_history_rectangle {n : ℕ}
    (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (a b f : Fin n → ℝ → ℝ)
    (hM : ∀ i, HasDiffusionTestMartingaleIdentities (μ i) (a i) (b i) (f i))
    (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (diffusionGenerator (a i) (b i) (f i)))
    (C B : Fin n → ℝ) (hC : ∀ i x, ‖f i x‖ ≤ C i)
    (hB : ∀ i x, ‖diffusionGenerator (a i) (b i) (f i) x‖ ≤ B i)
    (s t : Time) (hst : s ≤ t) (V : Fin n → Set RealPath)
    (hV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i)) :
    (∫ w in univ.pi V, appendixTensorCompensator f
        (fun i => diffusionGenerator (a i) (b i) (f i)) t w ∂Measure.pi μ) =
      ∫ w in univ.pi V, appendixTensorCompensator f
        (fun i => diffusionGenerator (a i) (b i) (f i)) s w ∂Measure.pi μ := by
  classical
  let G := fun i => diffusionGenerator (a i) (b i) (f i)
  let ν := fun i => (μ i).restrict (V i)
  let m := fun (i : Fin n) (r : ℝ) => ∫ w, f i (w.val r.toNNReal) ∂ν i
  let g := fun (i : Fin n) (r : ℝ) => ∫ w, G i (w.val r.toNNReal) ∂ν i
  have hm (i) : Continuous (m i) := tensor_continuous_integral (ν i) _
    (fun r => (hf i).measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe))
    (fun w => (hf i).comp (w.property.comp continuous_real_toNNReal)) (C i) (fun _ w => hC i _)
  have hg (i) : Continuous (g i) := tensor_continuous_integral (ν i) _
    (fun r => (hG i).measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe))
    (fun w => (hG i).comp (w.property.comp continuous_real_toNNReal)) (B i) (fun _ w => hB i _)
  have he (i : Fin n) (r : ℝ) (hsr : (s : ℝ) ≤ r) :
      m i r = m i s + ∫ u in (s : ℝ)..r, g i u := by
    simpa only [m,g,ν,G,Real.toNNReal_coe] using
      (hM i).restricted_expectation_equation (hf i) (hG i) (C i) (B i) (hC i) (hB i) s (V i) (hV i) r hsr
  have hprod := tensor_product_integral_equation m g s t (by exact_mod_cast hst) hm hg he
  have hiF (r : ℝ) : Integrable (fun w : EnsemblePath n => appendixTensorTest f (observe r.toNNReal w))
      (Measure.pi ν) := by
    change Integrable (fun w : EnsemblePath n => ∏ i, f i ((w i).val r.toNNReal)) (Measure.pi ν)
    apply Integrable.fintype_prod (f := fun i (w : RealPath) => f i (w.val r.toNNReal))
    intro i
    exact (integrable_const (C i)).mono'
      ((hf i).measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)).aestronglyMeasurable
      (ae_of_all _ (fun w => hC i _))
  have hF (r : ℝ) : (∫ w : EnsemblePath n, appendixTensorTest f (observe r.toNNReal w) ∂Measure.pi ν) = ∏ i, m i r := by
    exact integral_fintype_prod_eq_prod (fun i (w : RealPath) => f i (w.val r.toNNReal))
  have hGm (r : ℝ) : Measurable (fun w : EnsemblePath n => appendixTensorGenerator f G (observe r.toNNReal w)) :=
    (continuous_appendixTensorGenerator f G hf hG).measurable.comp (measurable_observe _)
  have hGc (w : EnsemblePath n) : Continuous (fun r : ℝ => appendixTensorGenerator f G (observe r.toNNReal w)) :=
    (continuous_appendixTensorGenerator f G hf hG).comp
      (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal))
  have hswap (u : Time) := tensor_integral_swap (Measure.pi ν) _ hGm hGc _
    (fun _ _ => norm_appendixTensorGenerator_le f G C B hC hB _) 0 u u.coe_nonneg
  have hfactor (r : ℝ) : (∫ w : EnsemblePath n, appendixTensorGenerator f G (observe r.toNNReal w) ∂Measure.pi ν) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, m j r) * g i r := by
    have hmark (i : Fin n) : Integrable (fun w : EnsemblePath n =>
        ∏ j, if j=i then G j (w j |>.val r.toNNReal) else f j (w j |>.val r.toNNReal)) (Measure.pi ν) := by
      apply Integrable.fintype_prod (f := fun j (w : RealPath) => if j=i then G j (w.val r.toNNReal) else f j (w.val r.toNNReal))
      intro j
      by_cases hj : j=i
      · simp only [hj,ite_true]
        exact (integrable_const (B i)).mono'
          ((hG i).measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)).aestronglyMeasurable
          (ae_of_all _ (fun w => hB i _))
      · simp only [hj,ite_false]
        exact (integrable_const (C j)).mono'
          ((hf j).measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)).aestronglyMeasurable
          (ae_of_all _ (fun w => hC j _))
    have heq (w : EnsemblePath n) : appendixTensorGenerator f G (observe r.toNNReal w) =
        ∑ i, ∏ j, if j=i then G j ((w j).val r.toNNReal) else f j ((w j).val r.toNNReal) := by
      unfold appendixTensorGenerator
      apply Finset.sum_congr rfl
      intro i _
      exact (tensor_marked_product (fun j => f j ((w j).val r.toNNReal))
        (fun j => G j ((w j).val r.toNNReal)) i).symm
    simp_rw [heq]
    rw [integral_finsetSum _ (fun i _ => hmark i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_fintype_prod_eq_prod (fun j (w : RealPath) =>
      if j=i then G j (w.val r.toNNReal) else f j (w.val r.toNNReal))]
    have hi (j : Fin n) : (∫ w : RealPath,
        (if j=i then G j (w.val r.toNNReal) else f j (w.val r.toNNReal)) ∂ν j) =
        if j=i then g j r else m j r := by
      by_cases hj : j=i <;> simp only [hj,ite_true,ite_false,m,g]
    simp_rw [hi]
    exact tensor_marked_product (fun j => m j r) (fun j => g j r) i
  have hcont : Continuous (fun r : ℝ => ∫ w : EnsemblePath n, appendixTensorGenerator f G (observe r.toNNReal w) ∂Measure.pi ν) :=
    tensor_continuous_integral (Measure.pi ν) _ hGm hGc _
      (fun _ _ => norm_appendixTensorGenerator_le f G C B hC hB _)
  have hexpand (u : Time) : (∫ w : EnsemblePath n, appendixTensorCompensator f G u w ∂Measure.pi ν) =
      (∏ i, m i u) - (∏ i, m i 0) -
        ∫ r in (0 : ℝ)..(u : ℝ), ∫ w : EnsemblePath n, appendixTensorGenerator f G (observe r.toNNReal w) ∂Measure.pi ν := by
    have hh : (∫ w : EnsemblePath n,
        appendixTensorTest f (observe (u : ℝ).toNNReal w) - appendixTensorTest f (observe (0 : ℝ).toNNReal w) -
          (∫ r in (0 : ℝ)..(u : ℝ), appendixTensorGenerator f G (observe r.toNNReal w)) ∂Measure.pi ν) =
        (∏ i, m i u) - (∏ i, m i 0) -
          ∫ r in (0 : ℝ)..(u : ℝ), ∫ w : EnsemblePath n, appendixTensorGenerator f G (observe r.toNNReal w) ∂Measure.pi ν := by
      rw [integral_sub (f := fun w => appendixTensorTest f (observe (u : ℝ).toNNReal w) -
        appendixTensorTest f (observe (0 : ℝ).toNNReal w)) ((hiF u).sub (hiF 0)) (hswap u).1,
        integral_sub (hiF u) (hiF 0),hF u,hF 0,(hswap u).2]
    simpa only [appendixTensorCompensator,Real.toNNReal_coe,Real.toNNReal_zero] using hh
  rw [Measure.restrict_pi_pi]
  change (∫ w, appendixTensorCompensator f G t w ∂Measure.pi ν) =
    ∫ w, appendixTensorCompensator f G s w ∂Measure.pi ν
  rw [hexpand t,hexpand s]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 s) (hcont.intervalIntegrable (μ := volume) (s : ℝ) t)
  simp_rw [hfactor] at hadd ⊢
  linarith

end MatrixBMDrift
