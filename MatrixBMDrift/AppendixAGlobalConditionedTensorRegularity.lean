module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorScalar

/-! # Coupled tensor test and its sum-of-factor generator -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The finite product of scalar state tests. -/
def appendixTensorTest {n : ℕ} (f : Fin n → ℝ → ℝ) (y : Row n) : ℝ := ∏ i, f i (y i)

/-- The independent-coordinate generator applied to the actual product test. -/
def appendixTensorGenerator {n : ℕ} (f G : Fin n → ℝ → ℝ) (y : Row n) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, f j (y j)) * G i (y i)

/-- The coupled product test compensated by the sum-of-factor generator. -/
def appendixTensorCompensator {n : ℕ} (f G : Fin n → ℝ → ℝ)
    (t : Time) (w : EnsemblePath n) : ℝ :=
  appendixTensorTest f (observe t w) - appendixTensorTest f (observe 0 w) -
    ∫ r in (0 : ℝ)..(t : ℝ), appendixTensorGenerator f G (observe r.toNNReal w)

theorem continuous_appendixTensorTest {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (appendixTensorTest f) := by
  exact continuous_finsetProd _ (fun i _ => (hf i).comp (continuous_apply i))

theorem continuous_appendixTensorGenerator {n : ℕ} (f G : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (G i)) :
    Continuous (appendixTensorGenerator f G) := by
  classical
  exact continuous_finsetSum _ (fun i _ => (continuous_finsetProd _
    (fun j _ => (hf j).comp (continuous_apply j))).mul ((hG i).comp (continuous_apply i)))

theorem norm_appendixTensorTest_le {n : ℕ} (f : Fin n → ℝ → ℝ)
    (C : Fin n → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ C i) (y : Row n) :
    ‖appendixTensorTest f y‖ ≤ ∏ i, C i := by
  rw [appendixTensorTest, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i _)

theorem norm_appendixTensorGenerator_le {n : ℕ} (f G : Fin n → ℝ → ℝ)
    (C B : Fin n → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ C i) (hG : ∀ i x, ‖G i x‖ ≤ B i)
    (y : Row n) :
    ‖appendixTensorGenerator f G y‖ ≤ ∑ i, (∏ j ∈ Finset.univ.erase i, C j) * B i := by
  classical
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_prod]
  apply mul_le_mul
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hf j _)
  · exact hG i _
  · exact norm_nonneg _
  · exact Finset.prod_nonneg (fun j _ => (norm_nonneg (f j 0)).trans (hf j 0))

theorem measurable_appendixTensorCompensator {n : ℕ} (f G : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (G i)) (t : Time) :
    Measurable[naturalPast (observe (n:=n)) t] (appendixTensorCompensator f G t) := by
  let : MeasurableSpace (EnsemblePath n) := naturalPast observe t
  let H (r : ℝ) (w : EnsemblePath n) := appendixTensorGenerator f G (observe (min r.toNNReal t) w)
  have hH : Measurable (Function.uncurry H) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro w
      exact (continuous_appendixTensorGenerator f G hf hG).comp
        (continuous_pi (fun i => (w i).property.comp (continuous_real_toNNReal.min continuous_const)))
    · intro r
      exact (continuous_appendixTensorGenerator f G hf hG).measurable.comp
        (measurable_observe_naturalPast (min_le_right r.toNNReal t))
  have hInt : Measurable (fun w : EnsemblePath n => ∫ r in Ioc (0 : ℝ) (t : ℝ), H r w) :=
    (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have heq (w : EnsemblePath n) :
      (∫ r in (0 : ℝ)..(t : ℝ), appendixTensorGenerator f G (observe r.toNNReal w)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), H r w := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    simp only [H,min_eq_left hrt]
  unfold appendixTensorCompensator
  simp_rw [heq]
  exact (((continuous_appendixTensorTest f hf).measurable.comp (measurable_observe_naturalPast le_rfl)).sub
    ((continuous_appendixTensorTest f hf).measurable.comp (measurable_observe_naturalPast bot_le))).sub hInt

theorem continuous_appendixTensorCompensator_path {n : ℕ} (f G : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (G i)) (w : EnsemblePath n) :
    Continuous (fun t => appendixTensorCompensator f G t w) := by
  have hg : Continuous (fun r : ℝ => appendixTensorGenerator f G (observe r.toNNReal w)) :=
    (continuous_appendixTensorGenerator f G hf hG).comp
      (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal))
  have hp : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u,
      appendixTensorGenerator f G (observe r.toNNReal w)) := by
    exact continuous_iff_continuousAt.mpr fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  exact (((continuous_appendixTensorTest f hf).comp
    (continuous_pi (fun i => (w i).property))).sub continuous_const).sub
      (hp.comp continuous_subtype_val)

end MatrixBMDrift
