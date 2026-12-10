module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesRunning
public import Mathlib.Topology.TietzeExtension

/-! # Bounded continuous chart extensions for conditional Fubini -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem appendix_exists_bounded_continuous_extension {n : ℕ} (K : Set (Row n))
    (hK : IsCompact K) (f : Row n → ℝ) (hf : ContinuousOn f K) :
    ∃ F : Row n → ℝ, Continuous F ∧ (∃ C : ℝ, ∀ y, ‖F y‖ ≤ C) ∧ EqOn F f K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fc : C(K,ℝ) := ⟨fun y => f y,continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨C,hC0,hC⟩ := (isCompact_range fc.continuous).isBounded.exists_pos_norm_le
  have hfc (y : K) : fc y ∈ Icc (-C) C := by
    have hh := hC _ (mem_range_self y)
    exact abs_le.mp hh
  obtain ⟨F,hFb,hFe⟩ := fc.exists_restrict_eq_forall_mem_of_closed hfc
    (show (Icc (-C) C).Nonempty from ⟨0,by linarith,by linarith⟩) hK.isClosed
  refine ⟨F,F.continuous,⟨C,fun y => abs_le.mpr (hFb y)⟩,?_⟩
  intro y hy
  exact congrArg (fun g : C(K,ℝ) => g ⟨y,hy⟩) hFe

theorem appendixPartial_tensor {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin n) (y : Row n) :
    appendixPartial (appendixTensorTest f) i y =
      (∏ j ∈ Finset.univ.erase i, f j (y j))*deriv (f i) (y i) := by
  simp only [appendixPartial,appendixTensorTest_update,deriv_const_mul_field]

theorem appendixSecondPartial_tensor {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin n) (y : Row n) :
    appendixSecondPartial (appendixTensorTest f) i y =
      (∏ j ∈ Finset.univ.erase i, f j (y j))*iteratedDeriv 2 (f i) (y i) := by
  simp only [appendixSecondPartial,appendixTensorTest_update,iteratedDeriv_const_mul_field]

theorem DiffusionFamily.IsAdmissible.appendixSingularTensorGenerator_continuousOn
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) :
    ContinuousOn (appendixSingularTensorGenerator D rate f) (appendixRegularDomain D rate) := by
  classical
  intro y hy
  have hd : ContinuousAt (appendixSingularDrift D rate) y :=
    ((hD.appendix_coefficients_contDiffOn rate hr).1.contDiffAt
      ((hD.isOpen_appendixRegularDomain rate hr).mem_nhds hy)).continuousAt
  have hprod (i : Fin n) : Continuous (fun z : Row n => ∏ j ∈ Finset.univ.erase i, f j (z j)) :=
    continuous_finsetProd _ (fun j _ => (hf j).continuous.comp (continuous_apply j))
  have hder (i : Fin n) : Continuous (deriv (f i)) := by
    simpa only [iteratedDeriv_one] using (hf i).continuous_iteratedDeriv 1 (by simp)
  have hdd (i : Fin n) : Continuous (iteratedDeriv 2 (f i)) :=
    (hf i).continuous_iteratedDeriv 2 (by simp)
  apply ContinuousAt.continuousWithinAt
  unfold appendixSingularTensorGenerator
  simp only [appendixPartial_tensor,appendixSecondPartial_tensor]
  apply tendsto_finsetSum
  intro i _
  have ha : ContinuousAt (fun z : Row n => D.a (z i)) y :=
    (hD.1.2.1.continuousOn.continuousAt (D.isOpen_interval.mem_nhds (hy.1 i))).comp
      (f := fun z : Row n => z i) (continuous_apply i).continuousAt
  exact (ha.mul ((hprod i).mul ((hdd i).comp (continuous_apply i))).continuousAt).add
    (((continuous_apply i).continuousAt.comp hd).mul
      ((hprod i).mul ((hder i).comp (continuous_apply i))).continuousAt)

theorem DiffusionFamily.IsAdmissible.survivalQuotient_continuousOn_regular
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate : Row n)
    (hr : ∀ i, 0 ≤ rate i) :
    ContinuousOn (survivalQuotient D rate) (appendixRegularDomain D rate) := by
  intro y hy
  have hW : appendixProductWeight D.eigenfunction rate y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hy.1 i)).ne')
  exact (((hD.appendix_determinant_contDiffOn rate hr).contDiffAt
    ((isOpen_appendixCoordinateDomain D n).mem_nhds hy.1)).continuousAt.div
      (hD.appendix_product_contDiffAt rate y hr hy.1).continuousAt hW).continuousWithinAt

end MatrixBMDrift
