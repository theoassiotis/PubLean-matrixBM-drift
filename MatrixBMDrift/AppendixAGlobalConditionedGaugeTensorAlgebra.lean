module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorMartingale
public import MatrixBMDrift.AppendixAGeneratorWide

/-! # Exact finite tensor expansion of the survival gauge -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The scalar ratio in a permutation term of the determinant/product gauge. -/
def appendixGaugeTensorFactor {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) (z : ℝ) : ℝ :=
  D.eigenfunction (rate (σ j)) z / D.eigenfunction (rate j) z

/-- The physical survival gauge is literally a finite signed sum of scalar
ratio tensors. Total division makes the identity valid even off the interval. -/
theorem survivalQuotient_eq_gauge_tensor_sum {n : ℕ} (D : DiffusionFamily)
    (rate y : Row n) :
    survivalQuotient D rate y = ∑ σ : Equiv.Perm (Fin n),
      (↑(Equiv.Perm.sign σ) : ℝ) * appendixTensorTest (appendixGaugeTensorFactor D rate σ) y := by
  classical
  simp only [survivalQuotient,determinantH,Matrix.det_apply',Matrix.of_apply,
    Finset.sum_div,mul_div_assoc,appendixTensorTest,appendixGaugeTensorFactor,
    Finset.prod_div_distrib]

/-- Multiplying by a scalar tensor preserves the finite tensor description. -/
theorem survivalQuotient_mul_tensor_eq_sum {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (f : Fin n → ℝ → ℝ) (y : Row n) :
    survivalQuotient D rate y * appendixTensorTest f y = ∑ σ : Equiv.Perm (Fin n),
      (↑(Equiv.Perm.sign σ) : ℝ) * appendixTensorTest
        (fun j z => appendixGaugeTensorFactor D rate σ j z * f j z) y := by
  rw [survivalQuotient_eq_gauge_tensor_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [appendixTensorTest,Finset.prod_mul_distrib]
  ring

/-- Coordinate freezing factors an actual tensor state test. -/
theorem appendixTensorTest_update {n : ℕ} (f : Fin n → ℝ → ℝ) (y : Row n)
    (i : Fin n) (z : ℝ) :
    appendixTensorTest f (Function.update y i z) =
      (∏ j ∈ Finset.univ.erase i, f j (y j)) * f i z := by
  classical
  unfold appendixTensorTest
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    exact congrArg (f j) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  · simp

/-- The finite tensor generator is precisely the literal wide row generator. -/
theorem appendixTensorGenerator_eq_wideRowGenerator {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (f : Fin n → ℝ → ℝ) (y : Row n) :
    appendixTensorGenerator f (fun i => diffusionGenerator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)) y =
      appendixWideRowGenerator D.a D.b D.eigenfunction rate (appendixTensorTest f) y := by
  unfold appendixTensorGenerator appendixWideRowGenerator
  apply Finset.sum_congr rfl
  intro i _
  simp only [appendixTensorTest_update,diffusionGenerator_const_mul]

end MatrixBMDrift
