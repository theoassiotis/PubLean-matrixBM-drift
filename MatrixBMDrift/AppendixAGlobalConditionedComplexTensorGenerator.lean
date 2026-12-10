module

public import MatrixBMDrift.AppendixAGlobalConditionedComplexTensorAlgebra

/-! # Complex scalar tensors and the literal singular generator -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- The complex tensor's literal sum-of-factor equation-(50) generator.
Derivatives are ordinary derivatives over the real scalar coordinate. -/
def appendixComplexSingularTensorGenerator {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (f : Fin n → ℝ → ℂ) (y : Row n) : ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, f j (y j)) *
    ((D.a (y i) : ℂ) * iteratedDeriv 2 (f i) (y i) +
      (appendixSingularDrift D rate y i : ℂ) * deriv (f i) (y i))

/-- The real and imaginary scalar projections commute with the real
second-order differential expression, with literal derivative coefficients. -/
theorem appendixComplexPart_scalarGenerator {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (b : Bool) (a d x : ℝ) :
    appendixComplexPartCLM b ((a : ℂ) * iteratedDeriv 2 f x + (d : ℂ) * deriv f x) =
      a * iteratedDeriv 2 (appendixComplexPartCLM b ∘ f) x +
        d * deriv (appendixComplexPartCLM b ∘ f) x := by
  rw [appendixComplexPart_iteratedDeriv hf b 2, appendixComplexPart_deriv hf b]
  simp only [Function.comp_apply]
  rw [← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul]
  rfl




theorem appendixSingularTensorGenerator_product_replacement {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (f : Fin n → ℝ → ℝ) (y : Row n) :
    appendixSingularTensorGenerator D rate f y =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j (y j)) *
        (D.a (y i) * iteratedDeriv 2 (f i) (y i) +
          appendixSingularDrift D rate y i * deriv (f i) (y i)) := by
  unfold appendixSingularTensorGenerator
  simp only [appendixPartial_tensor, appendixSecondPartial_tensor]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The entire complex singular generator is the same finite complex-linear
combination of the genuine real singular tensor generators as the position
test. Coefficients are constant and indexed by real/imaginary choices. -/
theorem appendixComplexSingularTensorGenerator_expansion {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) (y : Row n) :
    appendixComplexSingularTensorGenerator D rate f y =
      ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
        (appendixSingularTensorGenerator D rate (appendixComplexTensorRealTest f σ) y : ℂ) := by
  classical
  unfold appendixComplexSingularTensorGenerator
  simp_rw [appendixComplexMarkedProduct_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [appendixComplexPart_scalarGenerator (hf _)]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 1
  rw [appendixSingularTensorGenerator_product_replacement]
  rfl

end MatrixBMDrift
