module

public import MatrixBMDrift.AppendixAGlobalConditionedBayesExtension
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Finite real-tensor expansions of complex scalar products -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology

namespace MatrixBMDrift

/-- False selects the real part and true selects the imaginary part. -/
def appendixComplexPartCLM (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.imCLM else Complex.reCLM

def appendixComplexPartCoefficient (b : Bool) : ℂ := if b then Complex.I else 1

/-- The constant complex coefficient of one real/imaginary choice vector. -/
def appendixComplexTensorCoefficient {n : ℕ} (σ : Fin n → Bool) : ℂ :=
  ∏ i, appendixComplexPartCoefficient (σ i)

/-- A genuine real scalar test for each complex scalar factor. -/
def appendixComplexTensorRealTest {n : ℕ} (f : Fin n → ℝ → ℂ)
    (σ : Fin n → Bool) (i : Fin n) : ℝ → ℝ :=
  appendixComplexPartCLM (σ i) ∘ f i

theorem appendixComplexPart_sum (z : ℂ) :
    z = ∑ b : Bool, appendixComplexPartCoefficient b * (appendixComplexPartCLM b z : ℂ) := by
  apply Complex.ext <;> simp [appendixComplexPartCoefficient, appendixComplexPartCLM]

/-- A product of arbitrary complex numbers is a finite complex-linear
combination of real products, indexed by all real/imaginary choices. -/
theorem appendixComplexProduct_expansion {n : ℕ} (z : Fin n → ℂ) :
    (∏ i, z i) = ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
      ((∏ i, appendixComplexPartCLM (σ i) (z i) : ℝ) : ℂ) := by
  classical
  calc
    (∏ i, z i) = ∏ i, ∑ b : Bool,
        appendixComplexPartCoefficient b * (appendixComplexPartCLM b (z i) : ℂ) :=
      Finset.prod_congr rfl fun i _ => appendixComplexPart_sum (z i)
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [appendixComplexTensorCoefficient, Finset.prod_mul_distrib,
        Complex.ofReal_prod]

/-- Literal position-test expansion into the real scalar tensor API. -/
theorem appendixComplexTensorTest_expansion {n : ℕ} (f : Fin n → ℝ → ℂ) (y : Row n) :
    (∏ i, f i (y i)) = ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
      (appendixTensorTest (appendixComplexTensorRealTest f σ) y : ℂ) :=
  appendixComplexProduct_expansion (fun i => f i (y i))

/-- Smoothness is real smoothness of the complex-valued scalar test; no
holomorphic extension or complex differentiability is needed. -/
theorem appendixComplexTensorRealTest_smooth {n : ℕ} (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (σ : Fin n → Bool) (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (appendixComplexTensorRealTest f σ i) :=
  (appendixComplexPartCLM (σ i)).contDiff.comp (hf i)

theorem appendixComplexTensorRealTest_compact {n : ℕ} (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, HasCompactSupport (f i)) (σ : Fin n → Bool) (i : Fin n) :
    HasCompactSupport (appendixComplexTensorRealTest f σ i) :=
  (hf i).comp_left (map_zero (appendixComplexPartCLM (σ i)))

theorem appendixComplexTensorRealTest_tsupport {n : ℕ} (f : Fin n → ℝ → ℂ)
    (σ : Fin n → Bool) (i : Fin n) :
    tsupport (appendixComplexTensorRealTest f σ i) ⊆ tsupport (f i) := by
  apply closure_mono
  intro x hx
  by_contra hx'
  have hf : f i x = 0 := not_not.mp hx'
  exact hx (by simp [appendixComplexTensorRealTest, hf])

/-- Every ordinary real derivative commutes with the real/imaginary projection. -/
theorem appendixComplexPart_iteratedDeriv {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (b : Bool) (k : ℕ) :
    iteratedDeriv k (appendixComplexPartCLM b ∘ f) =
      appendixComplexPartCLM b ∘ iteratedDeriv k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((appendixComplexPartCLM b).hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)) x).hasDerivAt).deriv

theorem appendixComplexPart_deriv {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (b : Bool) :
    deriv (appendixComplexPartCLM b ∘ f) = appendixComplexPartCLM b ∘ deriv f := by
  simpa only [iteratedDeriv_one] using appendixComplexPart_iteratedDeriv hf b 1

private theorem appendix_prod_update {R : Type*} [CommMonoid R] {n : ℕ}
    (z : Fin n → R) (i : Fin n) (v : R) :
    (∏ j, Function.update z i v j) = (∏ j ∈ Finset.univ.erase i, z j) * v := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

/-- The same finite expansion applies to a product with one marked factor. -/
theorem appendixComplexMarkedProduct_expansion {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) (v : ℂ) :
    (∏ j ∈ Finset.univ.erase i, z j) * v =
      ∑ σ : Fin n → Bool, appendixComplexTensorCoefficient σ *
        (((∏ j ∈ Finset.univ.erase i, appendixComplexPartCLM (σ j) (z j)) *
          appendixComplexPartCLM (σ i) v : ℝ) : ℂ) := by
  classical
  have he (σ : Fin n → Bool) :
      (fun j => appendixComplexPartCLM (σ j) (Function.update z i v j)) =
        Function.update (fun j => appendixComplexPartCLM (σ j) (z j)) i
          (appendixComplexPartCLM (σ i) v) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  have h := appendixComplexProduct_expansion (Function.update z i v)
  rw [appendix_prod_update] at h
  simp_rw [he, appendix_prod_update] at h
  exact h

end MatrixBMDrift
