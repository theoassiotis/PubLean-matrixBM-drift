module

public import MatrixBMDrift.AppendixBVirtualKernelProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Normalization of variable-birth scalar columns

The raw scalar pairings use one invertible matrix at every level. Multiplying
the raw backward columns by its inverse gives the exact analytic inputs for
the virtual kernel product theorem, including integrability of each product.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Backward columns normalized by the inverse of the common raw pairing matrix. -/
def virtualBiorthogonalColumn {τ X : Type*} {n : ℕ}
    (rawB : τ → Fin n → X → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (a : τ) (i : Fin n) (u : X) : ℝ :=
  ∑ j, rawB a j u * G⁻¹ j i

/-- Scalar raw input laws. The pairing matrix is independent of the level;
only the forward source's birth controls whether its row is present. -/
structure RawVirtualKernelProductLaws {τ X : Type*} [LinearOrder τ]
    [MeasurableSpace X] {n : ℕ} (μ : Measure X) (birth : Fin n → τ)
    (rawB F : τ → Fin n → X → ℝ) (P : τ → τ → X → X → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) : Prop where
  forward_zero : ∀ t i, ¬ birth i ≤ t → ∀ v, F t i v = 0
  causal : ∀ s t, ¬ s < t → ∀ u v, P s t u v = 0
  pair : ∀ a i j, Integrable (fun z => F a i z * rawB a j z) μ ∧
    (∫ z, F a i z * rawB a j z ∂μ) = if birth i ≤ a then G i j else 0
  backward : ∀ s a, s < a → ∀ i u,
    Integrable (fun z => P s a u z * rawB a i z) μ ∧
      (∫ z, P s a u z * rawB a i z ∂μ) = rawB s i u
  forward : ∀ a t, a < t → ∀ i v,
    Integrable (fun z => F a i z * P a t z v) μ ∧
      (∫ z, F a i z * P a t z v ∂μ) = if birth i ≤ a then F t i v else 0
  chapman : ∀ s a t, s < a → a < t → ∀ u v,
    Integrable (fun z => P s a u z * P a t z v) μ ∧
      (∫ z, P s a u z * P a t z v ∂μ) = P s t u v

namespace RawVirtualKernelProductLaws

variable {τ X : Type*} [LinearOrder τ] [MeasurableSpace X] {n : ℕ}
    {μ : Measure X} {birth : Fin n → τ} {rawB F : τ → Fin n → X → ℝ}
    {P : τ → τ → X → X → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (H : RawVirtualKernelProductLaws μ birth rawB F P G)
include H

/-- Finite inverse-matrix normalization gives genuine integrable active-source
Kronecker pairings, rather than merely a formal matrix identity. -/
theorem normalized_pair (hG : IsUnit G.det) (a : τ) (i l : Fin n) :
    Integrable (fun z => F a i z * virtualBiorthogonalColumn rawB G a l z) μ ∧
    (∫ z, F a i z * virtualBiorthogonalColumn rawB G a l z ∂μ) =
      if i = l then (if birth i ≤ a then 1 else 0) else 0 := by
  classical
  have he (z : X) : F a i z * virtualBiorthogonalColumn rawB G a l z =
      ∑ j, (F a i z * rawB a j z) * G⁻¹ j l := by
    simp [virtualBiorthogonalColumn, Finset.mul_sum, mul_assoc]
  have hint (j : Fin n) := (H.pair a i j).1.mul_const (G⁻¹ j l)
  refine ⟨?_, ?_⟩
  · simpa only [he] using integrable_finsetSum Finset.univ (fun j _ => hint j)
  · simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => hint j)]
    simp_rw [integral_mul_const, (H.pair a i _).2]
    by_cases hi : birth i ≤ a
    · simp only [hi, ite_true]
      change (G * G⁻¹) i l = _
      rw [Matrix.mul_nonsing_inv _ hG]
      exact Matrix.one_apply
    · simp [hi]

/-- The naive backward scalar propagation passes through the finite
normalization, with its product integrability retained. -/
theorem normalized_backward (s a : τ) (hsa : s < a) (i : Fin n) (u : X) :
    Integrable (fun z => P s a u z * virtualBiorthogonalColumn rawB G a i z) μ ∧
    (∫ z, P s a u z * virtualBiorthogonalColumn rawB G a i z ∂μ) =
      virtualBiorthogonalColumn rawB G s i u := by
  have he (z : X) : P s a u z * virtualBiorthogonalColumn rawB G a i z =
      ∑ j, (P s a u z * rawB a j z) * G⁻¹ j i := by
    simp [virtualBiorthogonalColumn, Finset.mul_sum, mul_assoc]
  have hint (j : Fin n) := (H.backward s a hsa j u).1.mul_const (G⁻¹ j i)
  refine ⟨?_, ?_⟩
  · simpa only [he] using integrable_finsetSum Finset.univ (fun j _ => hint j)
  · simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => hint j)]
    simp_rw [integral_mul_const, (H.backward s a hsa _ u).2]
    rfl

/-- Raw scalar laws with one invertible pairing matrix imply the complete
virtual kernel product contract for the normalized backward columns. -/
theorem normalize (hG : IsUnit G.det) :
    VirtualKernelProductLaws μ birth (virtualBiorthogonalColumn rawB G) F P where
  forward_zero := H.forward_zero
  causal := H.causal
  pair := H.normalized_pair hG
  backward := H.normalized_backward
  forward := H.forward
  chapman := H.chapman

end RawVirtualKernelProductLaws

/-- The normalized correction is precisely the raw inverse-pairing formula. -/
theorem virtualKernelCorrection_biorthogonal_eq_sum {τ X : Type*} {n : ℕ}
    (rawB F : τ → Fin n → X → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (s t : τ) (u v : X) :
    virtualKernelCorrection (virtualBiorthogonalColumn rawB G) F s t u v =
      ∑ j, ∑ i, rawB s j u * G⁻¹ j i * F t i v := by
  simp only [virtualKernelCorrection, virtualBiorthogonalColumn]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- On arbitrary finite labelled samples the correction is literally the
three-matrix product `Braw * G⁻¹ * A`, at any two levels. -/
theorem virtualKernelCorrection_biorthogonal_matrix {τ X : Type*} {n p q : ℕ}
    (rawB F : τ → Fin n → X → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (s t : τ) (u : Fin p → X) (v : Fin q → X) :
    (Matrix.of fun a b =>
      virtualKernelCorrection (virtualBiorthogonalColumn rawB G) F s t (u a) (v b)) =
      (Matrix.of fun a j => rawB s j (u a)) * G⁻¹ *
        (Matrix.of fun i b => F t i (v b)) := by
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply,
    virtualKernelCorrection_biorthogonal_eq_sum]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- The same scalar identity exposes the causal subtraction in the extended
kernel without changing the raw inverse-pairing correction. -/
theorem virtualExtendedKernel_biorthogonal_eq_sum {τ X : Type*} {n : ℕ}
    (rawB F : τ → Fin n → X → ℝ) (P : τ → τ → X → X → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (s t : τ) (u v : X) :
    virtualExtendedKernel (virtualBiorthogonalColumn rawB G) F P s t u v =
      (∑ j, ∑ i, rawB s j u * G⁻¹ j i * F t i v) - P s t u v := by
  rw [virtualExtendedKernel, virtualKernelCorrection_biorthogonal_eq_sum]

end MatrixBMDrift.AppendixB
