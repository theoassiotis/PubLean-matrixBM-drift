module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Deterministic spectral-probe bridge for Aizenman–Peled–Schenker–
Shamis–Sodin, arXiv:1509.01799v4, §§3–4, especially (4.3).
No random matrix law or Dyson eigenvalue law is identified here. -/

@[expose] public section
noncomputable section
open Set
open scoped ComplexConjugate Matrix
namespace InfiniteDyson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A projection onto a unit eigenvector controls the inverse applied
to an arbitrary probe. No measurable eigenvector selection is needed. -/
theorem eigenvector_projection_le_inverse_norm
    (T U : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hRight : ∀ g : E, T (U g) = g) {e : E} (he : ‖e‖ = 1)
    {ell : ℝ} (hEigen : T e = (ell : ℂ) • e) (g : E) :
    ‖inner ℂ e g‖ ≤ |ell| * ‖U g‖ := by
  have hInner : inner ℂ e g = (ell : ℂ) * inner ℂ e (U g) := by
    calc
      _ = inner ℂ e (T (U g)) := congrArg (fun z => inner ℂ e z) (hRight g).symm
      _ = inner ℂ (T e) (U g) := (hT e (U g)).symm
      _ = _ := by rw [hEigen, inner_smul_left]; simp
  rw [hInner, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc := norm_inner_le_norm (𝕜 := ℂ) e (U g)
  rw [he, one_mul] at hc
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg ell)

/-- Spectral hit in a closed radius-`δ` interval forces inverse-probe
size at least `δ⁻¹` whenever its eigenvector projection has size one. -/
theorem inverse_probe_large_of_near_eigenvalue
    (T U : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hRight : ∀ g : E, T (U g) = g) {e : E} (he : ‖e‖ = 1)
    {ell δ : ℝ} (hEigen : T e = (ell : ℂ) • e) (hδ : 0 < δ) (hell : |ell| ≤ δ)
    {g : E} (hProjection : 1 ≤ ‖inner ℂ e g‖) : δ⁻¹ ≤ ‖U g‖ := by
  have hh := hProjection.trans (eigenvector_projection_le_inverse_norm T U hT hRight he hEigen g)
  have hmul := mul_le_mul_of_nonneg_right hell (norm_nonneg (U g))
  rw [← one_div]
  exact (div_le_iff₀ hδ).mpr (by nlinarith)

/-- The preceding deterministic implication for the actual finite
Hermitian matrix inverse and the checked spectral eigenvector basis. -/
theorem hermitian_eigenvalue_inverse_probe
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hDet : IsUnit A.det) (j : n) {δ : ℝ} (hδ : 0 < δ)
    (hell : |hA.eigenvalues j| ≤ δ) {g : EuclideanSpace ℂ n}
    (hProjection : 1 ≤ ‖inner ℂ (hA.eigenvectorBasis j) g‖) :
    δ⁻¹ ≤ ‖(A⁻¹).toEuclideanLin g‖ := by
  have hRight : ∀ g : EuclideanSpace ℂ n, A.toEuclideanLin ((A⁻¹).toEuclideanLin g) = g := by
    intro g
    apply PiLp.ext
    intro k
    have hh := congrArg (fun M : Matrix n n ℂ => (M *ᵥ (WithLp.ofLp g)) k) (A.mul_nonsing_inv hDet)
    simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.one_mulVec] using hh
  have hEigen : A.toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    apply PiLp.ext
    intro k
    have hh := congrFun (hA.mulVec_eigenvectorBasis j) k
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hh
  exact inverse_probe_large_of_near_eigenvalue A.toEuclideanLin (A⁻¹).toEuclideanLin
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hRight
    ((hA.eigenvectorBasis.orthonormal).1 j) hEigen hδ hell hProjection

end InfiniteDyson
