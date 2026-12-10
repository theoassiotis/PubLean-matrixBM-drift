module

public import MatrixBMDrift.CentralSpectralTranslationGaussian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The Gram determinant in the origin Wishart column induction

The exact block-determinant theorem is reused from Mathlib. These consumers
specialize it to appending one complex Gaussian column and to the translated
Schur-coordinate chart used by the density induction.
-/

@[expose] public section

open Matrix

namespace MatrixBMDrift
noncomputable section

/-- The Gram matrix after adjoining a single column has the literal Schur
block form. -/
theorem gram_fromCols_block {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1) :
    (Matrix.fromCols A v)ᴴ * Matrix.fromCols A v =
      Matrix.fromBlocks (Aᴴ*A) (Aᴴ*v) (vᴴ*A) (vᴴ*v) := by
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols]

/-- The determinant of the new Gram matrix is the old determinant times the
squared residual Schur scalar. -/
theorem det_gram_fromCols_schur {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1)
    [Invertible (Aᴴ*A)] :
    ((Matrix.fromCols A v)ᴴ * Matrix.fromCols A v).det =
      (Aᴴ*A).det * ((vᴴ*v) - (vᴴ*A) * (Aᴴ*A)⁻¹ * (Aᴴ*v)) 0 0 := by
  rw [gram_fromCols_block, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_one]

/-- In the translated Schur-coordinate chart the Gram determinant factor is
exactly `det X * s`. This is the algebraic density-induction input. -/
theorem det_wishart_schur_coordinates {n : ℕ} (X : CMatrix n n) [Invertible X]
    (b : CMatrix n 1) (s : ℂ) :
    (Matrix.fromBlocks X b bᴴ
      (Matrix.of fun _ _ : Fin 1 => s + (bᴴ * X⁻¹ * b) 0 0)).det = X.det * s := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.of_apply, add_sub_cancel_right]

/-- The residual column after orthogonal least-squares projection onto the
previous columns. -/
def wishartColumnResidual {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1) : CMatrix k 1 :=
  v - A * ((Aᴴ*A)⁻¹ * (Aᴴ*v))

theorem wishartColumnResidual_orthogonal {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1)
    [Invertible (Aᴴ*A)] :
    Aᴴ * wishartColumnResidual A v = 0 := by
  simp only [wishartColumnResidual, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.mul_inv_of_invertible, Matrix.one_mul, sub_self]

/-- The Schur scalar is exactly the Gram matrix of the residual column. -/
theorem wishartColumnResidual_gram {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1)
    [Invertible (Aᴴ*A)] :
    (wishartColumnResidual A v)ᴴ * wishartColumnResidual A v =
      (vᴴ*v) - (vᴴ*A) * (Aᴴ*A)⁻¹ * (Aᴴ*v) := by
  let R := wishartColumnResidual A v
  have horth : Rᴴ*A = 0 := by
    have h := congrArg Matrix.conjTranspose (wishartColumnResidual_orthogonal A v)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using h
  have hinv : ((Aᴴ*A)⁻¹)ᴴ = (Aᴴ*A)⁻¹ :=
    (Matrix.isHermitian_conjTranspose_mul_self A).inv
  calc
    Rᴴ*R = Rᴴ * (v - A * ((Aᴴ*A)⁻¹ * (Aᴴ*v))) := rfl
    _ = Rᴴ*v := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, horth, Matrix.zero_mul, sub_zero]
    _ = _ := by
      simp only [R, wishartColumnResidual, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hinv, Matrix.sub_mul, Matrix.mul_assoc]

/-- Exact determinant factorization by the residual column's real squared
energy. This identifies the scalar in the Wishart induction with its radial
Gaussian variable, before the separate Gamma-law calculation. -/
theorem det_gram_fromCols_residual_energy {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1)
    [Invertible (Aᴴ*A)] :
    ((Matrix.fromCols A v)ᴴ * Matrix.fromCols A v).det =
      (Aᴴ*A).det * (driftEnergy (wishartColumnResidual A v) : ℂ) := by
  rw [det_gram_fromCols_schur, ← wishartColumnResidual_gram, ofReal_driftEnergy,
    Matrix.trace_fin_one]

end
end MatrixBMDrift
