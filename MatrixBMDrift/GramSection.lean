module

public import MatrixBMDrift.MatrixStatements
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# A continuous section of the rectangular Gram map

The positive-semidefinite square root is padded with zero rows. This gives an
actual section on the entire positive-semidefinite state space, including
singular matrices and repeated spectra.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix

namespace MatrixBMDrift
noncomputable section

/-- The standard isometric inclusion of `ℂⁿ` into `ℂᵏ`. -/
def rowInclusion {k n : ℕ} (hkn : n ≤ k) : CMatrix k n :=
  (1 : CMatrix k k).submatrix id (Fin.castLE hkn)

theorem rowInclusion_conjTranspose_mul {k n : ℕ} (hkn : n ≤ k) :
    (rowInclusion hkn)ᴴ * rowInclusion hkn = 1 := by
  ext i j
  simp [rowInclusion, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.one_apply]

/-- The canonical rectangular square root, padded with zero rows. -/
def gramSection {k n : ℕ} (hkn : n ≤ k) (X : PSDMatrix n) : CMatrix k n :=
  rowInclusion hkn * CFC.sqrt X.val

theorem gram_gramSection {k n : ℕ} (hkn : n ≤ k) (X : PSDMatrix n) :
    gram (gramSection hkn X) = X := by
  apply Subtype.ext
  change (rowInclusion hkn * CFC.sqrt X.val)ᴴ *
    (rowInclusion hkn * CFC.sqrt X.val) = X.val
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rowInclusion hkn)ᴴ (rowInclusion hkn),
    rowInclusion_conjTranspose_mul, Matrix.one_mul]
  have hs : (CFC.sqrt X.val)ᴴ = CFC.sqrt X.val :=
    (CFC.sqrt_nonneg X.val).posSemidef.isHermitian
  rw [hs, CFC.sqrt_mul_sqrt_self X.val X.property.nonneg]

open scoped Matrix.Norms.L2Operator in
/-- Continuity uses the operator norm whose topology is Mathlib's existing
entrywise matrix topology. No measurable structure is replaced. -/
theorem continuous_gramSection {k n : ℕ} (hkn : n ≤ k) :
    Continuous (gramSection hkn) := by
  have hs : Continuous (fun X : PSDMatrix n => CFC.sqrt X.val) := by
    apply CFC.continuousOn_sqrt.comp_continuous continuous_subtype_val
    intro X
    exact X.property.nonneg
  unfold gramSection
  exact continuous_const.matrix_mul hs

@[fun_prop]
theorem measurable_gramSection {k n : ℕ} (hkn : n ≤ k) :
    Measurable (gramSection hkn) :=
  (continuous_gramSection hkn).measurable

end
end MatrixBMDrift
