module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic

/-!
# The equal-width full-size extended-kernel determinant

The finite algebraic bridge for Appendix B of arXiv:2107.05028v2.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Flatten a row of block matrices. -/
def blockRow {k n : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin k × Fin n) ℝ := fun i x => A x.1 i x.2

/-- Flatten a column of block matrices. -/
def blockColumn {k n : ℕ} (B : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × Fin n) (Fin n) ℝ := fun x j => B x.1 x.2 j

/-- Flatten a matrix of blocks. -/
def blockMatrix {k n : ℕ} (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := fun x y => T x.1 y.1 x.2 y.2

/-- The algebraic extended kernel on the labelled slots of all slices. -/
def fullSizeExtendedKernel {k n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  blockColumn B * G⁻¹ * blockRow A - blockMatrix T

@[simp] theorem fullSizeExtendedKernel_apply {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin k) (i j : Fin n) :
    fullSizeExtendedKernel G A B T (a,i) (b,j) =
      (B a * G⁻¹ * A b) i j - T a b i j := rfl

private def blockFiberEquiv {k n : ℕ} (a : Fin k) :
    Fin n ≃ {x : Fin k × Fin n // x.1 = a} where
  toFun i := ⟨(a,i), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨⟨b,i⟩,h⟩; dsimp at h; subst b; rfl

private theorem det_block_upper {k n : ℕ}
    (M : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ)
    (h : ∀ a b, b < a → ∀ i j, M (a,i) (b,j) = 0) :
    M.det = ∏ a : Fin k, Matrix.det (fun i j : Fin n => M (a,i) (a,j)) := by
  have ht : M.BlockTriangular Prod.fst := by
    intro x y hxy
    exact h x.1 y.1 hxy x.2 y.2
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro a _
  rw [← Matrix.det_submatrix_equiv_self (blockFiberEquiv a)]
  rfl

private def auxEquiv (k n : ℕ) :
    (Fin (k+1) × Fin n) ≃ (Fin n ⊕ (Fin k × Fin n)) where
  toFun x := Fin.cases (Sum.inl x.2) (fun a => Sum.inr (a,x.2)) x.1
  invFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
  left_inv := by
    rintro ⟨a,i⟩
    induction a using Fin.cases <;> simp
  right_inv := by
    intro x
    cases x <;> simp

private def augmented {k n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (k+1) × Fin n) (Fin (k+1) × Fin n) ℝ :=
  (Matrix.fromBlocks G (blockRow A) (-blockColumn B) (-blockMatrix T)).submatrix
    (auxEquiv k n) (auxEquiv k n)

@[simp] private theorem augmented_zero_zero {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    augmented G A B T (0,i) (0,j) = G i j := rfl
@[simp] private theorem augmented_zero_succ {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin k) (i j : Fin n) :
    augmented G A B T (0,i) (b.succ,j) = A b i j := rfl
@[simp] private theorem augmented_succ_zero {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) (a : Fin k) (i j : Fin n) :
    augmented G A B T (a.succ,i) (0,j) = -B a i j := rfl
@[simp] private theorem augmented_succ_succ {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) (a b : Fin k) (i j : Fin n) :
    augmented G A B T (a.succ,i) (b.succ,j) = -T a b i j := rfl

private theorem det_augmented {k n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (augmented G A B T).det = G.det * (fullSizeExtendedKernel G A B T).det := by
  let := Matrix.invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hG)
  rw [augmented, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
  congr 2
  exact add_comm _ _

private theorem rotate_castSucc {k : ℕ} (a : Fin k) :
    finRotate (k+1) a.castSucc = a.succ := by
  exact finRotate_of_lt a.isLt

private def rotateBlocks (k n : ℕ) : Equiv.Perm (Fin (k+1) × Fin n) :=
  Equiv.prodCongrLeft (fun _ : Fin n => finRotate (k+1))

private theorem rotateBlocks_apply (k n : ℕ) (a : Fin (k+1)) (i : Fin n) :
    rotateBlocks k n (a,i) = (finRotate (k+1) a,i) := rfl

private def rotated {k n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :=
  (augmented G A B T).submatrix id (rotateBlocks k n)

private theorem rotated_upper {k n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ a b, b ≤ a → T a b = 0) :
    ∀ a b : Fin (k+1), b < a → ∀ i j,
      rotated G A B T (a,i) (b,j) = 0 := by
  intro a b hab i j
  induction b using Fin.lastCases with
  | last => exact False.elim (not_lt_of_ge (Fin.le_last a) hab)
  | cast b =>
    induction a using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hab)
    | succ a =>
      have hba : b ≤ a := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hab
        exact Nat.lt_succ_iff.mp hab
      simp [rotated, Matrix.submatrix_apply, rotateBlocks_apply,
        hT a b hba]

private theorem det_rotated {m n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin (m+1) → Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ a b, b ≤ a → T a b = 0) :
    (rotated G A B T).det = (A 0).det *
      (∏ a : Fin m, (-T a.castSucc a.succ).det) * (-B (Fin.last m)).det := by
  rw [det_block_upper _ (rotated_upper G A B T hT),
    Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [rotated, Matrix.submatrix_apply, id_eq, rotateBlocks_apply,
    rotate_castSucc, Fin.castSucc_zero, finRotate_last]
  rfl

private theorem det_rotated_sign {k n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (rotated G A B T).det = (-1 : ℝ) ^ (k*n) * (augmented G A B T).det := by
  rw [rotated, Matrix.det_permute']
  congr 1
  simp [rotateBlocks, Equiv.Perm.sign_prodCongrLeft, sign_finRotate,
    ← pow_mul]

private theorem det_rotated_unsigned {m n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin (m+1) → Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ a b, b ≤ a → T a b = 0) :
    (rotated G A B T).det = (-1 : ℝ) ^ ((m+1)*n) *
      ((A 0).det * (∏ a : Fin m, (T a.castSucc a.succ).det) *
        (B (Fin.last m)).det) := by
  rw [det_rotated G A B T hT]
  simp only [Matrix.det_neg, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.add_mul, one_mul, pow_add, pow_mul]
  ring

/-- Full-size determinant bridge for a positive number of equal-width time slices.
Only transitions between adjacent slices contribute. The strictly upper blocks
away from the adjacent diagonal are unrestricted and disappear from the result. -/
theorem fullSizeExtendedKernel_det {m n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0)
    (A B : Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (T : Fin (m+1) → Fin (m+1) → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ a b, b ≤ a → T a b = 0) :
    (fullSizeExtendedKernel G A B T).det =
      (A 0).det * (∏ a : Fin m, (T a.castSucc a.succ).det) *
        (B (Fin.last m)).det / G.det := by
  have h := (det_rotated_sign G A B T).symm.trans (det_rotated_unsigned G A B T hT)
  have hs : (-1 : ℝ) ^ ((m+1)*n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha := mul_left_cancel₀ hs h
  rw [det_augmented G hG A B T] at ha
  exact (eq_div_iff hG).mpr (by simpa only [mul_comm] using ha)

end MatrixBMDrift.AppendixB
