module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBMDrift







noncomputable def withLastRowOnes {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases 1 (fun k => f k j) i

@[simp] theorem withLastRowOnes_last {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : withLastRowOnes f (Fin.last n) j = 1 := by
  simp [withLastRowOnes]

@[simp] theorem withLastRowOnes_castSucc {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ)
    (i : Fin n) (j : Fin (n + 1)) :
    withLastRowOnes f i.castSucc j = f i j := by
  simp [withLastRowOnes]

private noncomputable def columnDifferenceOperation (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.of (Fin.lastCases (Pi.single (Fin.last n) 1)
    (fun i => Pi.single i.castSucc 1 - Pi.single i.succ 1))).transpose

private theorem det_columnDifferenceOperation (n : ℕ) :
    (columnDifferenceOperation n).det = 1 := by
  rw [columnDifferenceOperation, Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp [Pi.single_eq_of_ne hne]
  · intro i j hji
    change j < i at hji
    cases i using Fin.lastCases with
    | last => simp [Pi.single_eq_of_ne (ne_of_lt hji)]
    | cast i =>
      have h1 : j ≠ i.castSucc := ne_of_lt hji
      have h2 : j ≠ i.succ := by
        intro h
        subst j
        simp [Fin.lt_def] at hji
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

private theorem mul_columnDifferenceOperation_castSucc {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) (j : Fin n) :
    (A * columnDifferenceOperation n) i j.castSucc = A i j.castSucc - A i j.succ := by
  rw [Matrix.mul_apply]
  simp [columnDifferenceOperation, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

private theorem mul_columnDifferenceOperation_last {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    (A * columnDifferenceOperation n) i (Fin.last n) = A i (Fin.last n) := by
  rw [Matrix.mul_apply]
  simp [columnDifferenceOperation, Pi.single_apply]

/-- Subtract the next column from each column before the last. The last row
becomes a unit vector, and Laplace expansion removes it. -/
theorem det_adjacent_column_sub {n : ℕ} (f : Fin n → Fin (n + 1) → ℝ) :
    (Matrix.of fun i (j : Fin n) => f i j.castSucc - f i j.succ).det =
      (withLastRowOnes f).det := by
  let B := withLastRowOnes f * columnDifferenceOperation n
  have hB : B.det = (withLastRowOnes f).det := by
    rw [Matrix.det_mul, det_columnDifferenceOperation, mul_one]
  have hlast : B (Fin.last n) (Fin.last n) = 1 := by
    simp [B, mul_columnDifferenceOperation_last]
  have hzero (j : Fin n) : B (Fin.last n) j.castSucc = 0 := by
    simp [B, mul_columnDifferenceOperation_castSucc]
  have hminor : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.of (fun i (j : Fin n) => f i j.castSucc - f i j.succ) := by
    ext i j
    simp [B, mul_columnDifferenceOperation_castSucc]
  have h := Matrix.det_succ_row B (Fin.last n)
  rw [Fin.sum_univ_castSucc] at h
  have hsum : (∑ j : Fin n, (-1 : ℝ) ^ ((Fin.last n).val + j.castSucc.val) *
      B (Fin.last n) j.castSucc *
      (B.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det) = 0 := by
    simp [hzero]
  rw [hsum, zero_add, hlast, hminor] at h
  rw [Fin.val_last, ← two_mul n, pow_mul] at h
  norm_num at h
  exact h.symm.trans hB

/-- Replacing each column by its increment from the preceding column, with
the first increment measured from zero, preserves the determinant. -/
theorem det_adjacent_column_increment {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (Matrix.of fun i j => F i j - Fin.cons (α := fun _ => ℝ) 0 (F i) j.castSucc).det =
      (Matrix.of F).det := by
  let f (i : Fin n) : Fin (n + 1) → ℝ := Fin.cons 0 (F i)
  let A := withLastRowOnes f
  have hA : A.det = (-1 : ℝ) ^ n * (Matrix.of F).det := by
    have hlast : A (Fin.last n) 0 = 1 := withLastRowOnes_last f 0
    have hzero (i : Fin n) : A i.castSucc 0 = 0 := by simp [A, f]
    have hminor : A.submatrix (Fin.last n).succAbove Fin.succ = Matrix.of F := by
      ext i j
      simp [A, f]
    have h := Matrix.det_succ_column_zero A
    rw [Fin.sum_univ_castSucc] at h
    have hsum : (∑ i : Fin n, (-1 : ℝ) ^ i.castSucc.val * A i.castSucc 0 *
        (A.submatrix i.castSucc.succAbove Fin.succ).det) = 0 := by
      simp [hzero]
    rw [hsum, zero_add, hlast, hminor] at h
    simpa using h
  let R : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i (j : Fin n) => f i j.castSucc - f i j.succ
  have hR : R.det = A.det := det_adjacent_column_sub f
  have hm : (Matrix.of fun i j => F i j - Fin.cons (α := fun _ => ℝ) 0 (F i) j.castSucc) =
      (Matrix.of fun i j => (-1 : ℝ) * R i j) := by
    ext i j
    simp [R, f, sub_eq_add_neg, add_comm]
  rw [hm, Matrix.det_mul_row (fun _ => (-1 : ℝ)) R, hR, hA]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_add, ← two_mul n, pow_mul]
  norm_num

end MatrixBMDrift
