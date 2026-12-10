module

public import MatrixBMDrift.GibbsFactorization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFirstLowerFibre
public import DetStructures.Harmonic
public import Mathlib.GroupTheory.Perm.Fin

/-! Continuous adjacent-row determinant factors for Appendix B (v2, p.38).
The unequal factor has one literal virtual last row. Cross-coordinate ties
are excluded in the pointwise weak-fibre identities; they are Lebesgue null.
The row-difference algebra reuses the pinned DetStructures.Harmonic theorem,
not the discrete model's interlacing predicate. -/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Equal-width cumulative transition kernel. -/
def arrayEqualMatrix {n : ℕ} (x y : Row n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if x i ≤ y j then 1 else 0

/-- Unequal-width kernel, with all real particles followed by the virtual
particle in the last row. Its real entries have the required minus sign. -/
def arrayUnequalMatrix {n : ℕ} (y : Row n) (z : Row (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => Fin.lastCases 1 (fun k => if y k < z j then -1 else 0) i

/-- Exact equal-width fibre indicator, away from cross-coordinate ties. -/
theorem det_arrayEqualMatrix {n : ℕ} (x y : Row n)
    (hx : StrictMono x) (hy : Monotone y) (hne : ∀ i j, x i ≠ y j) :
    (arrayEqualMatrix x y).det = if equalInterlaces x y then 1 else 0 := by
  classical
  cases n with
  | zero => simp [equalInterlaces]
  | succ n =>
    have he : InterlacingDiffusions.equalInterlaces y x ↔ equalInterlaces x y := by
      constructor
      · intro h
        exact ⟨h.1, fun i j hij => h.2 i j hij.symm⟩
      · intro h
        exact ⟨h.1, fun i j hij => h.2 i j hij.symm⟩
    exact (InterlacingDiffusions.det_cumulativeThresholdMatrix_of_ne hy hx hne).trans
      (congrArg (fun p => if p then (1 : ℝ) else 0) (propext he))

private theorem array_gap_det {n : ℕ} (z : Row (n+1)) (hz : StrictMono z)
    (y : Row n) (hy : StrictMono y) :
    (Matrix.of fun i j : Fin n => if z i.castSucc ≤ y j ∧ y j < z i.succ then (1 : ℝ) else 0).det =
      if ∀ i : Fin n, z i.castSucc ≤ y i ∧ y i < z i.succ then 1 else 0 := by
  let J : Fin n → Set ℝ := fun i => Set.Ico (z i.castSucc) (z i.succ)
  have hJ : ∀ ⦃i j : Fin n⦄, i < j → ∀ s ∈ J i, ∀ t ∈ J j, s < t := by
    intro i j hij s hs t ht
    have hfin : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    exact hs.2.trans_le ((hz.monotone hfin).trans ht.1)
  have h := InterlacingDiffusions.det_indicator_of_ordered_sets hy J hJ
  rw [← Matrix.det_transpose] at h
  convert h using 1
  · apply congrArg Matrix.det
    ext i j
    simp [J]
  · simp [J]

private def arrayVirtualFirst {n : ℕ} (y : Row n) (z : Row (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => Fin.cases 1 (fun k => if y k < z i then -1 else 0) j

private theorem det_arrayVirtualFirst {n : ℕ} (y : Row n) (z : Row (n+1))
    (hy : StrictMono y) (hz : StrictMono z) :
    (arrayVirtualFirst y z).det = (-1 : ℝ)^n *
      (if ∀ i : Fin n, z i.castSucc ≤ y i ∧ y i < z i.succ then 1 else 0) := by
  classical
  rw [DetStructures.determinant_row_differences _ (fun _ => rfl)]
  have hdiff : (fun i j : Fin n => arrayVirtualFirst y z i.succ j.succ -
      arrayVirtualFirst y z i.castSucc j.succ) =
      Matrix.of (fun i j : Fin n => -(if z i.castSucc ≤ y j ∧ y j < z i.succ then (1 : ℝ) else 0)) := by
    ext i j
    simp only [arrayVirtualFirst, Fin.cases_succ, Matrix.of_apply]
    have hzz := hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    by_cases ha : y j < z i.castSucc
    · have hb : y j < z i.succ := ha.trans hzz
      simp [ha,hb,not_le.mpr ha]
    · have hza : z i.castSucc ≤ y j := le_of_not_gt ha
      by_cases hb : y j < z i.succ <;> simp [ha,hb,hza]
  rw [hdiff]
  change (-(Matrix.of (fun i j : Fin n => if z i.castSucc ≤ y j ∧ y j < z i.succ then (1 : ℝ) else 0))).det = _
  rw [Matrix.det_neg, array_gap_det z hz y hy]
  simp

/-- The virtual-row determinant is exactly the weak unequal fibre indicator
away from the adjacent ties. No factorial or residual sign is present. -/
theorem det_arrayUnequalMatrix {n : ℕ} (y : Row n) (z : Row (n+1))
    (hy : StrictMono y) (hz : StrictMono z) (hne : ∀ i j, y i ≠ z j) :
    (arrayUnequalMatrix y z).det = if unequalInterlaces y z then 1 else 0 := by
  classical
  have hrotate : arrayUnequalMatrix y z =
      (arrayVirtualFirst y z).transpose.submatrix (finRotate (n+1)) id := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [arrayUnequalMatrix, arrayVirtualFirst, Matrix.submatrix, Matrix.transpose_apply]
    · simp [arrayUnequalMatrix, arrayVirtualFirst, Matrix.submatrix, Matrix.transpose_apply]
  have he : (∀ i : Fin n, z i.castSucc ≤ y i ∧ y i < z i.succ) ↔ unequalInterlaces y z := by
    constructor
    · intro h i
      exact ⟨(h i).1, (h i).2.le⟩
    · intro h i
      exact ⟨(h i).1, lt_of_le_of_ne (h i).2 (hne i i.succ)⟩
  rw [hrotate, Matrix.det_permute, Matrix.det_transpose, det_arrayVirtualFirst y z hy hz]
  have hs : ((Equiv.Perm.sign (finRotate (n+1)) : ℤˣ) : ℝ) = (-1 : ℝ)^n := by
    simp [sign_finRotate]
  rw [hs, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  simp only [he]


/-- Equal transition with its scalar weight on each real lower particle. -/
def arrayWeightedEqualMatrix {n : ℕ} (w : ℝ → ℝ) (x y : Row n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => w (x i) * arrayEqualMatrix x y i j

/-- Weighted unequal transition. The extra last row remains the literal
virtual function one, independent of the real-particle speed weight. -/
def arrayWeightedUnequalMatrix {n : ℕ} (w : ℝ → ℝ) (y : Row n) (z : Row (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases 1 (fun k => w (y k)) i * arrayUnequalMatrix y z i j

@[simp] theorem arrayWeightedUnequalMatrix_virtual {n : ℕ}
    (w : ℝ → ℝ) (y : Row n) (z : Row (n+1)) (j : Fin (n+1)) :
    arrayWeightedUnequalMatrix w y z (Fin.last n) j = 1 := by
  simp [arrayWeightedUnequalMatrix, arrayUnequalMatrix]

theorem det_arrayWeightedEqualMatrix {n : ℕ} (w : ℝ → ℝ) (x y : Row n)
    (hx : StrictMono x) (hy : Monotone y) (hne : ∀ i j, x i ≠ y j) :
    (arrayWeightedEqualMatrix w x y).det =
      (∏ i, w (x i)) * (if equalInterlaces x y then 1 else 0) := by
  rw [arrayWeightedEqualMatrix, Matrix.det_mul_column, det_arrayEqualMatrix x y hx hy hne]

theorem det_arrayWeightedUnequalMatrix {n : ℕ} (w : ℝ → ℝ)
    (y : Row n) (z : Row (n+1)) (hy : StrictMono y) (hz : StrictMono z)
    (hne : ∀ i j, y i ≠ z j) :
    (arrayWeightedUnequalMatrix w y z).det =
      (∏ i, w (y i)) * (if unequalInterlaces y z then 1 else 0) := by
  rw [arrayWeightedUnequalMatrix, Matrix.det_mul_column,
    det_arrayUnequalMatrix y z hy hz hne, Fin.prod_univ_castSucc]
  simp

end MatrixBMDrift.AppendixB
