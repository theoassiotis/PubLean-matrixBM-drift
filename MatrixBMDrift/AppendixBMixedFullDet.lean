module

public import MatrixBMDrift.AppendixBBlockDet
public import MatrixBMDrift.AppendixBDeterminantalKernel

/-!
# Full-size determinant of the actual scheduled extended kernel

The pointwise equal-width Appendix-B determinant identity on the existing
recursive labelled time-slice carrier. No change of reference measure occurs.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

@[simp] private theorem rowAt_castSucc_fullDet {n m : ℕ}
    (z : SliceState n (m+1)) (a : Fin m) :
    rowAt (m+1) z a.castSucc = rowAt m z.1 a := by
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem rowAt_last_fullDet {n m : ℕ} (z : SliceState n (m+1)) :
    rowAt (m+1) z (Fin.last m) = z.2 := by
  exact Fin.snoc_last _ _

@[simp] private theorem rowAt_zero_succ_fullDet {n m : ℕ}
    (z : SliceState n (m+1+1)) :
    rowAt (m+1+1) z 0 = rowAt (m+1) z.1 0 := by
  exact rowAt_castSucc_fullDet z (0 : Fin (m+1))

private theorem scalarDeterminantProduct_first_adjacent {n m : ℕ}
    (p : Time → ℝ → ℝ → ℝ) (x : Row n) (dt : ℕ → Time)
    (z : SliceState n (m+1)) :
    scalarDeterminantProduct p x dt (m+1) z =
      (Matrix.of fun i j => p (dt 0) (x i) (rowAt (m+1) z 0 j)).det *
        ∏ a : Fin m, (Matrix.of fun i j => p (dt (a.val+1))
          (rowAt (m+1) z a.castSucc i) (rowAt (m+1) z a.succ j)).det := by
  induction m with
  | zero =>
    have hz : rowAt 1 z 0 = z.2 := rowAt_last_fullDet z
    simp only [scalarDeterminantProduct, lastRow, hz, Fin.prod_univ_zero, mul_one, one_mul]
  | succ m ih =>
    rw [scalarDeterminantProduct, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← Fin.castSucc_succ,
      rowAt_castSucc_fullDet, Fin.succ_last, rowAt_last_fullDet, lastRow,
      rowAt_zero_succ_fullDet]
    ring

private def scheduledForward {n m : ℕ} (D : DiffusionFamily) (x : Row n)
    (dt : ℕ → Time) (z : SliceState n m) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun a i j => forwardColumn D.p x (observationTime dt (a.val+1)) i (rowAt m z a j)

private def scheduledBackward {n m : ℕ} (D : DiffusionFamily) (rate : Row n)
    (dt : ℕ → Time) (z : SliceState n m) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun a i j => backwardColumn D.eigenfunction rate (observationTime dt (a.val+1)) j
    (rowAt m z a i)

private def scheduledPropagation {n m : ℕ} (D : DiffusionFamily)
    (dt : ℕ → Time) (z : SliceState n m) :
    Fin m → Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun a b i j => if observationTime dt (a.val+1) < observationTime dt (b.val+1)
    then D.p (observationTime dt (b.val+1) - observationTime dt (a.val+1))
      (rowAt m z a i) (rowAt m z b j)
    else 0

private theorem actualKernel_matrix_eq_blocks {n m : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (dt : ℕ → Time) (z : SliceState n m) :
    (Matrix.of fun a b : Fin m × Fin n =>
      conditionedExtendedKernel D rate x
        (observationTime dt (a.1.val+1)) (rowAt m z a.1 a.2)
        (observationTime dt (b.1.val+1)) (rowAt m z b.1 b.2)) =
      fullSizeExtendedKernel (initialPairingMatrix D.eigenfunction rate x)
        (scheduledForward D x dt z) (scheduledBackward D rate dt z)
        (scheduledPropagation D dt z) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.of_apply, fullSizeExtendedKernel_apply, conditionedExtendedKernel,
    Matrix.mul_apply, scheduledForward, scheduledBackward, scheduledPropagation]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

private theorem scheduledPropagation_lower {n m : ℕ}
    (D : DiffusionFamily) (dt : ℕ → Time) (z : SliceState n m)
    (a b : Fin m) (hab : b ≤ a) : scheduledPropagation D dt z a b = 0 := by
  have htime : observationTime dt (b.val+1) ≤ observationTime dt (a.val+1) :=
    observationTime_mono dt (Nat.add_le_add_right hab 1)
  ext i j
  simp [scheduledPropagation, not_lt.mpr htime]

private theorem scheduledPropagation_adjacent {n m : ℕ}
    (D : DiffusionFamily) (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (z : SliceState n (m+1)) (a : Fin m) :
    scheduledPropagation D dt z a.castSucc a.succ =
      Matrix.of (fun i j => D.p (dt (a.val+1))
        (rowAt (m+1) z a.castSucc i) (rowAt (m+1) z a.succ j)) := by
  have htime : observationTime dt (a.val+1) < observationTime dt (a.val+1+1) :=
    observationTime_strictMono dt hdt (Nat.lt_succ_self _)
  ext i j
  simp only [scheduledPropagation, Fin.val_castSucc, Fin.val_succ, htime, ite_true,
    observationTime_sub, Matrix.of_apply]

/-- The determinant of the actual extended kernel at every labelled slot of
every scheduled slice equals the literal finite-history determinant density.
The schedule has `m+1` strictly positive increments and the initial pairing
determinant is nonzero. This is a pointwise matrix identity on `SliceState`. -/
theorem det_conditionedExtendedKernel_timeSlices_fullSize {n m : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hH : determinantH D.eigenfunction rate x ≠ 0)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (z : SliceState n (m+1)) :
    (Matrix.of fun a b : Fin (m+1) × Fin n =>
      conditionedExtendedKernel D rate x
        (observationTime dt (a.1.val+1)) (rowAt (m+1) z a.1 a.2)
        (observationTime dt (b.1.val+1)) (rowAt (m+1) z b.1 b.2)).det =
      Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt (m+1) : ℝ)) *
        (determinantH D.eigenfunction rate (lastRow x (m+1) z) /
          determinantH D.eigenfunction rate x) *
        scalarDeterminantProduct D.p x dt (m+1) z := by
  rw [actualKernel_matrix_eq_blocks,
    fullSizeExtendedKernel_det _ (by simpa using hH) _ _ _
      (scheduledPropagation_lower D dt z)]
  have hB : (scheduledBackward D rate dt z (Fin.last m)).det =
      Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt (m+1) : ℝ)) *
        determinantH D.eigenfunction rate (lastRow x (m+1) z) := by
    have hm : scheduledBackward D rate dt z (Fin.last m) =
        Matrix.of (fun i j => Real.exp (rate j * (-(observationTime dt (m+1) : ℝ))) *
          D.eigenfunction (rate j) (z.2 i)) := by
      ext i j
      simp only [scheduledBackward, backwardColumn, Fin.val_last, rowAt_last_fullDet,
        Matrix.of_apply, mul_neg, neg_mul]
    rw [hm, determinantH_exp_rates]
    simp only [mul_neg, neg_mul, lastRow]
  rw [hB]
  simp_rw [scheduledPropagation_adjacent D dt hdt z]
  have hA : scheduledForward D x dt z 0 =
      Matrix.of (fun i j => D.p (dt 0) (x i) (rowAt (m+1) z 0 j)) := by
    ext i j
    simp [scheduledForward, forwardColumn, observationTime]
  rw [hA, det_initialPairingMatrix, scalarDeterminantProduct_first_adjacent]
  ring

end MatrixBMDrift.AppendixB
