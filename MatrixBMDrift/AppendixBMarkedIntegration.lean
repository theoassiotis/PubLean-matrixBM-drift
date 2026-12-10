module

public import MatrixBMDrift.AppendixBDeterminantalIntegration
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-! Scalar one-point integration for determinants with arbitrary retained time marks. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Summing one-row column weights gives their trace times the determinant. -/
theorem sum_det_updateRow_columnWeight {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (w : Fin (k+1) → ℝ) :
    (∑ i, (A.updateRow i (fun j => w j * A i j)).det) = (∑ j, w j) * A.det := by
  classical
  have hexp (i : Fin (k+1)) :
      (A.updateRow i (fun j => w j * A i j)).det =
      ∑ j, w j * ((-1 : ℝ) ^ (i+j : ℕ) * A i j *
        (A.submatrix i.succAbove j.succAbove).det) := by
    rw [Matrix.det_succ_row _ i]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.updateRow_apply, ite_true, Matrix.submatrix_updateRow_succAbove]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.det_succ_column]
  exact (Finset.sum_mul _ _ _).symm

/-- A moved pivot border with an arbitrary replacement row is a simultaneous permutation. -/
theorem det_cons_removeNth_row {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (i : Fin (k+1)) (v : Fin (k+1) → ℝ) :
    (consMatrixRow (fun j => v (i.cycleRange.symm j))
      (fun r j => A (i.succAbove r) (i.cycleRange.symm j))).det =
      (A.updateRow i v).det := by
  have hm : consMatrixRow (fun j => v (i.cycleRange.symm j))
      (fun r j => A (i.succAbove r) (i.cycleRange.symm j)) =
      (A.updateRow i v).submatrix i.cycleRange.symm i.cycleRange.symm := by
    ext r j
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [consMatrixRow]
    · simp [consMatrixRow, Matrix.updateRow_apply, Fin.succAbove_ne]
  rw [hm]
  exact Matrix.det_submatrix_equiv_self i.cycleRange.symm _

/-- Literal determinant on a tuple of marked spatial points. -/
def markedKernelDeterminant {τ : Type*} (K : τ → ℝ → τ → ℝ → ℝ) {k : ℕ}
    (z : Fin k → τ × ℝ) : ℝ :=
  (Matrix.of fun i j => K (z i).1 (z i).2 (z j).1 (z j).2).det

/-- The bordered determinant identity, with arbitrary marks on retained points. -/
theorem markedKernelDeterminant_prepend_expand {τ : Type*} {k : ℕ}
    (K : τ → ℝ → τ → ℝ → ℝ) (z : Fin (k+1) → τ × ℝ) (a : τ) (y : ℝ) :
    markedKernelDeterminant K (Fin.cons (a,y) z) =
      markedKernelDeterminant K z * K a y a y -
      ∑ i : Fin (k+1), K (z i).1 (z i).2 a y *
        (Matrix.of fun r c : Fin (k+1) =>
          let p : τ × ℝ := (Fin.cons (a,y) (i.removeNth z) : Fin (k+1) → τ × ℝ) r
          let q : τ × ℝ := (Fin.cons (z i) (i.removeNth z) : Fin (k+1) → τ × ℝ) c
          K p.1 p.2 q.1 q.2).det := by
  classical
  let A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ := Matrix.of fun i j =>
    K ((Fin.cons (a,y) z : Fin (k+2) → τ × ℝ) i).1 ((Fin.cons (a,y) z : Fin (k+2) → τ × ℝ) i).2
      ((Fin.cons (a,y) z : Fin (k+2) → τ × ℝ) j).1 ((Fin.cons (a,y) z : Fin (k+2) → τ × ℝ) j).2
  have h := BirdDet.det_bordered_expand A Fin.succ 0 0
  have hfull : BirdDet.bminor A 0 0 Fin.succ =
      markedKernelDeterminant K (Fin.cons (a,y) z) := by
    simp only [BirdDet.bminor, Fin.cons_zero_succ, Matrix.submatrix_id_id]
    rfl
  have hprincipal : BirdDet.pminor A Fin.succ = markedKernelDeterminant K z := by rfl
  have hborder (i : Fin (k+1)) : BirdDet.bminor A 0 i.succ (i.removeNth Fin.succ) =
      (Matrix.of fun r c : Fin (k+1) =>
        let p : τ × ℝ := (Fin.cons (a,y) (i.removeNth z) : Fin (k+1) → τ × ℝ) r
        let q : τ × ℝ := (Fin.cons (z i) (i.removeNth z) : Fin (k+1) → τ × ℝ) c
        K p.1 p.2 q.1 q.2).det := by
    unfold BirdDet.bminor
    congr 1
    ext r c
    refine Fin.cases ?_ (fun r => ?_) r <;>
      refine Fin.cases ?_ (fun c => ?_) c <;>
        simp [A, Fin.removeNth_apply]
  rw [hfull, hprincipal] at h
  simp_rw [hborder] at h
  simpa only [A, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_comm] using h

/-- The first variation under the sum of row and column weights. -/
theorem sum_det_updateRow_add_weights {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (α β : Fin k → ℝ) :
    (∑ i, (A.updateRow i (fun j => (α i + β j) * A i j)).det) =
      (∑ i, (α i + β i)) * A.det := by
  classical
  cases k with
  | zero => simp
  | succ k =>
    have heq (i : Fin (k+1)) :
        (A.updateRow i (fun j => (α i + β j) * A i j)).det =
        α i * A.det + (A.updateRow i (fun j => β j * A i j)).det := by
      have hf : (fun j => (α i + β j) * A i j) =
          α i • A i + (fun j => β j * A i j) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hf, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.updateRow_eq_self]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_det_updateRow_columnWeight, Finset.sum_add_distrib]
    ring

/-- Integrating a pivot border replaces its pivot row by the product integral. -/
theorem integral_marked_kernel_border {τ : Type*} {k : ℕ}
    (μ : Measure ℝ) (K : τ → ℝ → τ → ℝ → ℝ)
    (z : Fin (k+1) → τ × ℝ) (a : τ) (α β : Fin (k+1) → ℝ)
    (hprod : ∀ i j, Integrable (fun y => K (z i).1 (z i).2 a y *
      K a y (z j).1 (z j).2) μ ∧
      (∫ y, K (z i).1 (z i).2 a y * K a y (z j).1 (z j).2 ∂μ) =
        (α i + β j) * K (z i).1 (z i).2 (z j).1 (z j).2)
    (i : Fin (k+1)) :
    Integrable (fun y => K (z i).1 (z i).2 a y *
      (Matrix.of fun r c : Fin (k+1) =>
        let p : τ × ℝ := (Fin.cons (a,y) (i.removeNth z) : Fin (k+1) → τ × ℝ) r
        let q : τ × ℝ := (Fin.cons (z i) (i.removeNth z) : Fin (k+1) → τ × ℝ) c
        K p.1 p.2 q.1 q.2).det) μ ∧
    (∫ y, K (z i).1 (z i).2 a y *
      (Matrix.of fun r c : Fin (k+1) =>
        let p : τ × ℝ := (Fin.cons (a,y) (i.removeNth z) : Fin (k+1) → τ × ℝ) r
        let q : τ × ℝ := (Fin.cons (z i) (i.removeNth z) : Fin (k+1) → τ × ℝ) c
        K p.1 p.2 q.1 q.2).det ∂μ) =
      ((Matrix.of fun r c => K (z r).1 (z r).2 (z c).1 (z c).2).updateRow i
        (fun j => (α i + β j) * K (z i).1 (z i).2 (z j).1 (z j).2)).det := by
  classical
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
    Matrix.of fun r c => K (z r).1 (z r).2 (z c).1 (z c).2
  let e := i.cycleRange.symm
  have h := integral_mul_det_cons μ (fun y => K (z i).1 (z i).2 a y)
    (fun y j => K a y (z (e j)).1 (z (e j)).2)
    (fun r j => A (i.succAbove r) (e j))
    (fun j => (hprod i (e j)).1)
  have hm (y : ℝ) :
      (Matrix.of fun r c : Fin (k+1) =>
        let p : τ × ℝ := (Fin.cons (a,y) (i.removeNth z) : Fin (k+1) → τ × ℝ) r
        let q : τ × ℝ := (Fin.cons (z i) (i.removeNth z) : Fin (k+1) → τ × ℝ) c
        K p.1 p.2 q.1 q.2) =
      consMatrixRow (fun j => K a y (z (e j)).1 (z (e j)).2)
        (fun r j => A (i.succAbove r) (e j)) := by
    ext r c
    refine Fin.cases ?_ (fun r => ?_) r <;>
      refine Fin.cases ?_ (fun c => ?_) c <;>
        simp [e, A, consMatrixRow, Fin.removeNth_apply]
  simp_rw [← hm] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp_rw [(hprod _ _).2]
  exact det_cons_removeNth_row A i (fun j => (α i + β j) * A i j)

/-- Continuous one-point determinant recursion for an additive row-column product law. -/
theorem integral_markedKernelDeterminant_prepend_of_product {τ : Type*} {k : ℕ}
    (μ : Measure ℝ) (K : τ → ℝ → τ → ℝ → ℝ)
    (z : Fin k → τ × ℝ) (a : τ) (n : ℝ) (α β : Fin k → ℝ)
    (hdiag : Integrable (fun y => K a y a y) μ ∧ (∫ y, K a y a y ∂μ) = n)
    (hprod : ∀ i j, Integrable (fun y => K (z i).1 (z i).2 a y *
      K a y (z j).1 (z j).2) μ ∧
      (∫ y, K (z i).1 (z i).2 a y * K a y (z j).1 (z j).2 ∂μ) =
        (α i + β j) * K (z i).1 (z i).2 (z j).1 (z j).2) :
    Integrable (fun y => markedKernelDeterminant K (Fin.cons (a,y) z)) μ ∧
    (∫ y, markedKernelDeterminant K (Fin.cons (a,y) z) ∂μ) =
      (n - ∑ i, (α i + β i)) * markedKernelDeterminant K z := by
  classical
  cases k with
  | zero =>
    have heq (y : ℝ) : markedKernelDeterminant K (Fin.cons (a,y) z) = K a y a y := by
      simp [markedKernelDeterminant]
    simp_rw [heq]
    simpa [markedKernelDeterminant] using hdiag
  | succ k =>
    have hb (i : Fin (k+1)) := integral_marked_kernel_border μ K z a α β hprod i
    have hsum := integrable_finsetSum Finset.univ (fun i _ => (hb i).1)
    have hbase := hdiag.1.const_mul (markedKernelDeterminant K z)
    refine ⟨?_, ?_⟩
    · simp_rw [markedKernelDeterminant_prepend_expand]
      exact hbase.sub hsum
    · simp_rw [markedKernelDeterminant_prepend_expand]
      rw [integral_sub hbase hsum, integral_const_mul, hdiag.2,
        integral_finsetSum _ (fun i _ => (hb i).1)]
      simp_rw [(hb _).2]
      have hs := sum_det_updateRow_add_weights
        (Matrix.of fun r c : Fin (k+1) => K (z r).1 (z r).2 (z c).1 (z c).2) α β
      simp only [Matrix.of_apply] at hs
      rw [hs]
      change markedKernelDeterminant K z * n -
        (∑ i, (α i + β i)) * markedKernelDeterminant K z = _
      ring

/-- The number of retained points carrying a specified mark. -/
def markedTimeMultiplicity {τ : Type*} [DecidableEq τ] {k : ℕ}
    (a : τ) (z : Fin k → τ × ℝ) : ℕ :=
  (Finset.univ.filter fun i => (z i).1 = a).card

/-- The continuous marked-time one-point marginal recursion.  The two product
hypotheses are needed only at retained endpoints, allowing interval restrictions
and positive-time assumptions to be supplied by the caller. -/
theorem integral_markedKernelDeterminant_prepend {τ : Type*} [LinearOrder τ] {k n : ℕ}
    (μ : Measure ℝ) (K : τ → ℝ → τ → ℝ → ℝ)
    (z : Fin k → τ × ℝ) (a : τ)
    (hdiag : Integrable (fun y => K a y a y) μ ∧ (∫ y, K a y a y ∂μ) = (n : ℝ))
    (hprod : ∀ i j, Integrable (fun y => K (z i).1 (z i).2 a y *
      K a y (z j).1 (z j).2) μ ∧
      (∫ y, K (z i).1 (z i).2 a y * K a y (z j).1 (z j).2 ∂μ) =
        (1 - (if (z i).1 < a then 1 else 0) - (if a < (z j).1 then 1 else 0)) *
          K (z i).1 (z i).2 (z j).1 (z j).2) :
    Integrable (fun y => markedKernelDeterminant K (Fin.cons (a,y) z)) μ ∧
    (∫ y, markedKernelDeterminant K (Fin.cons (a,y) z) ∂μ) =
      ((n : ℝ) - (markedTimeMultiplicity a z : ℝ)) * markedKernelDeterminant K z := by
  classical
  let α : Fin k → ℝ := fun i => 1 - (if (z i).1 < a then 1 else 0)
  let β : Fin k → ℝ := fun i => -(if a < (z i).1 then 1 else 0)
  have hprod' (i j : Fin k) :
      Integrable (fun y => K (z i).1 (z i).2 a y * K a y (z j).1 (z j).2) μ ∧
      (∫ y, K (z i).1 (z i).2 a y * K a y (z j).1 (z j).2 ∂μ) =
        (α i + β j) * K (z i).1 (z i).2 (z j).1 (z j).2 := by
    simpa only [α, β, sub_eq_add_neg] using hprod i j
  have hw (i : Fin k) : α i + β i = if (z i).1 = a then 1 else 0 := by
    rcases lt_trichotomy (z i).1 a with h | h | h
    · simp [α, β, h, not_lt_of_ge h.le, h.ne]
    · simp [α, β, h]
    · simp [α, β, h, not_lt_of_ge h.le, h.ne']
  have hc : (∑ i, (α i + β i)) = (markedTimeMultiplicity a z : ℝ) := by
    simp_rw [hw]
    exact Finset.sum_boole _ _
  simpa only [hc] using
    integral_markedKernelDeterminant_prepend_of_product μ K z a (n : ℝ) α β hdiag hprod'

end MatrixBMDrift.AppendixB
