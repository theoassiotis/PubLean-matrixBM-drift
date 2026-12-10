module

public import MatrixBMDrift.AppendixBDeterminantalKernel
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-! Scalar integration of finite-rank correlation determinants. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- A continuous-space finite-rank projection kernel in its exact integral form. -/
structure ProjectionKernel (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (N : ℕ) : Prop where
  diagonal_integrable : Integrable (fun y => K y y) μ
  diagonal_integral : (∫ y, K y y ∂μ) = (N : ℝ)
  product_integrable : ∀ x z, Integrable (fun y => K x y * K y z) μ
  product_integral : ∀ x z, (∫ y, K x y * K y z ∂μ) = K x z

/-- A first row adjoined to a rectangular matrix, with its square matrix type explicit. -/
def consMatrixRow {k : ℕ} (v : Fin (k+1) → ℝ) (A : Matrix (Fin k) (Fin (k+1)) ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Fin.cons v A

/-- A determinant is a genuine linear functional of one row, including its Bochner integral. -/
theorem integral_mul_det_cons {k : ℕ} (μ : Measure ℝ)
    (g : ℝ → ℝ) (f : ℝ → Fin (k+1) → ℝ) (A : Matrix (Fin k) (Fin (k+1)) ℝ)
    (hint : ∀ j, Integrable (fun y => g y * f y j) μ) :
    Integrable (fun y => g y * (consMatrixRow (f y) A).det) μ ∧
      (∫ y, g y * (consMatrixRow (f y) A).det ∂μ) =
        (consMatrixRow (fun j => ∫ y, g y * f y j ∂μ) A).det := by
  classical
  have hdet (v : Fin (k+1) → ℝ) : (consMatrixRow v A).det =
      ∑ j : Fin (k+1), ((-1 : ℝ)^j.val * (A.submatrix id j.succAbove).det) * v j := by
    rw [Matrix.det_succ_row _ 0]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_zero, zero_add, Fin.succAbove_zero]
    change (-1 : ℝ)^j.val * v j *
      ((consMatrixRow v A).submatrix Fin.succ j.succAbove).det = _
    have hm : (consMatrixRow v A).submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext i l
      simp [consMatrixRow]
    rw [hm]
    ring
  have hexpand (y : ℝ) : g y * (consMatrixRow (f y) A).det =
      ∑ j : Fin (k+1), ((-1 : ℝ)^j.val * (A.submatrix id j.succAbove).det) * (g y * f y j) := by
    rw [hdet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (j : Fin (k+1)) := (hint j).const_mul
    ((-1 : ℝ)^j.val * (A.submatrix id j.succAbove).det)
  refine ⟨?_, ?_⟩
  · simp_rw [hexpand]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · simp_rw [hexpand]
    rw [integral_finsetSum _ (fun j _ => hi j), hdet]
    simp_rw [integral_const_mul]

/-- The determinant of the kernel evaluated on a literal finite tuple. -/
def kernelDeterminant (K : ℝ → ℝ → ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k => K (x i) (x j)).det

/-- Prepending one real point to a finite tuple. -/
def prependPoint {k : ℕ} (a : ℝ) (x : Fin k → ℝ) : Fin (k+1) → ℝ := Fin.cons a x

/-- A repeated-point border integrates to the principal determinant by the projection law. -/
theorem integral_kernel_border {k : ℕ} (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) {N : ℕ}
    (hK : ProjectionKernel μ K N) (x : Fin k → ℝ) (a : ℝ) :
    Integrable (fun y => K a y *
      (Matrix.of fun i j : Fin (k+1) => K ((prependPoint y x) i) ((prependPoint a x) j)).det) μ ∧
    (∫ y, K a y *
      (Matrix.of fun i j : Fin (k+1) => K ((prependPoint y x) i) ((prependPoint a x) j)).det ∂μ) =
      kernelDeterminant K (prependPoint a x) := by
  let c : Fin (k+1) → ℝ := prependPoint a x
  let A : Matrix (Fin k) (Fin (k+1)) ℝ := fun i j => K (x i) (c j)
  have h := integral_mul_det_cons μ (K a) (fun y j => K y (c j)) A
    (fun j => hK.product_integrable a (c j))
  have hm (y : ℝ) : (Matrix.of fun i j : Fin (k+1) =>
      K ((prependPoint y x) i) (c j)) = consMatrixRow (fun j => K y (c j)) A := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [A, consMatrixRow, prependPoint]
  simp_rw [← hm] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp_rw [hK.product_integral]
  unfold kernelDeterminant
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [consMatrixRow, prependPoint, A, c]

/-- A mixed row-column kernel minor. -/
def kernelCrossDeterminant (K : ℝ → ℝ → ℝ) {k : ℕ}
    (x z : Fin k → ℝ) : ℝ := (Matrix.of fun i j : Fin k => K (x i) (z j)).det

/-- Pinned Mathlib's division-free bordered determinant identity specialized to a kernel. -/
theorem kernelDeterminant_prepend_expand {k : ℕ} (K : ℝ → ℝ → ℝ)
    (x : Fin (k+1) → ℝ) (y : ℝ) :
    kernelDeterminant K (prependPoint y x) = kernelDeterminant K x * K y y -
      ∑ a : Fin (k+1), K (x a) y *
        kernelCrossDeterminant K (prependPoint y (a.removeNth x))
          (prependPoint (x a) (a.removeNth x)) := by
  classical
  let A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
    Matrix.of fun i j => K (prependPoint y x i) (prependPoint y x j)
  have h := BirdDet.det_bordered_expand A Fin.succ 0 0
  have hfull : BirdDet.bminor A 0 0 Fin.succ = kernelDeterminant K (prependPoint y x) := by
    simp only [BirdDet.bminor, Fin.cons_zero_succ, Matrix.submatrix_id_id]
    rfl
  have hprincipal : BirdDet.pminor A Fin.succ = kernelDeterminant K x := by
    unfold BirdDet.pminor kernelDeterminant
    congr 1
  have hborder (a : Fin (k+1)) : BirdDet.bminor A 0 a.succ (a.removeNth Fin.succ) =
      kernelCrossDeterminant K (prependPoint y (a.removeNth x))
        (prependPoint (x a) (a.removeNth x)) := by
    unfold BirdDet.bminor kernelCrossDeterminant
    congr 1
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [A, prependPoint, Fin.removeNth_apply]
  rw [hfull, hprincipal] at h
  simp_rw [hborder] at h
  simp only [A, Matrix.of_apply, prependPoint, Fin.cons_zero, Fin.cons_succ] at h
  simpa only [prependPoint, mul_comm] using h

/-- Simultaneously moving the same tuple entry to the first row and column has sign one. -/
theorem kernelDeterminant_prepend_removeNth {k : ℕ} (K : ℝ → ℝ → ℝ)
    (x : Fin (k+1) → ℝ) (a : Fin (k+1)) :
    kernelDeterminant K (prependPoint (x a) (a.removeNth x)) = kernelDeterminant K x := by
  unfold prependPoint
  rw [Fin.cons_removeNth_eq_comp_cycleRange_symm]
  exact Matrix.det_submatrix_equiv_self a.cycleRange.symm
    (Matrix.of fun i j : Fin (k+1) => K (x i) (x j))

/-- Dyson's determinant integration lemma, with its full scalar integrability proved.
This is the analytic recursion needed to pass from a fixed-size joint density to
all lower-order equal-time factorial correlations. -/
theorem integral_kernelDeterminant_prepend {k N : ℕ} (μ : Measure ℝ) (K : ℝ → ℝ → ℝ)
    (hK : ProjectionKernel μ K N) (x : Fin k → ℝ) :
    Integrable (fun y => kernelDeterminant K (prependPoint y x)) μ ∧
    (∫ y, kernelDeterminant K (prependPoint y x) ∂μ) =
      ((N : ℝ) - (k : ℝ)) * kernelDeterminant K x := by
  classical
  cases k with
  | zero =>
    have heq (y : ℝ) : kernelDeterminant K (prependPoint y x) = K y y := by
      simp [kernelDeterminant, prependPoint ]
    simp_rw [heq]
    exact ⟨hK.diagonal_integrable, by simpa [kernelDeterminant] using hK.diagonal_integral⟩
  | succ k =>
    have hb (a : Fin (k+1)) := integral_kernel_border μ K hK (a.removeNth x) (x a)
    have hbvalue (a : Fin (k+1)) : (∫ y, K (x a) y *
        kernelCrossDeterminant K (prependPoint y (a.removeNth x))
          (prependPoint (x a) (a.removeNth x)) ∂μ) = kernelDeterminant K x := by
      exact (hb a).2.trans (kernelDeterminant_prepend_removeNth K x a)
    have hbi (a : Fin (k+1)) : Integrable (fun y => K (x a) y *
        kernelCrossDeterminant K (prependPoint y (a.removeNth x))
          (prependPoint (x a) (a.removeNth x))) μ := (hb a).1
    have hsum := integrable_finsetSum Finset.univ (fun a _ => hbi a)
    have hbase := hK.diagonal_integrable.const_mul (kernelDeterminant K x)
    refine ⟨?_, ?_⟩
    · simp_rw [kernelDeterminant_prepend_expand]
      exact hbase.sub hsum
    · simp_rw [kernelDeterminant_prepend_expand]
      rw [integral_sub hbase hsum, integral_const_mul, hK.diagonal_integral,
        integral_finsetSum _ (fun a _ => hbi a)]
      simp only [hbvalue, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The source's equal-time inverse-pairing kernel satisfies the actual projection integrals. -/
theorem conditionedExtendedKernel_projection {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0 < t) :
    ProjectionKernel (volume.restrict D.interval)
      (fun u v => conditionedExtendedKernel D rate x t u t v) n := by
  have hd := integral_conditionedExtendedKernel_diagonal D rate x hD hx hH t ht
  have hp := integral_forward_mul_dual D rate x hD hx hH t ht
  have hexpand (u v w : ℝ) :
      conditionedExtendedKernel D rate x t u t v * conditionedExtendedKernel D rate x t v t w =
      ∑ i : Fin n, ∑ j : Fin n,
        (dualColumn D rate x t i u * forwardColumn D.p x t j w) *
          (forwardColumn D.p x t i v * dualColumn D rate x t j v) := by
    rw [conditionedExtendedKernel_equalTime_eq_sum_dual, conditionedExtendedKernel_equalTime_eq_sum_dual,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (u w : ℝ) (i j : Fin n) : Integrable
      (fun v => (dualColumn D rate x t i u * forwardColumn D.p x t j w) *
        (forwardColumn D.p x t i v * dualColumn D rate x t j v)) (volume.restrict D.interval) :=
    (hp i j).1.const_mul _
  refine ⟨hd.1, hd.2, ?_, ?_⟩
  · intro u w
    simp_rw [hexpand]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi u w i j))
  · intro u w
    simp_rw [hexpand]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi u w i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi u w _ j), integral_const_mul, (hp _ _).2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
    exact (conditionedExtendedKernel_equalTime_eq_sum_dual D rate x t u w).symm

end MatrixBMDrift.AppendixB
