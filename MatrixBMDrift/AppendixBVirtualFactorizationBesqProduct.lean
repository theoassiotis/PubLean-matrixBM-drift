module

public import MatrixBMDrift.AppendixBVirtualFactorizationBesq

/-! Product assembly on the actual alternating carrier, with all kernel
entry premises explicit and a multiplier independent of array locations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- Split the physical levels into the bottom and their successive equal /
unequal pairs, retaining their literal increasing order. -/
theorem virtualPhysicalLevel_product (k : ℕ) (f : Fin (2*k+1) → ℝ) :
    (∏ a, f a) = f 0 * ∏ j : Fin k,
      f ⟨2*j.val+1,by omega⟩ * f ⟨2*j.val+2,by omega⟩ := by
  rw [Fin.prod_univ_succ]
  congr 1
  let e : (Fin k × Fin 2) ≃ Fin (2*k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
  calc
    (∏ i : Fin (2*k), f i.succ) = ∏ p : Fin k × Fin 2, f (e p).succ := by
      apply Fintype.prod_equiv e.symm
      intro i
      simp
    _ = _ := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro j _
      rw [Fin.prod_univ_two]
      congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [e,finProdFinEquiv] <;> omega

/-- Equal-link determinant after removing the harmless simultaneous Fin casts. -/
theorem virtualLiteralPhysicalBlock_det_equalMatrix
    {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (a : Fin m) (hb : b a.succ = 0) {p : ℕ}
    (hl : w a.castSucc = p) (hu : w a.succ = p)
    (weight : ℝ → ℝ) (x y : Row p)
    (hT : ∀ i j,
      T ⟨a.castSucc,(finCongr hl).symm i⟩ ⟨a.succ,(finCongr hu).symm j⟩ =
        weight (x i) * (if x i ≤ y j then 1 else 0)) :
    (virtualLiteralPhysicalBlock hzero hstep A T a.succ).det =
      (arrayWeightedEqualMatrix weight x y).det := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr hu).symm,
    virtualLiteralPhysicalBlock_eq_equalMatrix hzero hstep A T a hb hl hu weight x y hT]

/-- Unequal-link determinant after removing simultaneous Fin casts. -/
theorem virtualLiteralPhysicalBlock_det_unequalMatrix
    {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (a : Fin m) (hb : b a.succ = 1) {p : ℕ}
    (hl : w a.castSucc = p) (hu : w a.succ = p+1)
    (weight : ℝ → ℝ) (y : Row p) (z : Row (p+1))
    (hT : ∀ i j,
      T ⟨a.castSucc,(finCongr hl).symm i⟩ ⟨a.succ,(finCongr hu).symm j⟩ =
        weight (y i) * (if y i < z j then -1 else 0))
    (hA : ∀ i j, A ⟨a.succ,i⟩ ⟨a.succ,j⟩ = 1) :
    (virtualLiteralPhysicalBlock hzero hstep A T a.succ).det =
      (arrayWeightedUnequalMatrix weight y z).det := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr hu).symm,
    virtualLiteralPhysicalBlock_eq_unequalMatrix hzero hstep A T a hb hl hu weight y z hT hA]

/-- The generic alternating physical product is the existing literal
array-layer determinant product for the paper's scalar weights. -/
theorem virtualWeightedLayerProduct_eq_arrayLayers {n : ℕ}
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (x : HalfArray n) :
    (∏ j : Fin (n-1),
      (arrayWeightedEqualMatrix
        (fun u => ψ (parameter (j.val+1)) u * ψ (parameter j.val) u * speedDensity a b u)
        (arrayOddRow x j.val) (arrayEvenRow x j.val)).det *
      (arrayWeightedUnequalMatrix
        (fun u => (ψ (parameter (j.val+1)) u)⁻¹ ^ 2 * scaleDensity a b u)
        (arrayEvenRow x j.val) (arrayOddRow x (j.val+1))).det) =
      ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant a b ψ parameter x j := by
  exact Fin.prod_univ_eq_prod_range (fun j => arrayLayerDeterminant a b ψ parameter x j) _

/-- The bottom canonical block is the literal one-by-one birth row one. -/
theorem virtualHalfArray_bottom_det (n : ℕ)
    (A : Matrix (VirtualSource (virtualHalfArrayBirth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (T : Matrix (VirtualSlot (virtualHalfArrayWidth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (hA : ∀ a i j, A ⟨a,i⟩ ⟨a,j⟩ = 1) :
    (virtualLiteralPhysicalBlock (virtualHalfArray_balance_zero n)
      (virtualHalfArray_balance_step n) A T 0).det = 1 := by
  have hw : virtualHalfArrayWidth n 0 = 1 := by simp [virtualHalfArrayWidth]
  rw [← Matrix.det_submatrix_equiv_self (finCongr hw).symm,Matrix.det_fin_one]
  simp [virtualLiteralPhysicalBlock,virtualPhysicalRowEquiv,virtualInitialRowEquiv,hA]

/-- Specialized full-size factorization on the actual HalfArray carrier.
Every assumption is an explicit kernel-entry identity: causality, adjacent
weighted cumulative transfers, birth row one, and terminal tests. The displayed
multiplier is independent of x, A, B, T and F. -/
theorem virtualHalfArray_full_det_product
    {n : ℕ} (hn : 0 < n) (x : HalfArray n)
    (G : Matrix (VirtualSource (virtualHalfArrayBirth n))
      (VirtualSource (virtualHalfArrayBirth n)) ℝ) (hG : G.det ≠ 0)
    (A : Matrix (VirtualSource (virtualHalfArrayBirth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (B : Matrix (VirtualSlot (virtualHalfArrayWidth n)) (VirtualSource (virtualHalfArrayBirth n)) ℝ)
    (T : Matrix (VirtualSlot (virtualHalfArrayWidth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (equalW growW : ℕ → ℝ → ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (hACausal : ∀ s u, u.1 < s.1 → A s u = 0)
    (hTCausal : ∀ u v, v.1 ≤ u.1 → T u v = 0)
    (hBirth : ∀ a i j, A ⟨a,i⟩ ⟨a,j⟩ = 1)
    (hEqual : ∀ (j : Fin (n-1)) i k,
      T ⟨(virtualHalfArrayEqualPre j.val (by have := j.isLt; omega)).castSucc,
        (finCongr (virtualHalfArray_equal_widths j.val (by have := j.isLt; omega)).1).symm i⟩
        ⟨(virtualHalfArrayEqualPre j.val (by have := j.isLt; omega)).succ,
          (finCongr (virtualHalfArray_equal_widths j.val (by have := j.isLt; omega)).2.1).symm k⟩ =
        equalW j.val (arrayOddRow x j.val i) *
          (if arrayOddRow x j.val i ≤ arrayEvenRow x j.val k then 1 else 0))
    (hGrow : ∀ (j : Fin (n-1)) i k,
      T ⟨(virtualHalfArrayUnequalPre j.val (by have := j.isLt; omega)).castSucc,
        (finCongr (virtualHalfArray_unequal_widths j.val (by have := j.isLt; omega)).1).symm i⟩
        ⟨(virtualHalfArrayUnequalPre j.val (by have := j.isLt; omega)).succ,
          (finCongr (virtualHalfArray_unequal_widths j.val (by have := j.isLt; omega)).2.1).symm k⟩ =
        growW j.val (arrayEvenRow x j.val i) *
          (if arrayEvenRow x j.val i < arrayOddRow x (j.val+1) k then -1 else 0))
    (hTerminal : ∀ i j,
      B ⟨Fin.last (2*(n-1)),virtualHalfArrayBirthTerminal hn ((virtualHalfArraySourceEquiv hn).symm i)⟩
        ((virtualHalfArraySourceEquiv hn).symm j) = F j i) :
    (B * G⁻¹ * A - T).det =
      virtualLiteralMultiplier (virtualHalfArray_balance_zero n)
        (virtualHalfArray_balance_step n) (virtualHalfArrayBirthTerminal hn) G *
      ((∏ j : Fin (n-1),
        (arrayWeightedEqualMatrix (equalW j.val) (arrayOddRow x j.val) (arrayEvenRow x j.val)).det *
        (arrayWeightedUnequalMatrix (growW j.val) (arrayEvenRow x j.val) (arrayOddRow x (j.val+1))).det) *
          F.det) := by
  rw [virtualFullSize_det_literal _ _ (virtualHalfArray_balance_zero n)
    (virtualHalfArray_balance_step n) (virtualHalfArrayBirthTerminal hn) G hG A B T hACausal hTCausal]
  rw [virtualLiteralTerminalBlock_det_eq (virtualHalfArrayBirthTerminal hn)
    (virtualHalfArraySourceEquiv hn) B F hTerminal]
  congr 2
  rw [virtualPhysicalLevel_product,virtualHalfArray_bottom_det n A T hBirth,one_mul]
  apply Finset.prod_congr rfl
  intro j _
  have hj : j.val+1<n := by have := j.isLt; omega
  have hE := virtualLiteralPhysicalBlock_det_equalMatrix
    (virtualHalfArray_balance_zero n) (virtualHalfArray_balance_step n) A T
    (virtualHalfArrayEqualPre j.val hj) (virtualHalfArray_equal_widths j.val hj).2.2
    (virtualHalfArray_equal_widths j.val hj).1 (virtualHalfArray_equal_widths j.val hj).2.1
    (equalW j.val) (arrayOddRow x j.val) (arrayEvenRow x j.val) (hEqual j)
  have hU := virtualLiteralPhysicalBlock_det_unequalMatrix
    (virtualHalfArray_balance_zero n) (virtualHalfArray_balance_step n) A T
    (virtualHalfArrayUnequalPre j.val hj) (virtualHalfArray_unequal_widths j.val hj).2.2
    (virtualHalfArray_unequal_widths j.val hj).1 (virtualHalfArray_unequal_widths j.val hj).2.1
    (growW j.val) (arrayEvenRow x j.val) (arrayOddRow x (j.val+1)) (hGrow j)
    (hBirth (virtualHalfArrayUnequalPre j.val hj).succ)
  exact congrArg₂ (· * ·) hE hU

end MatrixBMDrift.AppendixB
