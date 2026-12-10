module

public import MatrixBMDrift.AppendixBVirtualFactorizationLiteral
public import MatrixBMDrift.AppendixBArrayFactorization

/-! Birth and width geometry for the literal alternating HalfArray carrier,
and local canonical-block adapters to the weighted link matrices. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- There are 2n-1 physical levels, indexed from zero. -/
def virtualHalfArrayWidth (n : ℕ) (a : Fin (2*(n-1)+1)) : ℕ := (a.val+2)/2

/-- A virtual source is born at each even zero-based physical level. -/
def virtualHalfArrayBirth (n : ℕ) (a : Fin (2*(n-1)+1)) : ℕ :=
  if a.val % 2 = 0 then 1 else 0

 theorem virtualHalfArrayBirth_eq_even (n : ℕ) (a : Fin (2*(n-1)+1)) :
    virtualHalfArrayBirth n a = if Even a.val then 1 else 0 := by
  simp [virtualHalfArrayBirth,Nat.even_iff]

 theorem virtualHalfArray_balance_zero (n : ℕ) :
    virtualHalfArrayWidth n 0 = virtualHalfArrayBirth n 0 := by
  simp [virtualHalfArrayWidth,virtualHalfArrayBirth]

 theorem virtualHalfArray_balance_step (n : ℕ) (a : Fin (2*(n-1))) :
    virtualHalfArrayWidth n a.succ = virtualHalfArrayWidth n a.castSucc +
      virtualHalfArrayBirth n a.succ := by
  simp only [virtualHalfArrayWidth,virtualHalfArrayBirth,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> omega

 theorem virtualHalfArray_terminal_width {n : ℕ} (hn : 0 < n) :
    virtualHalfArrayWidth n (Fin.last (2*(n-1))) = n := by
  simp only [virtualHalfArrayWidth,Fin.val_last]
  omega

 theorem virtualHalfArray_source_card {n : ℕ} (hn : 0 < n) :
    Fintype.card (VirtualSource (virtualHalfArrayBirth n)) = n := by
  rw [virtualSource_card_eq_terminal _ _ (virtualHalfArray_balance_zero n)
    (virtualHalfArray_balance_step n),virtualHalfArray_terminal_width hn]

/-- A fixed terminal source/test enumeration is available from birth balance. -/
def virtualHalfArrayTerminal (n : ℕ) :
    VirtualSource (virtualHalfArrayBirth n) ≃
      Fin (virtualHalfArrayWidth n (Fin.last (2*(n-1)))) :=
  Fintype.equivOfCardEq ((virtualSource_card_eq_terminal _ _
    (virtualHalfArray_balance_zero n) (virtualHalfArray_balance_step n)).trans
      (Fintype.card_fin _).symm)

section Entries
variable {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)

/-- Physical rows keep the literal transition entry after removal of the
augmentation's row minus sign. -/
theorem virtualLiteralPhysicalBlock_previous_entry
    (a : Fin m) (i : Fin (w a.castSucc)) (j : Fin (w a.succ)) :
    virtualLiteralPhysicalBlock hzero hstep A T a.succ
      ((finCongr (hstep a)).symm (Fin.castAdd (b a.succ) i)) j =
      T ⟨a.castSucc,i⟩ ⟨a.succ,j⟩ := by
  simp [virtualLiteralPhysicalBlock,virtualPhysicalRowEquiv,Equiv.trans_apply,
    virtualSuccessorRowEquiv]

/-- The newly born rows keep their literal injection entry. -/
theorem virtualLiteralPhysicalBlock_birth_entry
    (a : Fin m) (i : Fin (b a.succ)) (j : Fin (w a.succ)) :
    virtualLiteralPhysicalBlock hzero hstep A T a.succ
      ((finCongr (hstep a)).symm (Fin.natAdd (w a.castSucc) i)) j =
      A ⟨a.succ,i⟩ ⟨a.succ,j⟩ := by
  simp [virtualLiteralPhysicalBlock,virtualPhysicalRowEquiv,Equiv.trans_apply,
    virtualSuccessorRowEquiv]

/-- Equal-width link matrix in exact finite coordinates. The entry premise
can be supplied by either a weak cumulative kernel or a strict kernel away
from adjacent ties. -/
theorem virtualLiteralPhysicalBlock_eq_equalMatrix
    (a : Fin m) (hb : b a.succ = 0) {p : ℕ}
    (hl : w a.castSucc = p) (hu : w a.succ = p)
    (weight : ℝ → ℝ) (x y : Row p)
    (hT : ∀ i j,
      T ⟨a.castSucc,(finCongr hl).symm i⟩ ⟨a.succ,(finCongr hu).symm j⟩ =
        weight (x i) * (if x i ≤ y j then 1 else 0)) :
    (virtualLiteralPhysicalBlock hzero hstep A T a.succ).submatrix
      (finCongr hu).symm (finCongr hu).symm = arrayWeightedEqualMatrix weight x y := by
  ext i j
  have hrow : (finCongr hu).symm i = (finCongr (hstep a)).symm
      (Fin.castAdd (b a.succ) ((finCongr hl).symm i)) := by
    apply Fin.ext
    rfl
  change virtualLiteralPhysicalBlock hzero hstep A T a.succ
    ((finCongr hu).symm i) ((finCongr hu).symm j) = _
  rw [hrow,virtualLiteralPhysicalBlock_previous_entry]
  exact hT i j

/-- Unequal-width link matrix: previous real rows followed by the literal
virtual row one, exactly as in the array Gibbs determinant. -/
theorem virtualLiteralPhysicalBlock_eq_unequalMatrix
    (a : Fin m) (hb : b a.succ = 1) {p : ℕ}
    (hl : w a.castSucc = p) (hu : w a.succ = p+1)
    (weight : ℝ → ℝ) (y : Row p) (z : Row (p+1))
    (hT : ∀ i j,
      T ⟨a.castSucc,(finCongr hl).symm i⟩ ⟨a.succ,(finCongr hu).symm j⟩ =
        weight (y i) * (if y i < z j then -1 else 0))
    (hA : ∀ i j, A ⟨a.succ,i⟩ ⟨a.succ,j⟩ = 1) :
    (virtualLiteralPhysicalBlock hzero hstep A T a.succ).submatrix
      (finCongr hu).symm (finCongr hu).symm = arrayWeightedUnequalMatrix weight y z := by
  ext i j
  induction i using Fin.lastCases with
  | cast i =>
      have hrow : (finCongr hu).symm i.castSucc = (finCongr (hstep a)).symm
          (Fin.castAdd (b a.succ) ((finCongr hl).symm i)) := by
        apply Fin.ext
        rfl
      change virtualLiteralPhysicalBlock hzero hstep A T a.succ
        ((finCongr hu).symm i.castSucc) ((finCongr hu).symm j) = _
      rw [hrow,virtualLiteralPhysicalBlock_previous_entry,hT]
      simp [arrayWeightedUnequalMatrix,arrayUnequalMatrix]
  | last =>
      let born : Fin (b a.succ) := (finCongr hb).symm 0
      have hrow : (finCongr hu).symm (Fin.last p) = (finCongr (hstep a)).symm
          (Fin.natAdd (w a.castSucc) born) := by
        apply Fin.ext
        simp [born,hl]
      change virtualLiteralPhysicalBlock hzero hstep A T a.succ
        ((finCongr hu).symm (Fin.last p)) ((finCongr hu).symm j) = _
      rw [hrow,virtualLiteralPhysicalBlock_birth_entry,hA]
      simp

end Entries

/-- Sources in the alternating carrier are ordered by their actual even
birth level, giving exactly the n source/test labels. -/
def virtualHalfArraySourceEquiv {n : ℕ} (hn : 0 < n) :
    VirtualSource (virtualHalfArrayBirth n) ≃ Fin n :=
  Equiv.ofBijective (fun s => ⟨s.1.val/2,by have := s.1.isLt; omega⟩) (by
    constructor
    · rintro ⟨a,i⟩ ⟨c,j⟩ h
      have ha : a.val%2=0 := by
        by_contra hmod
        have hi := i.isLt
        simp [virtualHalfArrayBirth,hmod] at hi
      have hc : c.val%2=0 := by
        by_contra hmod
        have hj := j.isLt
        simp [virtualHalfArrayBirth,hmod] at hj
      have hval : a.val/2=c.val/2 := congrArg Fin.val h
      have hac : a=c := Fin.ext (by omega)
      subst c
      have hi := i.isLt
      have hj := j.isLt
      simp only [virtualHalfArrayBirth,ha,ite_true] at hi hj
      have hij : i=j := Fin.ext (by omega)
      subst j
      rfl
    · intro k
      let a : Fin (2*(n-1)+1) := ⟨2*k.val,by have := k.isLt; omega⟩
      let i : Fin (virtualHalfArrayBirth n a) := ⟨0,by simp [virtualHalfArrayBirth,a]⟩
      refine ⟨⟨a,i⟩,?_⟩
      apply Fin.ext
      simp [a])

@[simp] theorem virtualHalfArraySourceEquiv_val {n : ℕ} (hn : 0 < n)
    (s : VirtualSource (virtualHalfArrayBirth n)) :
    (virtualHalfArraySourceEquiv hn s).val = s.1.val/2 := rfl

/-- In natural source order, label i is born at physical level 2i. -/
@[simp] theorem virtualHalfArraySourceEquiv_symm_level {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((virtualHalfArraySourceEquiv hn).symm i).1.val = 2*i.val := by
  let s := (virtualHalfArraySourceEquiv hn).symm i
  have hq : s.1.val/2=i.val := by
    simpa only [virtualHalfArraySourceEquiv_val] using
      congrArg Fin.val ((virtualHalfArraySourceEquiv hn).apply_symm_apply i)
  have he : s.1.val%2=0 := by
    by_contra hmod
    have hi := s.2.isLt
    simp [virtualHalfArrayBirth,hmod] at hi
  change s.1.val=2*i.val
  omega

/-- Every nonempty birth fibre is its single virtual row. -/
@[simp] theorem virtualHalfArraySourceEquiv_symm_index {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((virtualHalfArraySourceEquiv hn).symm i).2.val = 0 := by
  have hi := ((virtualHalfArraySourceEquiv hn).symm i).2.isLt
  unfold virtualHalfArrayBirth at hi
  split_ifs at hi <;> omega

/-- Natural birth ordering can be used as the chosen terminal row order. -/
def virtualHalfArrayBirthTerminal {n : ℕ} (hn : 0 < n) :
    VirtualSource (virtualHalfArrayBirth n) ≃
      Fin (virtualHalfArrayWidth n (Fin.last (2*(n-1)))) :=
  (virtualHalfArraySourceEquiv hn).trans (finCongr (virtualHalfArray_terminal_width hn).symm)

@[simp] theorem virtualHalfArrayBirthTerminal_symm_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (virtualHalfArrayBirthTerminal hn ((virtualHalfArraySourceEquiv hn).symm i)).val = i.val := by
  simp [virtualHalfArrayBirthTerminal]

/-- Physical virtual slots retain exactly the original HalfArray particles. -/
def virtualHalfArraySlotEquiv {n : ℕ} (hn : 0 < n) :
    VirtualSlot (virtualHalfArrayWidth n) ≃ Particle n where
  toFun := fun ⟨a,i⟩ => ⟨⟨a.val,by have := a.isLt; omega⟩,⟨i.val,i.isLt⟩⟩
  invFun := fun ⟨a,i⟩ => ⟨⟨a.val,by have := a.isLt; omega⟩,⟨i.val,i.isLt⟩⟩
  left_inv := by rintro ⟨a,i⟩; rfl
  right_inv := by rintro ⟨a,i⟩; rfl

/-- Reading a virtual physical slot is the literal original array coordinate. -/
theorem virtualHalfArraySlotEquiv_readout {n : ℕ} (hn : 0 < n)
    (x : HalfArray n) (u : VirtualSlot (virtualHalfArrayWidth n)) :
    x (virtualHalfArraySlotEquiv hn u).1 (virtualHalfArraySlotEquiv hn u).2 =
      arrayAt x u.1.val u.2.val := by
  rcases u with ⟨a,i⟩
  have ha : a.val < 2*n-1 := by have := a.isLt; omega
  have hi : i.val < rowWidth (⟨a.val,ha⟩ : Level n) := i.isLt
  simp only [arrayAt,dite_eq_left ha,dite_eq_left hi,virtualHalfArraySlotEquiv]
  rfl

/-- The predecessor index for an equal-width physical link. -/
def virtualHalfArrayEqualPre {n : ℕ} (j : ℕ) (hj : j+1 < n) : Fin (2*(n-1)) :=
  ⟨2*j,by omega⟩

/-- The predecessor index for an unequal-width physical link. -/
def virtualHalfArrayUnequalPre {n : ℕ} (j : ℕ) (hj : j+1 < n) : Fin (2*(n-1)) :=
  ⟨2*j+1,by omega⟩

 theorem virtualHalfArray_equal_widths {n : ℕ} (j : ℕ) (hj : j+1 < n) :
    virtualHalfArrayWidth n (virtualHalfArrayEqualPre j hj).castSucc = j+1 ∧
    virtualHalfArrayWidth n (virtualHalfArrayEqualPre j hj).succ = j+1 ∧
    virtualHalfArrayBirth n (virtualHalfArrayEqualPre j hj).succ = 0 := by
  simp [virtualHalfArrayWidth,virtualHalfArrayBirth,virtualHalfArrayEqualPre]
  omega

 theorem virtualHalfArray_unequal_widths {n : ℕ} (j : ℕ) (hj : j+1 < n) :
    virtualHalfArrayWidth n (virtualHalfArrayUnequalPre j hj).castSucc = j+1 ∧
    virtualHalfArrayWidth n (virtualHalfArrayUnequalPre j hj).succ = j+2 ∧
    virtualHalfArrayBirth n (virtualHalfArrayUnequalPre j hj).succ = 1 := by
  simp [virtualHalfArrayWidth,virtualHalfArrayBirth,virtualHalfArrayUnequalPre]
  omega

/-- A strict cumulative indicator equals the weak link indicator off ties. -/
theorem virtualWeighted_strict_eq_weak (weight : ℝ → ℝ) {x y : ℝ} (hne : x ≠ y) :
    weight x * (if x < y then (1:ℝ) else 0) =
      weight x * (if x ≤ y then (1:ℝ) else 0) := by
  have h : x < y ↔ x ≤ y := ⟨le_of_lt,fun h => lt_of_le_of_ne h hne⟩
  simp only [h]

/-- At the actual alternating equal level, the ordered literal virtual
block is the original array weighted equal-link matrix. -/
theorem virtualHalfArray_equal_block {n : ℕ} (j : ℕ) (hj : j+1 < n)
    (A : Matrix (VirtualSource (virtualHalfArrayBirth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (T : Matrix (VirtualSlot (virtualHalfArrayWidth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (weight : ℝ → ℝ) (x : HalfArray n)
    (hT : ∀ i k,
      T ⟨(virtualHalfArrayEqualPre j hj).castSucc,
        (finCongr (virtualHalfArray_equal_widths j hj).1).symm i⟩
        ⟨(virtualHalfArrayEqualPre j hj).succ,
          (finCongr (virtualHalfArray_equal_widths j hj).2.1).symm k⟩ =
        weight (arrayOddRow x j i) *
          (if arrayOddRow x j i ≤ arrayEvenRow x j k then 1 else 0)) :
    (virtualLiteralPhysicalBlock (virtualHalfArray_balance_zero n)
      (virtualHalfArray_balance_step n) A T (virtualHalfArrayEqualPre j hj).succ).submatrix
      (finCongr (virtualHalfArray_equal_widths j hj).2.1).symm
      (finCongr (virtualHalfArray_equal_widths j hj).2.1).symm =
      arrayWeightedEqualMatrix weight (arrayOddRow x j) (arrayEvenRow x j) := by
  exact virtualLiteralPhysicalBlock_eq_equalMatrix _ _ A T _
    (virtualHalfArray_equal_widths j hj).2.2
    (virtualHalfArray_equal_widths j hj).1 (virtualHalfArray_equal_widths j hj).2.1
    weight (arrayOddRow x j) (arrayEvenRow x j) hT

/-- At the actual alternating unequal level, the newly born last row is
one and the ordered literal virtual block is the original unequal-link matrix. -/
theorem virtualHalfArray_unequal_block {n : ℕ} (j : ℕ) (hj : j+1 < n)
    (A : Matrix (VirtualSource (virtualHalfArrayBirth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (T : Matrix (VirtualSlot (virtualHalfArrayWidth n)) (VirtualSlot (virtualHalfArrayWidth n)) ℝ)
    (weight : ℝ → ℝ) (x : HalfArray n)
    (hT : ∀ i k,
      T ⟨(virtualHalfArrayUnequalPre j hj).castSucc,
        (finCongr (virtualHalfArray_unequal_widths j hj).1).symm i⟩
        ⟨(virtualHalfArrayUnequalPre j hj).succ,
          (finCongr (virtualHalfArray_unequal_widths j hj).2.1).symm k⟩ =
        weight (arrayEvenRow x j i) *
          (if arrayEvenRow x j i < arrayOddRow x (j+1) k then -1 else 0))
    (hA : ∀ i k, A ⟨(virtualHalfArrayUnequalPre j hj).succ,i⟩
      ⟨(virtualHalfArrayUnequalPre j hj).succ,k⟩ = 1) :
    (virtualLiteralPhysicalBlock (virtualHalfArray_balance_zero n)
      (virtualHalfArray_balance_step n) A T (virtualHalfArrayUnequalPre j hj).succ).submatrix
      (finCongr (virtualHalfArray_unequal_widths j hj).2.1).symm
      (finCongr (virtualHalfArray_unequal_widths j hj).2.1).symm =
      arrayWeightedUnequalMatrix weight (arrayEvenRow x j) (arrayOddRow x (j+1)) := by
  exact virtualLiteralPhysicalBlock_eq_unequalMatrix _ _ A T _
    (virtualHalfArray_unequal_widths j hj).2.2
    (virtualHalfArray_unequal_widths j hj).1 (virtualHalfArray_unequal_widths j hj).2.1
    weight (arrayEvenRow x j) (arrayOddRow x (j+1)) hT hA

/-- A source/test terminal matrix appears transposed because physical slots
are rows and source labels are columns in the full kernel augmentation. -/
theorem virtualLiteralTerminalBlock_eq_transpose {m : ℕ} {b w : Fin (m+1) → ℕ}
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    {q : ℕ} (e : VirtualSource b ≃ Fin q)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ) (F : Matrix (Fin q) (Fin q) ℝ)
    (hB : ∀ i j, B ⟨Fin.last m,terminal (e.symm i)⟩ (e.symm j) = F j i) :
    (virtualLiteralTerminalBlock terminal B).submatrix e.symm e.symm = F.transpose := by
  ext i j
  exact hB i j

/-- Terminal transposition has no effect on its determinant. -/
theorem virtualLiteralTerminalBlock_det_eq {m : ℕ} {b w : Fin (m+1) → ℕ}
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    {q : ℕ} (e : VirtualSource b ≃ Fin q)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ) (F : Matrix (Fin q) (Fin q) ℝ)
    (hB : ∀ i j, B ⟨Fin.last m,terminal (e.symm i)⟩ (e.symm j) = F j i) :
    (virtualLiteralTerminalBlock terminal B).det = F.det := by
  rw [← Matrix.det_submatrix_equiv_self e.symm,
    virtualLiteralTerminalBlock_eq_transpose terminal e B F hB,Matrix.det_transpose]

end MatrixBMDrift.AppendixB
