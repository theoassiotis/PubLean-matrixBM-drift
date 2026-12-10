module

public import MatrixBMDrift.AppendixBVirtualFactorization

/-! Canonical fibre orderings: preceding physical rows first, then newly
born virtual rows; current physical columns retain their literal Fin order. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- Literal current physical column order. -/
def virtualPhysicalColumnEquiv {m : ℕ} (b w : Fin (m+1) → ℕ) (a : Fin (m+1)) :
    Fin (w a) ≃ VirtualColumnFiber b w a.castSucc :=
  Equiv.ofBijective (fun i => ⟨Sum.inr ⟨a,i⟩,rfl⟩) (by
    constructor
    · intro i j h
      simpa using h
    · rintro ⟨s | ⟨c,i⟩,hc⟩
      · exact False.elim ((Fin.castSucc_ne_last a) hc.symm)
      · have he : c = a := (Fin.castSucc_injective _) hc
        subst c
        exact ⟨i,rfl⟩)

/-- Literal terminal source/test column order. -/
def virtualTerminalColumnEquiv {m : ℕ} (b w : Fin (m+1) → ℕ) :
    VirtualSource b ≃ VirtualColumnFiber b w (Fin.last (m+1)) :=
  Equiv.ofBijective (fun s => ⟨Sum.inl s,rfl⟩) (by
    constructor
    · intro i j h
      simpa using h
    · rintro ⟨s | ⟨c,i⟩,hc⟩
      · exact ⟨s,rfl⟩
      · exact False.elim ((Fin.castSucc_ne_last c) hc))

/-- The first block contains just its newly born source rows. -/
def virtualInitialRowEquiv {m : ℕ} (b w : Fin (m+1) → ℕ) :
    Fin (b 0) ≃ VirtualRowFiber b w (0 : Fin (m+2)) :=
  Equiv.ofBijective (fun i => ⟨Sum.inl ⟨0,i⟩,rfl⟩) (by
    constructor
    · intro i j h
      simpa using h
    · rintro ⟨⟨c,i⟩ | ⟨c,i⟩,hc⟩
      · have he : c = 0 := (Fin.castSucc_injective _) hc
        subst c
        exact ⟨i,rfl⟩
      · exact False.elim ((Fin.succ_ne_zero c) hc))

/-- A successor block's row carrier lists the previous real row first,
followed by the births at the current level. -/
def virtualSuccessorRowEquiv {m : ℕ} (b w : Fin (m+1) → ℕ) (a : Fin m) :
    (Fin (w a.castSucc) ⊕ Fin (b a.succ)) ≃ VirtualRowFiber b w a.succ.castSucc :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨Sum.inr ⟨a.castSucc,i⟩,rfl⟩)
      (fun i => ⟨Sum.inl ⟨a.succ,i⟩,rfl⟩)) (by
    constructor
    · intro i j h
      cases i <;> cases j <;> simpa using h
    · rintro ⟨⟨c,i⟩ | ⟨c,i⟩,hc⟩
      · have he : c = a.succ := (Fin.castSucc_injective _) hc
        subst c
        exact ⟨Sum.inr i,rfl⟩
      · have he : c = a.castSucc := (Fin.succ_injective _) hc
        subst c
        exact ⟨Sum.inl i,rfl⟩)

/-- Terminal rows are precisely the last physical row. -/
def virtualTerminalRowEquiv {m : ℕ} (b w : Fin (m+1) → ℕ) :
    Fin (w (Fin.last m)) ≃ VirtualRowFiber b w (Fin.last (m+1)) :=
  Equiv.ofBijective (fun i => ⟨Sum.inr ⟨Fin.last m,i⟩,rfl⟩) (by
    constructor
    · intro i j h
      simpa using h
    · rintro ⟨⟨c,i⟩ | ⟨c,i⟩,hc⟩
      · exact False.elim ((Fin.castSucc_ne_last c) hc)
      · have he : c = Fin.last m := (Fin.succ_injective _) hc
        subst c
        exact ⟨i,rfl⟩)

/-- The Fin order splits into the preceding physical row followed by births. -/
def virtualPhysicalRowEquiv {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ) :
    ∀ a : Fin (m+1), Fin (w a) ≃ VirtualRowFiber b w a.castSucc :=
  Fin.cases ((finCongr hzero).trans (virtualInitialRowEquiv b w))
    (fun a => ((finCongr (hstep a)).trans finSumFinEquiv.symm).trans
      (virtualSuccessorRowEquiv b w a))

/-- Current block: previous real rows first, then newly born source rows;
columns are the literal current physical Fin slots. -/
def virtualPhysicalBlock {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (a : Fin (m+1)) :
    Matrix (Fin (w a)) (Fin (w a)) ℝ :=
  fun i j => virtualAugmented G A B T
    (virtualPhysicalRowEquiv b w hzero hstep a i).val (Sum.inr ⟨a,j⟩)

/-- Terminal block: the last physical row in the chosen source/test order. -/
def virtualTerminalBlock {m : ℕ} {b w : Fin (m+1) → ℕ}
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ) :
    Matrix (VirtualSource b) (VirtualSource b) ℝ :=
  fun i j => -B ⟨Fin.last m,terminal i⟩ j

/-- Canonical fibre row ordering induced by the physical Fin order and the
chosen terminal enumeration. -/
def virtualOrderedFiberRows {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m))) :
    ∀ a, VirtualColumnFiber b w a ≃ VirtualRowFiber b w a := by
  intro a
  induction a using Fin.lastCases with
  | last =>
      exact (virtualTerminalColumnEquiv b w).symm.trans
        (terminal.trans (virtualTerminalRowEquiv b w))
  | cast a =>
      exact (virtualPhysicalColumnEquiv b w a).symm.trans
        (virtualPhysicalRowEquiv b w hzero hstep a)

/-- Initial rows are literal birth injection rows. -/
theorem virtualPhysicalBlock_initial_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (i j : Fin (w 0)) :
    virtualPhysicalBlock hzero hstep G A B T 0 i j =
      A ⟨0,finCongr hzero i⟩ ⟨0,j⟩ := by
  rfl

/-- First successor rows retain the literal minus transition entries. -/
theorem virtualPhysicalBlock_previous_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (a : Fin m) (i : Fin (w a.castSucc)) (j : Fin (w a.succ)) :
    virtualPhysicalBlock hzero hstep G A B T a.succ
      ((finCongr (hstep a)).symm (Fin.castAdd (b a.succ) i)) j =
      -T ⟨a.castSucc,i⟩ ⟨a.succ,j⟩ := by
  simp [virtualPhysicalBlock,virtualPhysicalRowEquiv,Equiv.trans_apply,
    virtualSuccessorRowEquiv,virtualAugmented]

/-- New birth rows follow the preceding real rows and retain their injection entries. -/
theorem virtualPhysicalBlock_birth_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (a : Fin m) (i : Fin (b a.succ)) (j : Fin (w a.succ)) :
    virtualPhysicalBlock hzero hstep G A B T a.succ
      ((finCongr (hstep a)).symm (Fin.natAdd (w a.castSucc) i)) j =
      A ⟨a.succ,i⟩ ⟨a.succ,j⟩ := by
  simp [virtualPhysicalBlock,virtualPhysicalRowEquiv,Equiv.trans_apply,
    virtualSuccessorRowEquiv,virtualAugmented]

end MatrixBMDrift.AppendixB
