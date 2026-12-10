module

public import MatrixBMDrift.AppendixBVirtualFullDet

/-! Full-size virtual-source determinant as a product of independently
ordered literal row and column blocks. The multiplier uses only the fixed
finite enumerations and the source Gram matrix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

abbrev VirtualRowFiber {m : ℕ} (b w : Fin (m+1) → ℕ) (a : Fin (m+2)) :=
  {x : VirtualSource b ⊕ VirtualSlot w // virtualRowLevel x = a}

abbrev VirtualColumnFiber {m : ℕ} (b w : Fin (m+1) → ℕ) (a : Fin (m+2)) :=
  {x : VirtualSource b ⊕ VirtualSlot w // virtualColumnLevel x = a}

/-- Literal blocks with independently chosen row and column enumerations. -/
def virtualCanonicalBlock {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*}
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (a : Fin (m+2)) :
    Matrix (C a) (C a) ℝ :=
  fun i j => virtualAugmented G A B T (row a i).val (col a j).val

/-- The permutation induced by the specified row and column enumerations,
independent of all matrix entries and physical array positions. -/
def virtualCanonicalRegrouping {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*}
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a) :
    Equiv.Perm (VirtualSource b ⊕ VirtualSlot w) :=
  Equiv.ofFiberEquiv (fun a => (col a).symm.trans (row a))

 theorem virtualCanonicalRegrouping_level {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*}
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (x : VirtualSource b ⊕ VirtualSlot w) :
    virtualRowLevel (virtualCanonicalRegrouping row col x) = virtualColumnLevel x :=
  Equiv.ofFiberEquiv_map _ _

 theorem virtualCanonicalRegrouping_apply {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*}
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (a : Fin (m+2)) (i : C a) :
    virtualCanonicalRegrouping row col (col a i).val = (row a i).val := by
  have h (x : VirtualColumnFiber b w a) :
      virtualCanonicalRegrouping row col x.val = (row a ((col a).symm x)).val := by
    rcases x with ⟨x,hx⟩
    subst a
    rfl
  simpa only [Equiv.symm_apply_apply] using h (col a i)

/-- Reindexing both block indices along the column enumeration removes the
abstract fibre carrier without introducing another determinant sign. -/
theorem virtualGroupedDiagonal_det_eq_canonical {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*} [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (a : Fin (m+2)) :
    (virtualGroupedDiagonal G A B T (virtualCanonicalRegrouping row col) a).det =
      (virtualCanonicalBlock row col G A B T a).det := by
  rw [← Matrix.det_submatrix_equiv_self (col a)]
  congr 1
  ext i j
  exact congrArg (fun r => virtualAugmented G A B T r (col a j).val)
    (virtualCanonicalRegrouping_apply row col a i)

/-- Explicit proportionality of the full kernel determinant and the literal
canonical blocks, for arbitrary fixed finite row and column orderings. -/
theorem virtualFullSize_det_canonical {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*} [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (hA : ∀ s x, x.1 < s.1 → A s x = 0)
    (hT : ∀ x y, y.1 ≤ x.1 → T x y = 0) :
    (B * G⁻¹ * A - T).det =
      ((Equiv.Perm.sign (virtualCanonicalRegrouping row col) : ℝ) / G.det) *
        ∏ a, (virtualCanonicalBlock row col G A B T a).det := by
  rw [virtualFullSize_det_of_regrouping G hG A B T hA hT _
    (virtualCanonicalRegrouping_level row col)]
  simp_rw [virtualGroupedDiagonal_det_eq_canonical row col]
  ring

/-- The location-independent multiplier cannot vanish. -/
theorem virtualCanonicalMultiplier_ne_zero {m : ℕ} {b w : Fin (m+1) → ℕ}
    {C : Fin (m+2) → Type*}
    (row : ∀ a, C a ≃ VirtualRowFiber b w a)
    (col : ∀ a, C a ≃ VirtualColumnFiber b w a)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0) :
    (Equiv.Perm.sign (virtualCanonicalRegrouping row col) : ℝ) / G.det ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (virtualCanonicalRegrouping row col)) with h | h <;>
    simp [h,hG]

end MatrixBMDrift.AppendixB
