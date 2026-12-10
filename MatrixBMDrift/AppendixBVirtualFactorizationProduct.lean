module

public import MatrixBMDrift.AppendixBVirtualFactorizationOrdered

/-! The full virtual kernel determinant equals a fixed nonzero scalar times
the product of the literal canonically ordered physical and terminal blocks. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

section Blocks
variable {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)

/-- The current fibre determinant is exactly its literal Fin-ordered block. -/
theorem virtualCanonicalBlock_det_physical (a : Fin (m+1)) :
    (virtualCanonicalBlock (virtualOrderedFiberRows b w hzero hstep terminal)
      (fun a => Equiv.refl (VirtualColumnFiber b w a)) G A B T a.castSucc).det =
      (virtualPhysicalBlock hzero hstep G A B T a).det := by
  rw [← Matrix.det_submatrix_equiv_self (virtualPhysicalColumnEquiv b w a)]
  congr 1
  ext i j
  simp [virtualCanonicalBlock,virtualOrderedFiberRows,virtualPhysicalBlock,
    virtualPhysicalColumnEquiv]

/-- The terminal fibre determinant is exactly its last-row/source-test block. -/
theorem virtualCanonicalBlock_det_terminal :
    (virtualCanonicalBlock (virtualOrderedFiberRows b w hzero hstep terminal)
      (fun a => Equiv.refl (VirtualColumnFiber b w a)) G A B T (Fin.last (m+1))).det =
      (virtualTerminalBlock terminal B).det := by
  rw [← Matrix.det_submatrix_equiv_self (virtualTerminalColumnEquiv b w)]
  congr 1
  ext i j
  simp [virtualCanonicalBlock,virtualOrderedFiberRows,virtualTerminalBlock,
    virtualTerminalColumnEquiv,virtualTerminalRowEquiv,virtualAugmented]

/-- The complete diagonal product is the product of the literal physical
blocks and the terminal determinant, with no hidden fibre determinants. -/
theorem virtualCanonicalBlock_product_eq :
    (∏ a, (virtualCanonicalBlock (virtualOrderedFiberRows b w hzero hstep terminal)
      (fun a => Equiv.refl (VirtualColumnFiber b w a)) G A B T a).det) =
      (∏ a, (virtualPhysicalBlock hzero hstep G A B T a).det) *
        (virtualTerminalBlock terminal B).det := by
  rw [Fin.prod_univ_castSucc]
  simp_rw [virtualCanonicalBlock_det_physical hzero hstep terminal G A B T]
  rw [virtualCanonicalBlock_det_terminal hzero hstep terminal G A B T]

end Blocks

/-- Full kernel determinant versus canonical block product. The multiplier
is fixed before A, B, T are chosen, so is independent of all array locations.
Rows of adjacent physical blocks are previous real rows then new birth rows;
columns are the current physical slots in their original Fin order. -/
theorem virtualFullSize_det_ordered {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀
      (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
      (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
      (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ),
      (∀ s x, x.1 < s.1 → A s x = 0) →
      (∀ x y, y.1 ≤ x.1 → T x y = 0) →
      (B * G⁻¹ * A - T).det = c *
        ((∏ a, (virtualPhysicalBlock hzero hstep G A B T a).det) *
          (virtualTerminalBlock terminal B).det) := by
  let row := virtualOrderedFiberRows b w hzero hstep terminal
  let col := fun a => Equiv.refl (VirtualColumnFiber b w a)
  refine ⟨(Equiv.Perm.sign (virtualCanonicalRegrouping row col) : ℝ) / G.det,
    virtualCanonicalMultiplier_ne_zero row col G hG,?_⟩
  intro A B T hA hT
  rw [virtualFullSize_det_canonical row col G hG A B T hA hT]
  rw [virtualCanonicalBlock_product_eq hzero hstep terminal G A B T]

end MatrixBMDrift.AppendixB
