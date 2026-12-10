module

public import MatrixBMDrift.AppendixBVirtualFactorizationProduct

/-! Absorb the augmented matrix's fixed row minus signs into the constant.
The remaining factors use the literal positive transition and terminal entries,
with previous physical rows followed by newly born virtual rows. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- A fixed sign for each canonical physical row: real rows carry minus,
new source rows carry plus in the Schur-complement augmentation. -/
def virtualPhysicalRowSign {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (a : Fin (m+1)) (i : Fin (w a)) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => -1)
    (virtualPhysicalRowEquiv b w hzero hstep a i).val

/-- Literal canonical physical block: transitions on previous real rows,
birth injections on new rows, and current physical columns in Fin order. -/
def virtualLiteralPhysicalBlock {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (a : Fin (m+1)) :
    Matrix (Fin (w a)) (Fin (w a)) ℝ :=
  fun i j => Sum.elim (fun s => A s ⟨a,j⟩) (fun u => T u ⟨a,j⟩)
    (virtualPhysicalRowEquiv b w hzero hstep a i).val

/-- Literal terminal source/test block on the last physical row. -/
def virtualLiteralTerminalBlock {m : ℕ} {b w : Fin (m+1) → ℕ}
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ) :
    Matrix (VirtualSource b) (VirtualSource b) ℝ :=
  fun i j => B ⟨Fin.last m,terminal i⟩ j

 theorem virtualPhysicalRowSign_ne_zero {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (a : Fin (m+1)) (i : Fin (w a)) : virtualPhysicalRowSign hzero hstep a i ≠ 0 := by
  unfold virtualPhysicalRowSign
  cases (virtualPhysicalRowEquiv b w hzero hstep a i).val <;> norm_num

/-- Fixed row signs relate the augmented block to the literal paper block. -/
theorem virtualPhysicalBlock_det_literal {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) (a : Fin (m+1)) :
    (virtualPhysicalBlock hzero hstep G A B T a).det =
      (∏ i, virtualPhysicalRowSign hzero hstep a i) *
        (virtualLiteralPhysicalBlock hzero hstep A T a).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  unfold virtualPhysicalBlock virtualPhysicalRowSign virtualLiteralPhysicalBlock
  cases h : (virtualPhysicalRowEquiv b w hzero hstep a i).val <;>
    simp [virtualAugmented,h]

/-- The terminal minus sign is also independent of positions. -/
theorem virtualTerminalBlock_det_literal {m : ℕ} {b w : Fin (m+1) → ℕ}
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ) :
    (virtualTerminalBlock terminal B).det =
      (-1 : ℝ) ^ Fintype.card (VirtualSource b) * (virtualLiteralTerminalBlock terminal B).det := by
  exact Matrix.det_neg _

/-- Exact nonzero constant for the product of literal canonical blocks.
Its factors use only finite row orderings, source labels and G. -/
def virtualLiteralMultiplier {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) : ℝ :=
  ((Equiv.Perm.sign (virtualCanonicalRegrouping
    (virtualOrderedFiberRows b w hzero hstep terminal)
    (fun a => Equiv.refl (VirtualColumnFiber b w a))) : ℝ) / G.det) *
      (∏ a, ∏ i, virtualPhysicalRowSign hzero hstep a i) *
        (-1 : ℝ) ^ Fintype.card (VirtualSource b)

 theorem virtualLiteralMultiplier_ne_zero {m : ℕ} {b w : Fin (m+1) → ℕ}
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0) :
    virtualLiteralMultiplier hzero hstep terminal G ≠ 0 := by
  unfold virtualLiteralMultiplier
  apply mul_ne_zero
  · apply mul_ne_zero (virtualCanonicalMultiplier_ne_zero _ _ G hG)
    exact Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr
      fun i _ => virtualPhysicalRowSign_ne_zero hzero hstep a i
  · exact pow_ne_zero _ (by norm_num)

/-- Full kernel determinant equals the product of the literal canonical
birth/transition/terminal determinants up to one explicit fixed nonzero scalar.
The constant is independent of every entry of A, B and T. -/
theorem virtualFullSize_det_literal {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (terminal : VirtualSource b ≃ Fin (w (Fin.last m)))
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (hA : ∀ s x, x.1 < s.1 → A s x = 0)
    (hT : ∀ x y, y.1 ≤ x.1 → T x y = 0) :
    (B * G⁻¹ * A - T).det = virtualLiteralMultiplier hzero hstep terminal G *
      ((∏ a, (virtualLiteralPhysicalBlock hzero hstep A T a).det) *
        (virtualLiteralTerminalBlock terminal B).det) := by
  rw [virtualFullSize_det_canonical
    (virtualOrderedFiberRows b w hzero hstep terminal)
    (fun a => Equiv.refl (VirtualColumnFiber b w a)) G hG A B T hA hT]
  rw [virtualCanonicalBlock_product_eq hzero hstep terminal G A B T]
  simp_rw [virtualPhysicalBlock_det_literal hzero hstep G A B T]
  rw [virtualTerminalBlock_det_literal terminal B,Finset.prod_mul_distrib]
  unfold virtualLiteralMultiplier
  ring

/-- One nonzero multiplier works simultaneously for all matrix entries,
and hence for every location in any array-indexed family of such matrices. -/
theorem virtualFullSize_det_literal_constant {m : ℕ} (b w : Fin (m+1) → ℕ)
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
        ((∏ a, (virtualLiteralPhysicalBlock hzero hstep A T a).det) *
          (virtualLiteralTerminalBlock terminal B).det) := by
  refine ⟨virtualLiteralMultiplier hzero hstep terminal G,
    virtualLiteralMultiplier_ne_zero hzero hstep terminal G hG,?_⟩
  intro A B T hA hT
  exact virtualFullSize_det_literal b w hzero hstep terminal G hG A B T hA hT

end MatrixBMDrift.AppendixB
