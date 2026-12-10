module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

/-!
# Variable-width virtual-source full-size determinant bridge

This is finite algebra for the virtual-source route in Appendix B of
arXiv:2107.05028v2. It makes no assertion about an array probability measure.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Sources are labelled by their birth level and their label within that birth. -/
abbrev VirtualSource {m : ℕ} (b : Fin (m+1) → ℕ) := Σ a, Fin (b a)

/-- Physical slots retain their actual, possibly varying, level widths. -/
abbrev VirtualSlot {m : ℕ} (w : Fin (m+1) → ℕ) := Σ a, Fin (w a)

/-- Row groups: births at their birth level; physical rows at the next level. -/
def virtualRowLevel {m : ℕ} {b w : Fin (m+1) → ℕ} :
    VirtualSource b ⊕ VirtualSlot w → Fin (m+2) :=
  Sum.elim (fun s => s.1.castSucc) (fun x => x.1.succ)

/-- Column groups: current physical slots, followed by all auxiliary sources. -/
def virtualColumnLevel {m : ℕ} {b w : Fin (m+1) → ℕ} :
    VirtualSource b ⊕ VirtualSlot w → Fin (m+2) :=
  Sum.elim (fun _ => Fin.last (m+1)) (fun x => x.1.castSucc)

/-- The literal Schur-complement augmentation for a variable-width chain. -/
def virtualAugmented {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ) :=
  Matrix.fromBlocks G A (-B) (-T)

/-- Diagonal block after a fixed row regrouping. Its rows consist of the
previous physical row and the births at this level; the last block is terminal. -/
def virtualGroupedDiagonal {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w)) (a : Fin (m+2)) :=
  ((virtualAugmented G A B T).submatrix e id).toSquareBlock virtualColumnLevel a

/-- Causality alone gives the regrouped block triangular form. No entries
above the adjacent virtual block diagonal need to be specified. -/
theorem virtualRegrouped_blockTriangular {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (hA : ∀ s x, x.1 < s.1 → A s x = 0)
    (hT : ∀ x y, y.1 ≤ x.1 → T x y = 0)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w))
    (he : ∀ x, virtualRowLevel (e x) = virtualColumnLevel x) :
    ((virtualAugmented G A B T).submatrix e id).BlockTriangular virtualColumnLevel := by
  intro x y hxy
  have hlev : virtualColumnLevel y < virtualRowLevel (e x) := by rw [he]; exact hxy
  change virtualAugmented G A B T (e x) y = 0
  generalize e x = r at hlev ⊢
  rcases r with s | u <;> rcases y with t | v
  · exact False.elim (not_lt_of_ge (Fin.le_last _) hlev)
  · exact hA s v (by simpa only [virtualRowLevel, virtualColumnLevel, Sum.elim_inl,
      Sum.elim_inr, Fin.castSucc_lt_castSucc_iff] using hlev)
  · exact False.elim (not_lt_of_ge (Fin.le_last _) hlev)
  · change -T u v = 0
    rw [hT u v (by
      simp only [virtualRowLevel, virtualColumnLevel, Sum.elim_inr,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlev
      exact Nat.lt_succ_iff.mp hlev), neg_zero]

/-- The full-size variable-width determinant, with the exact fixed regrouping
sign retained. Every diagonal block is a literal submatrix of the augmented
matrix. Birth/width balance is needed only to construct the regrouping. -/
theorem virtualFullSize_det_of_regrouping {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (hA : ∀ s x, x.1 < s.1 → A s x = 0)
    (hT : ∀ x y, y.1 ≤ x.1 → T x y = 0)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w))
    (he : ∀ x, virtualRowLevel (e x) = virtualColumnLevel x) :
    (B * G⁻¹ * A - T).det =
      (Equiv.Perm.sign e : ℝ) * (∏ a, (virtualGroupedDiagonal G A B T e a).det) / G.det := by
  have htri := virtualRegrouped_blockTriangular G A B T hA hT e he
  have hprod := htri.det_fintype
  have hperm : (virtualAugmented G A B T).det =
      (Equiv.Perm.sign e : ℝ) * ((virtualAugmented G A B T).submatrix e id).det := by
    have h := Matrix.det_permute e.symm ((virtualAugmented G A B T).submatrix e id)
    have hh : ((virtualAugmented G A B T).submatrix e id).submatrix e.symm id =
        virtualAugmented G A B T := by ext i j; simp
    rw [hh] at h
    simpa only [Equiv.Perm.sign_symm] using h
  have hschur : (virtualAugmented G A B T).det = G.det * (B * G⁻¹ * A - T).det := by
    let := Matrix.invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hG)
    rw [virtualAugmented, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv,
      Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
    congr 2
    exact add_comm _ _
  rw [hschur, hprod] at hperm
  apply (eq_div_iff hG).mpr
  simpa only [virtualGroupedDiagonal, mul_comm] using hperm

private theorem card_sigma_injective_fiber {k l : ℕ} (f : Fin k → ℕ)
    (g : Fin k → Fin l) (hg : Function.Injective g) (a : Fin k) :
    Fintype.card {x : (Σ j, Fin (f j)) // g x.1 = g a} = f a := by
  let E := (Equiv.subtypeEquivRight (fun x : (Σ j, Fin (f j)) => hg.eq_iff)).trans
    (Equiv.sigmaSubtype a)
  exact (Fintype.card_congr E).trans (Fintype.card_fin _)

private theorem card_sigma_empty_fiber {k l : ℕ} (f : Fin k → ℕ)
    (g : Fin k → Fin l) (a : Fin l) (h : ∀ j, g j ≠ a) :
    Fintype.card {x : (Σ j, Fin (f j)) // g x.1 = a} = 0 := by
  let : IsEmpty {x : (Σ j, Fin (f j)) // g x.1 = a} :=
    ⟨fun x => h x.val.1 x.property⟩
  exact Fintype.card_of_isEmpty

/-- Birth/width balance telescopes to the terminal number of sources. -/
theorem virtualSource_card_eq_terminal {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ) :
    Fintype.card (VirtualSource b) = w (Fin.last m) := by
  simp only [VirtualSource, Fintype.card_sigma, Fintype.card_fin]
  induction m with
  | zero => simpa using hzero.symm
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hres : ∑ a : Fin (m+1), b a.castSucc = w (Fin.last m).castSucc := by
      apply ih (fun a => b a.castSucc) (fun a => w a.castSucc) hzero
      intro a
      exact hstep a.castSucc
    rw [hres]
    exact (hstep (Fin.last m)).symm

/-- Each physical column group has as many rows as its previous physical
slots plus current births. The terminal row group has all surviving sources. -/
theorem virtualBalance_card_fibers {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (a : Fin (m+2)) :
    Fintype.card {x : VirtualSource b ⊕ VirtualSlot w // virtualColumnLevel x = a} =
      Fintype.card {x : VirtualSource b ⊕ VirtualSlot w // virtualRowLevel x = a} := by
  rw [Fintype.card_congr (Equiv.subtypeSum),
    Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum, Fintype.card_sum]
  induction a using Fin.lastCases with
  | last =>
    change Fintype.card {s : VirtualSource b // Fin.last (m+1) = Fin.last (m+1)} +
        Fintype.card {x : VirtualSlot w // x.1.castSucc = Fin.last (m+1)} =
      Fintype.card {s : VirtualSource b // s.1.castSucc = Fin.last (m+1)} +
        Fintype.card {x : VirtualSlot w // x.1.succ = (Fin.last m).succ}
    rw [card_sigma_empty_fiber w Fin.castSucc _ (fun j => Fin.castSucc_ne_last j),
      card_sigma_empty_fiber b Fin.castSucc _ (fun j => Fin.castSucc_ne_last j),
      card_sigma_injective_fiber w Fin.succ (Fin.succ_injective _)]
    simp only [Fintype.card_subtype_true, add_zero, zero_add]
    exact virtualSource_card_eq_terminal b w hzero hstep
  | cast a =>
    have hconst : Fintype.card {s : VirtualSource b // Fin.last (m+1) = a.castSucc} = 0 := by
      let : IsEmpty {s : VirtualSource b // Fin.last (m+1) = a.castSucc} :=
        ⟨fun x => (Fin.castSucc_ne_last a) x.property.symm⟩
      exact Fintype.card_of_isEmpty
    change Fintype.card {s : VirtualSource b // Fin.last (m+1) = a.castSucc} +
        Fintype.card {x : VirtualSlot w // x.1.castSucc = a.castSucc} =
      Fintype.card {s : VirtualSource b // s.1.castSucc = a.castSucc} +
        Fintype.card {x : VirtualSlot w // x.1.succ = a.castSucc}
    rw [hconst, card_sigma_injective_fiber w Fin.castSucc (Fin.castSucc_injective _),
      card_sigma_injective_fiber b Fin.castSucc (Fin.castSucc_injective _), zero_add]
    induction a using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero]
      rw [card_sigma_empty_fiber w Fin.succ _ (fun j => Fin.succ_ne_zero j), add_zero]
      exact hzero
    | succ a =>
      change w a.succ = b a.succ +
        Fintype.card {x : VirtualSlot w // x.1.succ = a.castSucc.succ}
      rw [card_sigma_injective_fiber w Fin.succ (Fin.succ_injective _)]
      exact (hstep a).trans (Nat.add_comm _ _)

/-- A fixed regrouping, determined only by the birth and width data. It
pairs equal finite row/column fibers and is independent of all matrix entries. -/
def virtualRegrouping {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ) :
    Equiv.Perm (VirtualSource b ⊕ VirtualSlot w) :=
  Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq
    (virtualBalance_card_fibers b w hzero hstep a))

/-- The fixed balance regrouping places every row in its required group. -/
theorem virtualRegrouping_level {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (x : VirtualSource b ⊕ VirtualSlot w) :
    virtualRowLevel (virtualRegrouping b w hzero hstep x) = virtualColumnLevel x :=
  Equiv.ofFiberEquiv_map _ _

/-- Variable-width full-size determinant under exactly the telescoping birth
balance and causal-zero hypotheses. The fixed finite regrouping sign is explicit;
all diagonal blocks remain literal matrices, including the virtual birth rows. -/
theorem virtualFullSize_det {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ) (hG : G.det ≠ 0)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (hA : ∀ s x, x.1 < s.1 → A s x = 0)
    (hT : ∀ x y, y.1 ≤ x.1 → T x y = 0) :
    (B * G⁻¹ * A - T).det =
      (Equiv.Perm.sign (virtualRegrouping b w hzero hstep) : ℝ) *
        (∏ a, (virtualGroupedDiagonal G A B T (virtualRegrouping b w hzero hstep) a).det) /
          G.det :=
  virtualFullSize_det_of_regrouping G hG A B T hA hT _
    (virtualRegrouping_level b w hzero hstep)

/-- A current-level diagonal entry coming from a virtual birth is literally
its injection entry from `A`; no propagated physical row replaces it. -/
theorem virtualGroupedDiagonal_birth_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w))
    (a : Fin (m+1)) (i j : Fin (w a)) (s : VirtualSource b)
    (hes : e (Sum.inr ⟨a,i⟩) = Sum.inl s) :
    virtualGroupedDiagonal G A B T e a.castSucc
        ⟨Sum.inr ⟨a,i⟩, rfl⟩ ⟨Sum.inr ⟨a,j⟩, rfl⟩ = A s ⟨a,j⟩ := by
  change virtualAugmented G A B T (e (Sum.inr ⟨a,i⟩)) (Sum.inr ⟨a,j⟩) = _
  rw [hes]
  rfl

/-- A physical row in a current-level diagonal block retains its minus
transition entry. Causal grouping places it at the immediately next level. -/
theorem virtualGroupedDiagonal_physical_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w))
    (a : Fin (m+1)) (i j : Fin (w a)) (u : VirtualSlot w)
    (heu : e (Sum.inr ⟨a,i⟩) = Sum.inr u) :
    virtualGroupedDiagonal G A B T e a.castSucc
        ⟨Sum.inr ⟨a,i⟩, rfl⟩ ⟨Sum.inr ⟨a,j⟩, rfl⟩ = -T u ⟨a,j⟩ := by
  change virtualAugmented G A B T (e (Sum.inr ⟨a,i⟩)) (Sum.inr ⟨a,j⟩) = _
  rw [heu]
  rfl

/-- The terminal diagonal block consists literally of minus terminal `B`
entries. The regrouping's fiber property forces these rows to the top level. -/
theorem virtualGroupedDiagonal_terminal_entry {m : ℕ} {b w : Fin (m+1) → ℕ}
    (G : Matrix (VirtualSource b) (VirtualSource b) ℝ)
    (A : Matrix (VirtualSource b) (VirtualSlot w) ℝ)
    (B : Matrix (VirtualSlot w) (VirtualSource b) ℝ)
    (T : Matrix (VirtualSlot w) (VirtualSlot w) ℝ)
    (e : Equiv.Perm (VirtualSource b ⊕ VirtualSlot w))
    (s t : VirtualSource b) (u : VirtualSlot w)
    (heu : e (Sum.inl s) = Sum.inr u) :
    virtualGroupedDiagonal G A B T e (Fin.last (m+1))
        ⟨Sum.inl s, rfl⟩ ⟨Sum.inl t, rfl⟩ = -B u t := by
  change virtualAugmented G A B T (e (Sum.inl s)) (Sum.inl t) = _
  rw [heu]
  rfl

/-- Row group preservation fixes the birth level and predecessor relation
of every physical diagonal block, independently of row-order conventions. -/
theorem virtualRegrouping_physical_levels {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (a : Fin (m+1)) (i : Fin (w a)) :
    (∀ s, virtualRegrouping b w hzero hstep (Sum.inr ⟨a,i⟩) = Sum.inl s → s.1 = a) ∧
    (∀ u, virtualRegrouping b w hzero hstep (Sum.inr ⟨a,i⟩) = Sum.inr u →
      u.1.succ = a.castSucc) := by
  have h := virtualRegrouping_level b w hzero hstep (Sum.inr ⟨a,i⟩)
  constructor
  · intro s hs
    rw [hs] at h
    exact (Fin.castSucc_injective _) h
  · intro u hu
    rw [hu] at h
    exact h

/-- Every terminal diagonal row is a physical row of the last level. -/
theorem virtualRegrouping_terminal_level {m : ℕ} (b w : Fin (m+1) → ℕ)
    (hzero : w 0 = b 0)
    (hstep : ∀ a : Fin m, w a.succ = w a.castSucc + b a.succ)
    (s : VirtualSource b) :
    ∃ i : Fin (w (Fin.last m)),
      virtualRegrouping b w hzero hstep (Sum.inl s) = Sum.inr ⟨Fin.last m,i⟩ := by
  have h := virtualRegrouping_level b w hzero hstep (Sum.inl s)
  generalize he : virtualRegrouping b w hzero hstep (Sum.inl s) = r at h
  rcases r with t | ⟨a,i⟩
  · exact False.elim ((Fin.castSucc_ne_last t.1) h)
  · have ha : a = Fin.last m := (Fin.succ_injective _) h
    subst a
    exact ⟨i,rfl⟩

end MatrixBMDrift.AppendixB
