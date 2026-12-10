module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic

/-! # Vanishing of extended-kernel determinants with an overfull mark -/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- A square matrix vanishes when a set of columns is supported on fewer rows.
This is the finite support form of the determinant's rank obstruction. -/
theorem det_eq_zero_of_column_support_card_lt {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (M : Matrix I I R) (rows cols : Finset I)
    (hcard : rows.card < cols.card)
    (hsupport : ∀ i j, i ∉ rows → j ∈ cols → M i j = 0) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hbad : ∃ j ∈ cols, σ j ∉ rows := by
    by_contra! h
    have hsub : cols.image σ ⊆ rows := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact h j hj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective cols σ.injective] at hle
    omega
  obtain ⟨j,hj,hσ⟩ := hbad
  have hz : (∏ i, M (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hsupport _ _ hσ hj)
  rw [hz,smul_zero]

/-- At a fixed mark only the correction columns already active in the
prefix can contribute to the determinant. -/
theorem det_mul_sub_causal_eq_zero_of_active_overflow
    {J I Q R : Type*} [LinearOrder J] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q] [CommRing R]
    (mark : I → J) (L : Matrix I Q R) (U : Matrix Q I R) (T : Matrix I I R)
    (hT : ∀ i j, ¬ mark i < mark j → T i j = 0)
    (a : J) (active : Finset Q)
    (hU : ∀ i j, i ∉ active → mark j ≤ a → U i j = 0)
    (hover : active.card < (Finset.univ.filter (fun i => mark i = a)).card) :
    (L*U-T).det = 0 := by
  classical
  let lower : Finset I := Finset.univ.filter (fun i => mark i < a)
  let equal : Finset I := Finset.univ.filter (fun i => mark i = a)
  let upto : Finset I := Finset.univ.filter (fun i => mark i ≤ a)
  let rows : Finset (Q ⊕ I) := active.disjSum lower
  let cols : Finset (Q ⊕ I) := (∅ : Finset Q).disjSum upto
  have hsplit : upto = lower ∪ equal := by
    ext i
    simp [upto,lower,equal,le_iff_lt_or_eq]
  have hdisj : Disjoint lower equal := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    have hlt : mark i < a := (Finset.mem_filter.mp hi).2
    have heq : mark i = a := (Finset.mem_filter.mp he).2
    exact (ne_of_lt hlt) heq
  have hcard : rows.card < cols.card := by
    simp only [rows,cols,Finset.card_disjSum,Finset.card_empty,zero_add]
    rw [hsplit,Finset.card_union_of_disjoint hdisj]
    dsimp [equal] at *
    omega
  let M : Matrix (Q ⊕ I) (Q ⊕ I) R := Matrix.fromBlocks 1 U (-L) (-T)
  have hzero : M.det = 0 := by
    apply det_eq_zero_of_column_support_card_lt M rows cols hcard
    intro i j hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [cols] at hj
      | inr j =>
        have hi' : i ∉ active := by simpa [rows] using hi
        have hj' : mark j ≤ a := by simpa [cols,upto] using hj
        exact hU i j hi' hj'
    | inr i =>
      cases j with
      | inl j => simp [cols] at hj
      | inr j =>
        have hi' : ¬ mark i < a := by simpa [rows,lower] using hi
        have hj' : mark j ≤ a := by simpa [cols,upto] using hj
        have hnot : ¬ mark i < mark j := not_lt_of_ge (hj'.trans (le_of_not_gt hi'))
        change -T i j = 0
        rw [hT i j hnot,neg_zero]
  have hdet : M.det = (L*U-T).det := by
    change (Matrix.fromBlocks (1 : Matrix Q Q R) U (-L) (-T)).det = _
    rw [Matrix.det_fromBlocks_one₁₁,Matrix.neg_mul,sub_neg_eq_add]
    congr 1
    abel
  exact hdet ▸ hzero

/-- A finite-rank correction to a strictly causal matrix cannot have a
nonzero determinant when one mark occurs more often than the correction rank.
There are no distinct-point or invertibility hypotheses. -/
theorem det_mul_sub_causal_eq_zero_of_overflow
    {J I Q R : Type*} [LinearOrder J] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q] [CommRing R]
    (mark : I → J) (L : Matrix I Q R) (U : Matrix Q I R) (T : Matrix I I R)
    (hT : ∀ i j, ¬ mark i < mark j → T i j = 0)
    (a : J) (hover : Fintype.card Q < (Finset.univ.filter (fun i => mark i = a)).card) :
    (L*U-T).det = 0 :=
  det_mul_sub_causal_eq_zero_of_active_overflow mark L U T hT a Finset.univ
    (fun i _ hi _ => (hi (Finset.mem_univ i)).elim)
    (by simpa only [Finset.card_univ] using hover)

/-- The labelled `Fin k` form used for mixed factorial-correlation tuples. -/
theorem det_causal_kernel_eq_zero_of_mark_overflow
    {J R : Type*} [LinearOrder J] [CommRing R] {n k : ℕ}
    (mark : Fin k → J) (L : Matrix (Fin k) (Fin n) R)
    (U : Matrix (Fin n) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (hT : ∀ i j, ¬ mark i < mark j → T i j = 0)
    (a : J) (hover : n < (Finset.univ.filter (fun i => mark i = a)).card) :
    (Matrix.of fun i j => (∑ l : Fin n, L i l*U l j)-T i j).det = 0 := by
  exact det_mul_sub_causal_eq_zero_of_overflow mark L U T hT a (by simpa using hover)

end MatrixBMDrift.AppendixB
