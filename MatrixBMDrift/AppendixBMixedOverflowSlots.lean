module
public import MatrixBMDrift.AppendixBMixedOverflowKernel
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Embedding.Basic

/-! # Finite mark-respecting slots and the no-slot overflow criterion -/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.AppendixB

/-- If every mark appears at most `n` times, each tuple index can be placed
injectively in a particle slot at its prescribed mark. -/
theorem exists_mark_preserving_slots_of_fiber_card_le
    {J I : Type*} [DecidableEq J] [Fintype I] [DecidableEq I] (mark : I → J) (n : ℕ)
    (hcard : ∀ a, (Finset.univ.filter (fun i => mark i = a)).card ≤ n) :
    ∃ e : I ↪ J × Fin n, ∀ i, (e i).1 = mark i := by
  classical
  have hc (a : J) : Fintype.card {i // mark i = a} ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_subtype,Fintype.card_fin] using hcard a
  let f : ∀ a : J, {i // mark i = a} ↪ Fin n := fun a =>
    (Function.Embedding.nonempty_of_card_le (hc a)).some
  let e : I ↪ J × Fin n := (Equiv.sigmaFiberEquiv mark).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl J) f).trans
      (Equiv.sigmaEquivProd J (Fin n)).toEmbedding)
  exact ⟨e,fun _ => rfl⟩

/-- Failure of a mark-respecting slot assignment is precisely the counting
obstruction needed by the causal determinant vanishing theorem. -/
theorem exists_mark_overflow_of_no_slots
    {J I : Type*} [DecidableEq J] [Fintype I] [DecidableEq I] (mark : I → J) (n : ℕ)
    (hnoslot : ¬ ∃ e : I ↪ J × Fin n, ∀ i, (e i).1 = mark i) :
    ∃ a, n < (Finset.univ.filter (fun i => mark i = a)).card := by
  classical
  by_contra! h
  exact hnoslot (exists_mark_preserving_slots_of_fiber_card_le mark n h)

/-- The literal conditioned extended-kernel determinant vanishes on every
mark pattern which admits no injective assignment to the grid's particle slots. -/
theorem det_conditionedExtendedKernel_eq_zero_of_no_slots
    {J : Type*} [LinearOrder J] {n k : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (mark : Fin k → J) (time : J → Time) (htime : Monotone time)
    (y : Fin k → ℝ)
    (hnoslot : ¬ ∃ e : Fin k ↪ J × Fin n, ∀ i, (e i).1 = mark i) :
    (Matrix.of fun i j => conditionedExtendedKernel D rate x
      (time (mark i)) (y i) (time (mark j)) (y j)).det = 0 := by
  obtain ⟨a,ha⟩ := exists_mark_overflow_of_no_slots mark n hnoslot
  exact det_conditionedExtendedKernel_eq_zero_of_mark_overflow D rate x mark time htime y a ha

end MatrixBMDrift.AppendixB
