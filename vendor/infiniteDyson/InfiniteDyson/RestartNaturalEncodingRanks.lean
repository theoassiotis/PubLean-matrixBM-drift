module

public import InfiniteDyson.RestartOrderedRankRecovery
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-! Multiplicity-preserving ranks for locally finite ordered particle labels.
This is the ordering substrate for the natural encodings in §6 of
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace InfiniteDyson
noncomputable section

namespace LocallyFiniteRank
variable {α : Type*} [LinearOrder α]

def rank (hfin : ∀ a : α, (Iio a).Finite) (a : α) : ℕ :=
  (hfin a).toFinset.card

theorem strictMono_rank (hfin : ∀ a : α, (Iio a).Finite) : StrictMono (rank hfin) := by
  classical
  intro a b hab
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact (hfin b).mem_toFinset.mpr ((hfin a).mem_toFinset.mp hx |>.trans hab)
  · intro hh
    have hba := hh ((hfin b).mem_toFinset.mpr hab)
    exact lt_irrefl a ((hfin a).mem_toFinset.mp hba)

theorem exists_rank_of_lt (hfin : ∀ a : α, (Iio a).Finite) {a : α} {n : ℕ}
    (hn : n < rank hfin a) : ∃ b : α, rank hfin b = n := by
  classical
  let S := (hfin a).toFinset
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let i : Fin S.card := ⟨n, hn⟩
  let b : α := e i
  refine ⟨b, ?_⟩
  have hb : b < a := (hfin a).mem_toFinset.mp (e i).property
  have himage : (hfin b).toFinset = (Finset.Iio i).image (fun k => (e k : α)) := by
    ext x
    simp only [Set.Finite.mem_toFinset, mem_Iio, Finset.mem_image, Finset.mem_Iio]
    constructor
    · intro hx
      let xs : S := ⟨x, (hfin a).mem_toFinset.mpr (hx.trans hb)⟩
      refine ⟨e.symm xs, ?_, ?_⟩
      · apply e.lt_iff_lt.mp
        change (e (e.symm xs) : α) < (e i : α)
        simpa only [OrderIso.apply_symm_apply] using hx
      · exact congrArg Subtype.val (e.apply_symm_apply xs)
    · rintro ⟨k, hk, rfl⟩
      exact e.strictMono hk
  unfold rank
  rw [himage, Finset.card_image_of_injective _ (fun j k h => e.injective (Subtype.ext h)),
    Fin.card_Iio]

def value (hfin : ∀ a : α, (Iio a).Finite) (f : α → ℝ) (n : ℕ) : ℝ :=
  by
    classical
    exact if h : ∃ a, rank hfin a = n then f h.choose else 0

theorem value_rank (hfin : ∀ a : α, (Iio a).Finite) (f : α → ℝ) (a : α) :
    value hfin f (rank hfin a) = f a := by
  classical
  unfold value
  have h : ∃ c, rank hfin c = rank hfin a := ⟨a, rfl⟩
  rw [dite_eq_left h]
  exact congrArg f ((strictMono_rank hfin).injective h.choose_spec)

theorem value_nonneg (hfin : ∀ a : α, (Iio a).Finite) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (n : ℕ) : 0 ≤ value hfin f n := by
  classical
  unfold value
  split_ifs <;> simp_all

theorem antitone_value (hfin : ∀ a : α, (Iio a).Finite) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hanti : Antitone f) : Antitone (value hfin f) := by
  classical
  intro n m hnm
  by_cases hm : ∃ a, rank hfin a = m
  · obtain ⟨a, ha⟩ := hm
    have hn : ∃ a, rank hfin a = n := by
      rcases lt_or_eq_of_le (show n ≤ rank hfin a by omega) with h | h
      · exact exists_rank_of_lt hfin h
      · exact ⟨a, h.symm⟩
    obtain ⟨c, hc⟩ := hn
    rw [← ha, value_rank, ← hc, value_rank]
    exact hanti ((strictMono_rank hfin).le_iff_le.mp (by omega))
  · simp only [value, dite_eq_right hm]
    exact value_nonneg hfin hf n

theorem tsum_value (hfin : ∀ a : α, (Iio a).Finite) (f : α → ℝ)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (F : ℝ → M) (hF : F 0 = 0) :
    (∑' n, F (value hfin f n)) = ∑' a, F (f a) := by
  classical
  have hs : Function.support (fun n => F (value hfin f n)) ⊆ range (rank hfin) := by
    intro n hn
    by_contra hh
    have hnone : ¬∃ a, rank hfin a = n := hh
    simp only [Function.mem_support, ne_eq, value, dite_eq_right hnone, hF, not_true_eq_false] at hn
  have he := (strictMono_rank hfin).injective.tsum_eq hs
  simpa only [value_rank] using he.symm

end LocallyFiniteRank
end
end InfiniteDyson
