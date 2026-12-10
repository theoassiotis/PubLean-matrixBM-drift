module

public import InfiniteDyson.CanonicalProducts
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Finite ordered reciprocal coordinates for Assiotis–Li Definitions 2.11 and 2.19,
and the finite multiset rearrangement in Proposition 2.22.
`finiteSortedCoordinates_prefix_add_bounds` proves the exact rank sandwich for
an antitone prefix with extra atoms bounded by d, and
`finiteSortedCoordinates_prefix_add_tendsto` gives its coordinatewise consequence.
Uses Mathlib `Multiset.sort`, `pairwise_sort`, `sort_eq` and `length_sort` at
pin `56a005855ea17e0b0958f73ec801ae140b0a1679` (Lean v4.35.0).
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology Classical

namespace InfiniteDyson

noncomputable section

/-- Decreasing rearrangement of a finite multiset, padded with zeros. -/
def finiteSortedCoordinates (s : Multiset ℝ) (j : ℕ) : ℝ :=
  (s.sort (fun x y : ℝ => y ≤ x)).getD j 0

/-- The finite rearrangement has no coordinates beyond the multiset's cardinality. -/
theorem finiteSortedCoordinates_eq_zero {s : Multiset ℝ} {j : ℕ} (hj : s.card ≤ j) :
    finiteSortedCoordinates s j = 0 := by
  unfold finiteSortedCoordinates
  exact List.getD_eq_default _ _ (by simpa using hj)

/-- Every coordinate inside the list is a member of the original multiset. -/
theorem finiteSortedCoordinates_mem {s : Multiset ℝ} {j : ℕ} (hj : j < s.card) :
    finiteSortedCoordinates s j ∈ s := by
  unfold finiteSortedCoordinates
  have hj' : j < (s.sort (fun x y : ℝ => y ≤ x)).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hj']
  exact (Multiset.mem_sort _).mp (List.getElem_mem hj')

theorem finiteSortedCoordinates_nonneg {s : Multiset ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x) (j : ℕ) : 0 ≤ finiteSortedCoordinates s j := by
  by_cases hj : j < s.card
  · exact hs _ (finiteSortedCoordinates_mem hj)
  · rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt hj)]

theorem finiteSortedCoordinates_antitone {s : Multiset ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x) : Antitone (finiteSortedCoordinates s) := by
  intro i j hij
  by_cases hj : j < s.card
  · have hi : i < s.card := lt_of_le_of_lt hij hj
    have hj' : j < (s.sort (fun x y : ℝ => y ≤ x)).length := by simpa using hj
    have hi' : i < (s.sort (fun x y : ℝ => y ≤ x)).length := by simpa using hi
    unfold finiteSortedCoordinates
    rw [List.getD_eq_get _ _ ⟨i, hi'⟩, List.getD_eq_get _ _ ⟨j, hj'⟩]
    exact (Multiset.pairwise_sort _ _).rel_get_of_le (show (⟨i, hi'⟩ : Fin _) ≤ ⟨j, hj'⟩ from hij)
  · rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt hj)]
    exact finiteSortedCoordinates_nonneg hs i

theorem finiteSortedCoordinates_summable_sq (s : Multiset ℝ) :
    Summable (fun j => finiteSortedCoordinates s j ^ 2) := by
  apply summable_of_ne_finset_zero (s := range s.card)
  intro j hj
  rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt (by simpa using hj))]
  simp

 
def ReciprocalTail.ofMultiset {b : ℝ} (hb : 0 < b) (s : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hcut : ∀ x ∈ s, x < b⁻¹) : ReciprocalTail b where
  value := finiteSortedCoordinates s
  nonneg := finiteSortedCoordinates_nonneg hs
  ordered := finiteSortedCoordinates_antitone hs
  belowCutoff := by
    by_cases h0 : 0 < s.card
    · exact hcut _ (finiteSortedCoordinates_mem h0)
    · rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt h0)]
      exact inv_pos.mpr hb
  squareSummable := finiteSortedCoordinates_summable_sq s

@[simp] theorem ReciprocalTail.ofMultiset_value {b : ℝ} (hb : 0 < b) (s : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hcut : ∀ x ∈ s, x < b⁻¹) (j : ℕ) :
    (ReciprocalTail.ofMultiset hb s hs hcut).value j = finiteSortedCoordinates s j := rfl

/-- Finite multisets produce eventually-zero reciprocal coordinates. -/
theorem ReciprocalTail.ofMultiset_eventually_zero {b : ℝ} (hb : 0 < b) (s : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hcut : ∀ x ∈ s, x < b⁻¹) :
    ∀ᶠ j in atTop, (ReciprocalTail.ofMultiset hb s hs hcut).value j = 0 := by
  filter_upwards [eventually_ge_atTop s.card] with j hj
  exact finiteSortedCoordinates_eq_zero hj

private theorem sum_range_getD {M : Type*} [AddCommMonoid M] (l : List ℝ) (f : ℝ → M) :
    (∑ j ∈ range l.length, f (l.getD j 0)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

private theorem prod_range_getD {M : Type*} [CommMonoid M] (l : List ℝ) (f : ℝ → M) :
    (∏ j ∈ range l.length, f (l.getD j 0)) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.prod_cons]
    rw [ih, mul_comm]

/-- Sorting preserves every finite sum, including multiplicities and zero entries. -/
theorem sum_finiteSortedCoordinates {M : Type*} [AddCommMonoid M]
    (s : Multiset ℝ) (f : ℝ → M) :
    (∑ j ∈ range s.card, f (finiteSortedCoordinates s j)) = (s.map f).sum := by
  let l := s.sort (fun x y : ℝ => y ≤ x)
  have hlen : l.length = s.card := by simp [l]
  rw [← hlen]
  change (∑ j ∈ range l.length, f (l.getD j 0)) = _
  rw [sum_range_getD]
  change ((l : Multiset ℝ).map f).sum = _
  dsimp only [l]
  rw [Multiset.sort_eq]

/-- Sorting preserves every finite product, including multiplicities and zero entries. -/
theorem prod_finiteSortedCoordinates {M : Type*} [CommMonoid M]
    (s : Multiset ℝ) (f : ℝ → M) :
    (∏ j ∈ range s.card, f (finiteSortedCoordinates s j)) = (s.map f).prod := by
  let l := s.sort (fun x y : ℝ => y ≤ x)
  have hlen : l.length = s.card := by simp [l]
  rw [← hlen]
  change (∏ j ∈ range l.length, f (l.getD j 0)) = _
  rw [prod_range_getD]
  change ((l : Multiset ℝ).map f).prod = _
  dsimp only [l]
  rw [Multiset.sort_eq]

/-- Every zero-preserving infinite sum of the padded coordinates is the original finite sum. -/
theorem tsum_finiteSortedCoordinates {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (s : Multiset ℝ) (f : ℝ → M) (hf : f 0 = 0) :
    (∑' j, f (finiteSortedCoordinates s j)) = (s.map f).sum := by
  rw [tsum_eq_sum (s := range s.card) (fun j hj => by
    rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt (by simpa using hj)), hf])]
  exact sum_finiteSortedCoordinates s f

/-- Every one-preserving infinite product of the padded coordinates is the original finite product. -/
theorem tprod_finiteSortedCoordinates {M : Type*} [CommMonoid M] [TopologicalSpace M]
    (s : Multiset ℝ) (f : ℝ → M) (hf : f 0 = 1) :
    (∏' j, f (finiteSortedCoordinates s j)) = (s.map f).prod := by
  rw [tprod_eq_prod (s := range s.card) (fun j hj => by
    rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt (by simpa using hj)), hf])]
  exact prod_finiteSortedCoordinates s f

/-- Exact square mass of the finite reciprocal tail. -/
theorem ReciprocalTail.ofMultiset_tsum_sq {b : ℝ} (hb : 0 < b) (s : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hcut : ∀ x ∈ s, x < b⁻¹) :
    (∑' j, (ReciprocalTail.ofMultiset hb s hs hcut).value j ^ 2) =
      (s.map (fun x => x ^ 2)).sum :=
  tsum_finiteSortedCoordinates s (fun x => x ^ 2) (by norm_num)

/-- Exact finite canonical product of a finite reciprocal tail. -/
theorem ReciprocalTail.ofMultiset_genusOneProduct {b : ℝ} (hb : 0 < b) (s : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hcut : ∀ x ∈ s, x < b⁻¹) (z : ℂ) :
    genusOneProduct (ReciprocalTail.ofMultiset hb s hs hcut).value z =
      (s.map (fun x : ℝ => genusFactor (z * (x : ℂ)))).prod := by
  exact tprod_finiteSortedCoordinates s (fun x : ℝ => genusFactor (z * (x : ℂ)))
    (by simp [genusFactor])

theorem card_filter_finiteSortedCoordinates (s : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    ((range s.card).filter (fun j => p (finiteSortedCoordinates s j))).card = (s.filter p).card := by
  calc
    _ = ∑ j ∈ range s.card, if p (finiteSortedCoordinates s j) then 1 else 0 := by
      simp
    _ = _ := by
      rw [sum_finiteSortedCoordinates s (fun x => if p x then (1 : ℕ) else 0)]
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons x s ih =>
        by_cases hx : p x <;> simp [hx, ih, add_comm]


theorem finiteSortedCoordinates_le_of_card_filter_le {s : Multiset ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x) {k : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hcount : (s.filter (fun x => r < x)).card ≤ k) : finiteSortedCoordinates s k ≤ r := by
  by_cases hk : k < s.card
  · by_contra hbad
    have hlt : r < finiteSortedCoordinates s k := lt_of_not_ge hbad
    have hsub : range (k + 1) ⊆ (range s.card).filter (fun j => r < finiteSortedCoordinates s j) := by
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans_lt hk),
        hlt.trans_le (finiteSortedCoordinates_antitone hs hjk)⟩
    have hc := Finset.card_le_card hsub
    rw [card_range, card_filter_finiteSortedCoordinates] at hc
    change k + 1 ≤ (s.filter (fun x => r < x)).card at hc
    omega
  · rw [finiteSortedCoordinates_eq_zero (Nat.le_of_not_gt hk)]
    exact hr

theorem le_finiteSortedCoordinates_of_card_filter_lt {s : Multiset ℝ}
    (hs : ∀ x ∈ s, 0 ≤ x) {k : ℕ} (_hk : k < s.card) {r : ℝ}
    (hcount : k < (s.filter (fun x => r ≤ x)).card) : r ≤ finiteSortedCoordinates s k := by
  by_contra hbad
  have hlt : finiteSortedCoordinates s k < r := lt_of_not_ge hbad
  have hsub : (range s.card).filter (fun j => r ≤ finiteSortedCoordinates s j) ⊆ range k := by
    intro j hj
    obtain ⟨hjcard, hjr⟩ := mem_filter.mp hj
    apply Finset.mem_range.mpr
    by_contra hjk
    have hkj : k ≤ j := Nat.le_of_not_gt hjk
    have hanti := finiteSortedCoordinates_antitone hs hkj
    linarith
  have hc := Finset.card_le_card hsub
  rw [card_range, card_filter_finiteSortedCoordinates] at hc
  change (s.filter (fun x => r ≤ x)).card ≤ k at hc
  omega

private theorem card_filter_prefix (n : ℕ) (u : ℕ → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (((Multiset.range n).map u).filter p).card = ((range n).filter (fun j => p (u j))).card := by
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

/-- Adding atoms bounded by d perturbs the kth retained coordinate by at most its max with d. -/
theorem finiteSortedCoordinates_prefix_add_bounds {u : ℕ → ℝ} (hu : Antitone u)
    (hu0 : ∀ j, 0 ≤ u j) {n k : ℕ} (hk : k < n) {e : Multiset ℝ} {d : ℝ}
    (_hd : 0 ≤ d) (he : ∀ x ∈ e, 0 ≤ x ∧ x ≤ d) :
    u k ≤ finiteSortedCoordinates ((Multiset.range n).map u + e) k ∧
      finiteSortedCoordinates ((Multiset.range n).map u + e) k ≤ max (u k) d := by
  let s := (Multiset.range n).map u + e
  have hs : ∀ x ∈ s, 0 ≤ x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hu0 j
    · exact (he x hx).1
  have hks : k < s.card := by simp only [s, Multiset.card_add, Multiset.card_map, Multiset.card_range]; omega
  constructor
  · apply le_finiteSortedCoordinates_of_card_filter_lt hs hks
    have hsub : range (k + 1) ⊆ (range n).filter (fun j => u k ≤ u j) := by
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans_lt hk), hu hjk⟩
    have hc := Finset.card_le_card hsub
    simp only [s, Multiset.filter_add, Multiset.card_add, card_filter_prefix]
    rw [card_range] at hc
    omega
  · apply finiteSortedCoordinates_le_of_card_filter_le hs (le_max_of_le_left (hu0 k))
    have hextra : e.filter (fun x => max (u k) d < x) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      exact not_lt.mpr ((he x hx).2.trans (le_max_right _ _))
    have hsub : (range n).filter (fun j => max (u k) d < u j) ⊆ range k := by
      intro j hj
      obtain ⟨_, hju⟩ := mem_filter.mp hj
      apply Finset.mem_range.mpr
      by_contra hbad
      have hkj : k ≤ j := Nat.le_of_not_gt hbad
      have hle := (hu hkj).trans (le_max_left (u k) d)
      linarith
    have hc := Finset.card_le_card hsub
    simpa only [s, Multiset.filter_add, hextra, add_zero, card_filter_prefix, card_range] using hc

/-- The finite rearrangements of longer prefixes plus uniformly vanishing extra atoms
converge in every fixed reciprocal coordinate, as used in Proposition 2.22. -/
theorem finiteSortedCoordinates_prefix_add_tendsto {u : ℕ → ℝ} (hu : Antitone u)
    (hu0 : ∀ j, 0 ≤ u j) {e : ℕ → Multiset ℝ} {d : ℕ → ℝ}
    (hd0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ n, ∀ x ∈ e n, 0 ≤ x ∧ x ≤ d n) (k : ℕ) :
    Tendsto (fun n => finiteSortedCoordinates ((Multiset.range n).map u + e n) k)
      atTop (𝓝 (u k)) := by
  have hb : ∀ᶠ n in atTop,
      u k ≤ finiteSortedCoordinates ((Multiset.range n).map u + e n) k ∧
        finiteSortedCoordinates ((Multiset.range n).map u + e n) k ≤ max (u k) (d n) := by
    filter_upwards [eventually_gt_atTop k] with n hn
    exact finiteSortedCoordinates_prefix_add_bounds hu hu0 hn (hd0 n) (he n)
  have hup : Tendsto (fun n => max (u k) (d n)) atTop (𝓝 (u k)) := by
    simpa only [max_eq_left (hu0 k)] using (tendsto_const_nhds.max hd :
      Tendsto (fun n => max (u k) (d n)) atTop (𝓝 (max (u k) 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end
end InfiniteDyson
