module

public import InfiniteDyson.InitialDriftAsymmetry
public import Mathlib.Order.Int.LeastGreatest

/-! The deterministic directed lower bounds used in (8.35). Blocks are
indexed by their left integer endpoint in the half-integer gap convention. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace InfiniteDyson

/-- Cumulative gap mass between two ordered labels. -/
def intervalGapMass (l : ℤ → ℝ) (a b : ℤ) : ℝ := ∑ i ∈ Finset.Ico a b, l i

theorem intervalGapMass_eq_primitive_sub (l : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    intervalGapMass l a b = gapPrimitive l b - gapPrimitive l a := by
  simpa only [intervalGapMass, realGaps_gapPrimitive] using
    sum_realGaps_Ico (gapPrimitive l) hab

private theorem exists_block_of_le {m : ℤ → ℤ} (hm : StrictMono m) {a r : ℤ} (har : m a ≤ r) :
    ∃ j : ℤ, a ≤ j ∧ m j ≤ r ∧ r < m (j + 1) := by
  have hlinear (z : ℤ) (hz : 0 ≤ z) : m 0 + z ≤ m z := by
    lift z to ℕ using hz
    induction z with
    | zero => simp
    | succ n ih =>
      have h := hm (show (n : ℤ) < ((n + 1 : ℕ) : ℤ) by exact_mod_cast Nat.lt_succ_self n)
      push_cast at h ⊢
      omega
  have hb : ∃ b : ℤ, ∀ z, m z ≤ r → z ≤ b := by
    use max 0 (r - m 0)
    intro z hz
    by_cases hz₀ : 0 ≤ z
    · exact le_max_of_le_right (by have := hlinear z hz₀; omega)
    · exact le_max_of_le_left (by omega)
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hb ⟨a, har⟩
  refine ⟨j, hmax a har, hj, lt_of_not_ge ?_⟩
  intro h
  have := hmax (j+1) h
  omega

private theorem complete_blocks_lower {m : ℤ → ℤ} {l : ℤ → ℝ} {δ : ℝ}
    (hm : StrictMono m)
    (hlower : ∀ j, δ * (m (j+1) - m j : ℤ) ≤ intervalGapMass l (m j) (m (j+1)))
    {b j : ℤ} (hbj : b ≤ j) :
    δ * (m j - m b : ℤ) ≤ intervalGapMass l (m b) (m j) := by
  have hl (n : ℕ) : δ * (m (b + n) - m b : ℤ) ≤ intervalGapMass l (m b) (m (b + n)) := by
    induction n with
    | zero => simp [intervalGapMass]
    | succ n ih =>
      let d : ℤ := b + n
      have hbd : m b ≤ m d := hm.monotone (by dsimp [d]; omega)
      have hds : m d ≤ m (d+1) := hm.monotone (by omega)
      rw [intervalGapMass_eq_primitive_sub l hbd] at ih
      have h := hlower d
      rw [intervalGapMass_eq_primitive_sub l hds] at h
      change δ * (m d - m b : ℤ) ≤ _ at ih
      have hnext : b + (↑(n+1) : ℤ) = d+1 := by push_cast; unfold d; omega
      rw [hnext, intervalGapMass_eq_primitive_sub l (hbd.trans hds)]
      push_cast at h ih ⊢
      linarith only [h, ih]
  have hj : j = b + ((j-b).toNat : ℤ) := by omega
  conv_lhs => rw [hj]
  conv_rhs => arg 3; rw [hj]
  exact hl (j-b).toNat

/-- A directed interval reaching the end of its first block has lower
density `δ/(1+R)` after discarding the final incomplete block. -/
theorem block_left_interval_lower {m : ℤ → ℤ} {l : ℤ → ℝ} {δ R : ℝ}
    (hm : StrictMono m) (hl : ∀ i, 0 ≤ l i) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hlower : ∀ j, δ * (m (j+1) - m j : ℤ) ≤ intervalGapMass l (m j) (m (j+1)))
    (hratio : ∀ j, (m (j+2) - m (j+1) : ℤ) ≤ R * (m (j+1) - m j : ℤ))
    {b r : ℤ} (hr : m (b+1) ≤ r) :
    (δ / (1+R)) * (r - m b : ℤ) ≤ intervalGapMass l (m b) r := by
  obtain ⟨j, hbj, hjr, hrj⟩ := exists_block_of_le hm hr
  have hmb : m b ≤ m j := hm.monotone (by omega)
  have hbprev : m b ≤ m (j-1) := hm.monotone (by omega)
  have hs := complete_blocks_lower hm hlower (show b ≤ j by omega)
  rw [intervalGapMass_eq_primitive_sub l hmb] at hs
  have hnonneg : 0 ≤ gapPrimitive l r - gapPrimitive l (m j) := by
    rw [← intervalGapMass_eq_primitive_sub l hjr]
    exact Finset.sum_nonneg fun i _ => hl i
  have hratio' := hratio (j-1)
  have he₁ : j - 1 + 1 = j := by omega
  have he₂ : j - 1 + 2 = j + 1 := by omega
  rw [he₂, he₁] at hratio'
  have hfrag : (r - m j : ℤ) ≤ R * (m j - m b : ℤ) := by
    push_cast at hratio' ⊢
    have hr' : (r : ℝ) ≤ m (j+1) := by exact_mod_cast hrj.le
    have hp' : (m b : ℝ) ≤ m (j-1) := by exact_mod_cast hbprev
    exact (sub_le_sub_right hr' _).trans (hratio'.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hp' _) hR))
  have htot : ((r - m b : ℤ) : ℝ) ≤ (1+R) * (m j - m b : ℤ) := by
    push_cast at hfrag ⊢
    linarith only [hfrag]
  rw [intervalGapMass_eq_primitive_sub l (hmb.trans hjr)]
  have hden : 0 < 1 + R := by positivity
  calc
    _ ≤ (δ / (1+R)) * ((1+R) * (m j - m b : ℤ)) :=
      mul_le_mul_of_nonneg_left htot (div_nonneg hδ hden.le)
    _ = δ * (m j - m b : ℤ) := by field_simp
    _ ≤ gapPrimitive l r - gapPrimitive l (m b) := by linarith only [hs, hnonneg]

/-- The one-sided selection in (8.35). The finite minimum of the tilted gap
primitive supplies one label that works for every right endpoint. -/
theorem exists_block_right_anchor {m : ℤ → ℤ} {l : ℤ → ℝ} {δ R c : ℝ}
    (hm : StrictMono m) (hl : ∀ i, 0 ≤ l i) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hlower : ∀ j, δ * (m (j+1) - m j : ℤ) ≤ intervalGapMass l (m j) (m (j+1)))
    (hratio : ∀ j, (m (j+2) - m (j+1) : ℤ) ≤ R * (m (j+1) - m j : ℤ))
    (hc : c ≤ δ / (1+R)) (b : ℤ) :
    ∃ i ∈ Finset.Ico (m b) (m (b+1)), ∀ r > i, c * (r-i : ℤ) ≤ intervalGapMass l i r := by
  let p (i : ℤ) := gapPrimitive l i - c * i
  have hB : m b ∈ Finset.Ico (m b) (m (b+1)) := Finset.mem_Ico.mpr ⟨le_rfl, hm (by omega)⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ p ⟨m b, hB⟩
  refine ⟨i, hi, fun r hr => ?_⟩
  have hirl : p i ≤ p r := by
    by_cases hrB : r < m (b+1)
    · exact hmin r (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1.trans hr.le, hrB⟩)
    · have hrB' := le_of_not_gt hrB
      refine (hmin _ hB).trans ?_
      have hmr : m b ≤ r := (hm.monotone (by omega)).trans hrB'
      have h := block_left_interval_lower hm hl hδ hR hlower hratio hrB'
      rw [intervalGapMass_eq_primitive_sub l hmr] at h
      have h' := (mul_le_mul_of_nonneg_right hc (by exact_mod_cast sub_nonneg.mpr hmr)).trans h
      unfold p
      push_cast at h'
      linarith only [h']
  rw [intervalGapMass_eq_primitive_sub l hr.le]
  dsimp [p] at hirl
  push_cast
  linarith only [hirl]

private theorem intervalGapMass_reflection (l : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    intervalGapMass (fun j => l (-j-1)) a b = intervalGapMass l (-b) (-a) := by
  let p (j : ℤ) := -gapPrimitive l (-j)
  have hp : realGaps p = (fun j => l (-j-1)) := by
    funext j
    have hh := congrFun (realGaps_gapPrimitive l) (-j-1)
    have he : -j - 1 + 1 = -j := by omega
    simp only [realGaps, he, p] at hh ⊢
    have he' : -(j+1) = -j-1 := by omega
    rw [he']
    linarith only [hh]
  rw [← hp, intervalGapMass, sum_realGaps_Ico p hab,
    intervalGapMass_eq_primitive_sub l (show -b ≤ -a by omega)]
  unfold p
  simp [sub_eq_add_neg, add_comm]

/-- The opposite directed selection follows by reflection of the integer
gap indices, so the right block endpoint belongs to the admissible set. -/
theorem exists_block_left_anchor {m : ℤ → ℤ} {l : ℤ → ℝ} {δ R c : ℝ}
    (hm : StrictMono m) (hl : ∀ i, 0 ≤ l i) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hlower : ∀ j, δ * (m (j+1) - m j : ℤ) ≤ intervalGapMass l (m j) (m (j+1)))
    (hratio : ∀ j, (m (j+1) - m j : ℤ) ≤ R * (m (j+2) - m (j+1) : ℤ))
    (hc : c ≤ δ / (1+R)) (b : ℤ) :
    ∃ i ∈ Finset.Ioc (m b) (m (b+1)), ∀ r < i, c * (i-r : ℤ) ≤ intervalGapMass l r i := by
  let m' (j : ℤ) := -m (-j)
  let l' (j : ℤ) := l (-j-1)
  have hm' : StrictMono m' := fun i j h => neg_lt_neg (hm (by omega))
  have hlower' (j : ℤ) : δ * (m' (j+1) - m' j : ℤ) ≤ intervalGapMass l' (m' j) (m' (j+1)) := by
    rw [intervalGapMass_reflection _ (hm' (show j < j+1 by omega)).le]
    have h := hlower (-(j+1))
    have he : -(j+1) + 1 = -j := by omega
    rw [he] at h
    simp only [m', neg_neg, neg_sub_neg] at *
    exact h
  have hratio' (j : ℤ) : (m' (j+2) - m' (j+1) : ℤ) ≤ R * (m' (j+1) - m' j : ℤ) := by
    have h := hratio (-(j+2))
    have he : -(j+2) + 1 = -(j+1) := by omega
    have he' : -(j+2) + 2 = -j := by omega
    rw [he, he'] at h
    simpa only [m', neg_sub_neg] using h
  obtain ⟨i, hi, hfirst⟩ := exists_block_right_anchor hm' (fun j => hl (-j-1)) hδ hR
    hlower' hratio' hc (-(b+1))
  have hb : -(b+1) + 1 = -b := by omega
  rw [hb, Finset.mem_Ico] at hi
  simp only [m', neg_neg] at hi
  refine ⟨-i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro r hr
  have h := hfirst (-r) (by omega)
  rw [intervalGapMass_reflection _ (show i ≤ -r by omega)] at h
  simp only [neg_neg] at h
  rw [show -r - i = -i - r by omega] at h
  exact h

end InfiniteDyson
