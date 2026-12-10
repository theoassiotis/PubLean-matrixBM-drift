module

public import InfiniteDyson.TsaiPaddedLimitPositivityForce
public import InfiniteDyson.TsaiCommonBlockEvent

/-! Backward-cap transfer and directed anchors for Tsai Proposition 5.6.
The cap may be the supremum of the backward zero-start Bessel process.
No continuity or positivity of the limiting gap path is assumed. -/

@[expose] public section
open Set Filter
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The mean of interval infima loses at most the mean backward cap.
The backward bound itself bounds the infimum from below; continuity
of the infimum path is not used. -/
theorem tsai_prefixInf_gapAverage_lower
    {L : ℤ → Time → ℝ} {Q : ℤ → ℝ} {s T : Time} (hsT : s ≤ T)
    (hback : ∀ i t, t ∈ Icc s T → L i T - L i t ≤ Q i) (m : ℤ) :
    gapAverage (fun i => L i T) 1 m - gapAverage Q 1 m ≤
      gapAverage (fun i => gapPrefixInf (L i) s T) 1 m := by
  have hcoord (i : ℤ) : L i T - Q i ≤ gapPrefixInf (L i) s T := by
    apply le_csInf ((nonempty_Icc.mpr hsT).image (L i))
    rintro y ⟨t, ht, rfl⟩
    linarith [hback i t ht]
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hcoord i))
    (Nat.cast_nonneg _)

/-- Endpoint lower means and backward-cap upper means give the source
strictly positive lower mean for the compact-time infima. -/
theorem tsai_prefixInf_eventual_gapAverage_lower
    {L : ℤ → Time → ℝ} {Q : ℤ → ℝ} {s T : Time} (hsT : s ≤ T)
    (hback : ∀ i t, t ∈ Icc s T → L i T - L i t ≤ Q i)
    {ρ q : ℝ}
    (hendpoint : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ ≤ gapAverage (fun i => L i T) 1 m)
    (hcap : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      gapAverage Q 1 m ≤ q) :
    ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ-q ≤ gapAverage (fun i => gapPrefixInf (L i) s T) 1 m := by
  obtain ⟨M, hM⟩ := hendpoint
  obtain ⟨N, hN⟩ := hcap
  refine ⟨max M N, fun m hm hm0 => ?_⟩
  have he := hM m ((le_max_left _ _).trans hm) hm0
  have hc := hN m ((le_max_right _ _).trans hm) hm0
  have ht := tsai_prefixInf_gapAverage_lower hsT hback m
  linarith



theorem tsai_prefixInf_le_of_nonneg {L : Time → ℝ} (hL : ∀ t, 0 ≤ L t)
    {s T t : Time} (ht : t ∈ Icc s T) : gapPrefixInf L s T ≤ L t := by
  apply csInf_le ?_ (mem_image_of_mem L ht)
  exact ⟨0, by rintro y ⟨v, _, rfl⟩; exact hL v⟩

/-- The unsigned mean is the normalized interval mass for an arbitrary
real gap row, including rows with zero entries. -/
theorem gapAverage_one_eq_intervalGapMass (z : ℤ → ℝ) (m : ℤ) :
    gapAverage z 1 m = intervalGapMass z (min 0 m) (max 0 m) / |(m : ℝ)| := by
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, gapBlock_card]
  rfl

/-- Exact Lemma 4.4 directed-anchor conclusion from an eventual signed
mean bound. The anchor can be selected beyond any prescribed label. -/
theorem exists_tsai_right_anchor_of_eventual_gapAverage
    (z : ℤ → ℝ) {ρ c : ℝ} (hgap : c < ρ)
    (hmean : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ ≤ gapAverage z 1 m) (a : ℤ) :
    ∃ i : ℤ, a ≤ i ∧ ∀ r ≥ i,
      c * ((r-i : ℤ) : ℝ) ≤ intervalGapMass z i r := by
  obtain ⟨M, hM⟩ := hmean
  obtain ⟨N, hN⟩ := exists_int_ge ((gapPrimitive z a - c*(a:ℝ))/(ρ-c))
  apply exists_tsai_right_anchor_of_eventual_mass z c a
  refine ⟨max a (max ((M:ℤ)+1) N), le_max_left _ _, fun r hr => ?_⟩
  have har : a ≤ r := (le_max_left _ _).trans hr
  have hMr : (M:ℤ)+1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hNr : N ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by omega
  have hm : M ≤ r.natAbs := by omega
  have h := hM r hm hr0.ne'
  rw [gapAverage_one_eq_intervalGapMass, min_eq_left hr0.le, max_eq_right hr0.le,
    abs_of_pos (Int.cast_pos.mpr hr0)] at h
  have hmass := (le_div_iff₀ (Int.cast_pos.mpr hr0)).mp h
  rw [intervalGapMass_eq_primitive_sub z hr0.le, gapPrimitive_zero, sub_zero] at hmass
  have hcast : (N:ℝ) ≤ r := by exact_mod_cast hNr
  have htilt := (div_le_iff₀ (sub_pos.mpr hgap)).mp (hN.trans hcast)
  rw [intervalGapMass_eq_primitive_sub z har]
  push_cast
  nlinarith

/-- Left directed-anchor selection from the same two-sided mean premise. -/
theorem exists_tsai_left_anchor_of_eventual_gapAverage
    (z : ℤ → ℝ) {ρ c : ℝ} (hgap : c < ρ)
    (hmean : ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      ρ ≤ gapAverage z 1 m) (a : ℤ) :
    ∃ i : ℤ, i ≤ a ∧ ∀ r ≤ i,
      c * ((i-r : ℤ) : ℝ) ≤ intervalGapMass z r i := by
  obtain ⟨M, hM⟩ := hmean
  obtain ⟨N, hN⟩ := exists_int_le ((gapPrimitive z a - c*(a:ℝ))/(ρ-c))
  apply exists_tsai_left_anchor_of_eventual_mass z c a
  refine ⟨min a (min (-((M:ℤ)+1)) N), min_le_left _ _, fun r hr => ?_⟩
  have hra : r ≤ a := hr.trans (min_le_left _ _)
  have hrM : r ≤ -((M:ℤ)+1) := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrN : r ≤ N := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr0 : r < 0 := by omega
  have hm : M ≤ r.natAbs := by omega
  have h := hM r hm hr0.ne
  rw [gapAverage_one_eq_intervalGapMass, min_eq_right hr0.le, max_eq_left hr0.le,
    abs_of_neg (Int.cast_lt_zero.mpr hr0)] at h
  have hmass := (le_div_iff₀ (neg_pos.mpr (Int.cast_lt_zero.mpr hr0))).mp h
  rw [intervalGapMass_eq_primitive_sub z hr0.le, gapPrimitive_zero] at hmass
  have hcast : (r:ℝ) ≤ N := by exact_mod_cast hrN
  have htilt := (le_div_iff₀ (sub_pos.mpr hgap)).mp (hcast.trans hN)
  rw [intervalGapMass_eq_primitive_sub z hra]
  push_cast
  nlinarith

end
end InfiniteDyson
