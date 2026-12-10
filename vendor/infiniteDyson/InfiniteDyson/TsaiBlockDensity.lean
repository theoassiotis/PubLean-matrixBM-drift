module

public import InfiniteDyson.TsaiBlockGeometry

/-! Endpoint discrepancy, block density and the local length bound of
Assiotis–Li (8.31)–(8.35). -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace InfiniteDyson

private theorem tsaiBlockBoundary_abs_rpow_le {θ a : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hθa : θ*a = θ-1) (j : ℕ) :
    |(tsaiBlockBoundary θ k j : ℝ)|^a ≤ (k : ℝ)^(θ-1) * (j : ℝ)^(θ-1) := by
  rw [tsaiBlockBoundary_eq_floor_of_nonneg (show (0 : ℤ) ≤ j by omega)]
  let x := (k : ℝ)^θ * (j : ℝ)^θ
  have hx : 0 ≤ x := by unfold x; positivity
  change |(⌊x⌋ : ℝ)|^a ≤ _
  rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx)]
  calc
    _ ≤ x^a := Real.rpow_le_rpow (by exact_mod_cast Int.floor_nonneg.mpr hx) (Int.floor_le _) ha
    _ = _ := by
      dsimp [x]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), hθa]

private theorem tsaiBlockBoundary_pair_rpow_le {θ a : ℝ} {k : ℕ}
    (hθ : 1 < θ) (ha : 0 ≤ a) (hθa : θ*a = θ-1) (b : ℤ) :
    |(tsaiBlockBoundary θ k b : ℝ)|^a + |(tsaiBlockBoundary θ k (b+1) : ℝ)|^a ≤
      2 * (k : ℝ)^(θ-1) * ((tsaiGapBlockIndex b : ℝ)+1)^(θ-1) := by
  have hpos (j : ℕ) :
      |(tsaiBlockBoundary θ k j : ℝ)|^a + |(tsaiBlockBoundary θ k ((j : ℤ)+1) : ℝ)|^a ≤
        2 * (k : ℝ)^(θ-1) * ((j : ℝ)+1)^(θ-1) := by
    have h₀ := tsaiBlockBoundary_abs_rpow_le (k:=k) ha hθa j
    have h₁ := tsaiBlockBoundary_abs_rpow_le (k:=k) ha hθa (j+1)
    push_cast at h₁
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) j)
      (by linarith : (j : ℝ) ≤ (j : ℝ)+1) (by linarith : 0 ≤ θ-1))
      (show 0 ≤ (k : ℝ)^(θ-1) by positivity)
    linarith only [h₀, h₁, h]
  by_cases hb : 0 ≤ b
  · let j := b.toNat
    have hj : (j : ℤ) = b := Int.toNat_of_nonneg hb
    rw [tsaiGapBlockIndex, ite_eq_left hb]
    simpa only [hj] using hpos j
  · let j := (-b-1).toNat
    have hj : (j : ℤ) = -b-1 := by dsimp [j]; omega
    have h₀ : b = -((j : ℤ)+1) := by omega
    have h₁ : b+1 = -(j : ℤ) := by omega
    rw [tsaiGapBlockIndex, ite_eq_right hb]
    rw [h₁, tsaiBlockBoundary_neg hθ, Int.cast_neg, abs_neg]
    conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [h₀, tsaiBlockBoundary_neg hθ]
    simp only [Int.cast_neg, abs_neg]
    rw [add_comm]
    exact hpos j

/-- A uniform bound on the anchored density discrepancy gives the
`O(D/k)` uniform block error used for (8.33a). -/
theorem abs_tsaiGapBlock_mass_sub_le {θ a ρ D : ℝ} {k : ℕ} {l : ℤ → ℝ}
    (hθ : 1 < θ) (ha : 0 ≤ a) (hθa : θ*a = θ-1) (hk : 2 ≤ k) (hD : 0 ≤ D)
    (hdev : ∀ i : ℤ, |gapPrimitive l i - ρ * i| ≤ D * |(i : ℝ)|^a) (b : ℤ) :
    |intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) -
        ρ * (tsaiGapBlock θ k b).card| ≤
      (2 * (2 : ℝ)^θ * D / (k : ℝ)) * (tsaiGapBlock θ k b).card := by
  let u := tsaiBlockBoundary θ k b
  let v := tsaiBlockBoundary θ k (b+1)
  let n : ℝ := (tsaiGapBlock θ k b).card
  let z := ((tsaiGapBlockIndex b : ℝ)+1)^(θ-1)
  let K : ℝ := k
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (by omega : 0 < k)
  have huv : u ≤ v := tsaiBlockBoundary_strictMono hθ hk |>.monotone (by omega)
  have hn : n = (v : ℝ)-u := by rw [show n = ((v-u : ℤ) : ℝ) from tsaiGapBlock_card_real hθ hk b]; push_cast; rfl
  have hp : |(u : ℝ)|^a + |(v : ℝ)|^a ≤ 2*K^(θ-1)*z := tsaiBlockBoundary_pair_rpow_le hθ ha hθa b
  have hpoly : K^θ*z ≤ (2 : ℝ)^θ * n := (tsaiGapBlock_card_polynomial hθ hk b).1
  have hscale : K^θ = K^(θ-1) * K := by
    calc
      _ = K^(θ-1+1) := by rw [sub_add_cancel]
      _ = K^(θ-1)*K^(1:ℝ) := Real.rpow_add hK _ _
      _ = _ := by rw [Real.rpow_one]
  have hpoly' : K^(θ-1)*z ≤ ((2 : ℝ)^θ*n) / K := by
    apply (le_div_iff₀ hK).mpr
    rw [hscale] at hpoly
    simpa only [mul_right_comm] using hpoly
  change |intervalGapMass l u v - ρ*n| ≤ (2*(2 : ℝ)^θ*D/K)*n
  rw [intervalGapMass_eq_primitive_sub l huv, hn]
  have he : gapPrimitive l v - gapPrimitive l u - ρ * ((v : ℝ)-u) =
      (gapPrimitive l v - ρ*v) - (gapPrimitive l u - ρ*u) := by ring
  rw [he, ← hn]
  calc
    _ ≤ |gapPrimitive l v - ρ*v| + |gapPrimitive l u - ρ*u| := abs_sub _ _
    _ ≤ D*|(v : ℝ)|^a + D*|(u : ℝ)|^a := add_le_add (hdev _) (hdev _)
    _ = D*(|(u : ℝ)|^a + |(v : ℝ)|^a) := by ring
    _ ≤ D*(2*K^(θ-1)*z) := mul_le_mul_of_nonneg_left hp hD
    _ = (D*2)*(K^(θ-1)*z) := by ring
    _ ≤ (D*2)*(((2 : ℝ)^θ*n)/K) := mul_le_mul_of_nonneg_left hpoly' (by positivity)
    _ = _ := by ring



theorem tsaiGapBlock_lower_of_gapControls {κ ρ p D M : ℝ} {k : ℕ} {l : ℤ → ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hk : 2 ≤ k) (hD : 0 ≤ D)
    (hl : ∀ i, 0 < l i) (hgap : GapControls κ ρ p l D M) (b : ℤ) :
    let θ := 1/κ
    (ρ - 2 * (2 : ℝ)^θ * D/(k : ℝ)) * (tsaiGapBlock θ k b).card ≤
      intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) := by
  let θ := 1/κ
  have hθ : 1 < θ := (lt_div_iff₀ hκ).mpr (by simpa)
  have hθa : θ*(1-κ) = θ-1 := by unfold θ; field_simp
  have hd (i : ℤ) : |gapPrimitive l i - ρ*i| ≤ D * |(i : ℝ)|^(1-κ) := by
    by_cases hi : i = 0
    · rw [hi, gapPrimitive_zero]
      simp [Real.zero_rpow (by linarith : 1-κ ≠ 0)]
    · have hgap' : GapControls κ ρ p (realGaps (gapPrimitive l)) D M := by
        rwa [realGaps_gapPrimitive]
      have hl' : ∀ j, 0 < realGaps (gapPrimitive l) j := by simpa only [realGaps_gapPrimitive] using hl
      simpa only [gapPrimitive_zero, sub_zero] using hgap'.particle_deviation hl' hi
  have h := abs_tsaiGapBlock_mass_sub_le hθ (by linarith : 0 ≤ 1-κ) hθa hk hD hd b
  have hh := neg_le_of_abs_le h
  change (ρ - 2 * (2 : ℝ)^θ * D/(k : ℝ)) * (tsaiGapBlock θ k b).card ≤ _
  linarith only [hh]

private theorem tsaiBlockBoundary_ge_half_power {θ : ℝ} {k j : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) (hj : 1 ≤ j) :
    ((k : ℝ)*(j : ℝ))^θ/2 ≤ (tsaiBlockBoundary θ k (j : ℤ) : ℝ) := by
  rw [tsaiBlockBoundary, ite_eq_left (show (0 : ℤ) ≤ j by omega), Int.cast_natCast]
  let z : ℝ := (k : ℝ)*(j : ℝ)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hz : 2 ≤ z := hk'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hj')
  have hzθ : (2 : ℝ) ≤ z^θ := hz.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z) hθ.le)
  change z^θ/2 ≤ (⌊z^θ⌋ : ℝ)
  linarith only [Int.sub_one_lt_floor (z^θ), hzθ]

/-- A block touching the integer label `r` has size controlled by
`1 + |r|^(1-κ)`, including when `r` is at a physical endpoint. -/
theorem exists_tsaiGapBlock_card_le_of_endpoint {θ a : ℝ} {k : ℕ}
    (hθ : 1 < θ) (ha : 0 < a) (hθa : θ*a = θ-1) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ b r : ℤ,
      r ∈ Icc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) →
      ((tsaiGapBlock θ k b).card : ℝ) ≤ C*(1+|(r : ℝ)|^a) := by
  let L := (3/2 : ℝ)*(k : ℝ)^θ*θ
  let D := (2 : ℝ)^(θ-1)*(2 : ℝ)^a
  have hL : 0 < L := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    dsimp [L]; positivity
  have hD : 1 ≤ D := by
    have h₂ (u : ℝ) (hu : 0 ≤ u) : (1 : ℝ) ≤ (2 : ℝ)^u := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hu
    exact (h₂ _ (by linarith : 0 ≤ θ-1)).trans (le_mul_of_one_le_right (by positivity) (h₂ _ ha.le))
  refine ⟨L*D, mul_pos hL (zero_lt_one.trans_le hD), ?_⟩
  have hpositive (j : ℕ) (r : ℤ)
      (hr : tsaiBlockBoundary θ k (j : ℤ) ≤ r) :
      ((tsaiGapBlock θ k (j : ℤ)).card : ℝ) ≤ (L*D)*(1+|(r : ℝ)|^a) := by
    have hu : ((tsaiGapBlock θ k (j : ℤ)).card : ℝ) ≤ L*((j : ℝ)+1)^(θ-1) :=
      (tsaiGapBlock_card_positive_polynomial hθ hk j).2
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hu
      have ha' := Real.rpow_nonneg (abs_nonneg (r : ℝ)) a
      have hLD := le_mul_of_one_le_right hL.le hD
      have hpos := mul_pos hL (zero_lt_one.trans_le hD)
      exact hu.trans (hLD.trans (le_mul_of_one_le_right hpos.le (by linarith only [ha'])))
    have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj'
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hb := tsaiBlockBoundary_ge_half_power hθ hk hj'
    have hr' : (tsaiBlockBoundary θ k (j : ℤ) : ℝ) ≤ r := by exact_mod_cast hr
    have hjK : (j : ℝ)^θ ≤ ((k : ℝ)*(j : ℝ))^θ := Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hk') (by linarith)
    have hjr₂ : (j : ℝ)^θ ≤ 2*|(r : ℝ)| := by linarith only [hb, hr', hjK, le_abs_self (r : ℝ)]
    have hJ : (j : ℝ)^(θ-1) ≤ (2 : ℝ)^a * |(r : ℝ)|^a := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hjr₂ ha.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), hθa, Real.mul_rpow (by norm_num) (abs_nonneg _)] at hh
    have hS : ((j : ℝ)+1)^(θ-1) ≤ (2 : ℝ)^(θ-1)*(j : ℝ)^(θ-1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hSD : ((j : ℝ)+1)^(θ-1) ≤ D * |(r : ℝ)|^a := by
      unfold D
      rw [mul_assoc]
      exact hS.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
    calc
      _ ≤ L*(D*|(r : ℝ)|^a) := hu.trans (mul_le_mul_of_nonneg_left hSD hL.le)
      _ = (L*D)*|(r : ℝ)|^a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro b r hr
  by_cases hb : 0 ≤ b
  · lift b to ℕ using hb
    exact hpositive b r hr.1
  · let j := (-b-1).toNat
    have hj : (j : ℤ) = -b-1 := by dsimp [j]; omega
    have hre : tsaiBlockBoundary θ k (j : ℤ) ≤ -r := by
      have hh := neg_le_neg hr.2
      rwa [← tsaiBlockBoundary_neg hθ, show -(b+1) = (j : ℤ) by omega] at hh
    have h := hpositive j (-r) hre
    have hcard : (tsaiGapBlock θ k (j : ℤ)).card = (tsaiGapBlock θ k b).card := by
      rw [hj, tsaiGapBlock_card_reflect hθ hk]
    simpa only [hcard, Int.cast_neg, abs_neg] using h

end InfiniteDyson
