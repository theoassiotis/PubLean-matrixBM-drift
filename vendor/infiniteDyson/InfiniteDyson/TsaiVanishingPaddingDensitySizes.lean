module

public import InfiniteDyson.TsaiVanishingPaddingDensityAnchors
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Block-size estimates used uniformly in all padded systems in
Tsai, arXiv:1405.6692v3, Proposition 6.2, (6.15)–(6.25). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- A logarithmic interaction estimate is arbitrarily small per gap in
a sufficiently long block, uniformly over bounded mean exterior spans. -/
theorem exists_summedGapLower_log_threshold {C a ε : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ Z : ℝ, 0 ≤ Z → Z ≤ C*n →
      a⁻¹*(1+Real.log (1+Z/a)) ≤ ε*n := by
  let K := 1+Real.log (1+C/a)
  have htlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htconst : Tendsto (fun n : ℕ => K/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  have ht : Tendsto (fun n : ℕ => a⁻¹*(K/(n : ℝ)+Real.log (n : ℝ)/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (htconst.add htlog).const_mul a⁻¹
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_le_const hε)
  refine ⟨max N 1, by omega, ?_⟩
  intro n hn Z hZ hZn
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnpos : 0 < (n : ℝ) := by positivity
  have hscale : 1+Z/a ≤ (1+C/a)*(n : ℝ) := by
    have h₀ := div_le_div_of_nonneg_right hZn ha.le
    rw [mul_div_right_comm] at h₀
    nlinarith
  have hlog := Real.log_le_log (show 0 < 1+Z/a by positivity) hscale
  rw [Real.log_mul (by positivity : 1+C/a ≠ 0) hnpos.ne'] at hlog
  have htop := hN n ((le_max_left _ _).trans hn)
  rw [← add_div, ← mul_div_assoc] at htop
  have h₀ : a⁻¹*(K+Real.log (n : ℝ)) ≤ ε*n := (div_le_iff₀ hnpos).mp htop
  apply le_trans _ h₀
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
  dsimp [K]
  linarith

/-- For fixed positive scale, blocks at large label distance have
arbitrarily large cardinality. -/
theorem exists_tsaiGapBlock_card_le_at_large_label {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) (n₀ : ℕ) :
    ∃ b₀ : ℕ, ∀ b : ℤ, b₀ ≤ b.natAbs → n₀ ≤ (tsaiGapBlock θ k b).card := by
  have hpow : Tendsto (fun t : ℝ => t^(θ-1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hpow.eventually_ge_atTop (((2 : ℝ)^θ * n₀)/(k : ℝ)^θ))
  obtain ⟨M, hM⟩ := exists_nat_gt R
  refine ⟨M+1, ?_⟩
  intro b hb
  have hj : (M : ℝ) ≤ (tsaiGapBlockIndex b : ℝ)+1 := by
    have he : b.natAbs ≤ tsaiGapBlockIndex b + 1 := by
      unfold tsaiGapBlockIndex
      split_ifs <;> omega
    exact_mod_cast (show M ≤ tsaiGapBlockIndex b+1 by omega)
  have hJ := hR _ (hM.le.trans hj)
  have hpoly := (tsaiGapBlock_card_polynomial hθ hk b).1
  have hpart := (div_le_iff₀ (Real.rpow_pos_of_pos hkpos θ)).mp hJ
  have hn : (2 : ℝ)^θ * (n₀ : ℝ) ≤ (2 : ℝ)^θ * (tsaiGapBlock θ k b).card := by
    nlinarith only [hpart, hpoly]
  exact_mod_cast (le_of_mul_le_mul_left hn (by positivity : 0 < (2 : ℝ)^θ))

/-- A sufficiently large scale makes all block cardinalities exceed any
fixed threshold. -/
theorem exists_tsaiGapBlock_uniform_card_threshold {θ : ℝ} (hθ : 1 < θ) (n₀ : ℕ) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℤ, n₀ ≤ (tsaiGapBlock θ k b).card := by
  have hpow : Tendsto (fun x : ℝ => x^θ) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop ((2 : ℝ)^θ*n₀))
  obtain ⟨M, hM⟩ := exists_nat_gt R
  refine ⟨max M 2, le_max_right _ _, ?_⟩
  intro k hk b
  have hk₂ : 2 ≤ k := (le_max_right _ _).trans hk
  have hkM : (M : ℝ) ≤ k := by exact_mod_cast (le_max_left M 2).trans hk
  have hkpow := hR (k : ℝ) (hM.le.trans hkM)
  have hJ : 1 ≤ ((tsaiGapBlockIndex b : ℝ)+1)^(θ-1) := by
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (tsaiGapBlockIndex b)])
      (by linarith)
  have hpoly := (tsaiGapBlock_card_polynomial hθ hk₂ b).1
  have hmin := le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) k) θ) hJ
  have h : (2 : ℝ)^θ * (n₀ : ℝ) ≤ (2 : ℝ)^θ * (tsaiGapBlock θ k b).card :=
    hkpow.trans (hmin.trans hpoly)
  exact_mod_cast (le_of_mul_le_mul_left h (by positivity : 0 < (2 : ℝ)^θ))

/-- Every block within distance two of the target has cardinality at
most the square of the adjacent-block ratio times the target cardinality. -/
theorem tsaiGapBlock_card_two_neighbor_le {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) {j b : ℤ} (hj : j ∈ Set.Icc (b-2) (b+2)) :
    ((tsaiGapBlock θ k j).card : ℝ) ≤ ((2 : ℝ)^(θ+2))^2 * (tsaiGapBlock θ k b).card := by
  let R := (2 : ℝ)^(θ+2)
  let H := fun b : ℤ => ((tsaiGapBlock θ k b).card : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by linarith)
  have hR0 : 0 ≤ R := by linarith
  have hR1 : R ≤ R^2 := by nlinarith only [hR, sq_nonneg (R-1)]
  have hpos (i : ℤ) : 0 ≤ H i := Nat.cast_nonneg _
  have hr (i : ℤ) : H (i+1) ≤ R*H i := (tsaiGapBlock_card_adjacent hθ hk i).1
  have hl (i : ℤ) : H i ≤ R*H (i+1) := (tsaiGapBlock_card_adjacent hθ hk i).2
  change H j ≤ R^2*H b
  have he : j = b-2 ∨ j = b-1 ∨ j = b ∨ j = b+1 ∨ j = b+2 := by
    have h := hj.1
    have h' := hj.2
    omega
  rcases he with rfl | rfl | rfl | rfl | rfl
  · have h₁ := hl (b-2)
    have h₂ := hl (b-1)
    rw [show b-2+1 = b-1 by omega] at h₁
    rw [show b-1+1 = b by omega] at h₂
    exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hR0).trans_eq (by ring))
  · have h₁ := hl (b-1)
    rw [show b-1+1 = b by omega] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hR1 (hpos b))
  · exact le_mul_of_one_le_left (hpos _) (by linarith)
  · exact (hr b).trans (mul_le_mul_of_nonneg_right hR1 (hpos b))
  · have h₁ := hr (b+1)
    rw [show b+1+1 = b+2 by omega] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left (hr b) hR0).trans_eq (by ring))

end
end InfiniteDyson
