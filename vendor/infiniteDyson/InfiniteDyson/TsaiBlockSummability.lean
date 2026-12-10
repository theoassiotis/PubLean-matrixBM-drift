module

public import InfiniteDyson.TsaiBlockGeometry
public import Mathlib.Analysis.PSeries

/-! The summed exponential block-cardinality bound used in the
Borel–Cantelli step after (8.33). -/

@[expose] public section

noncomputable section

open Set Filter
open scoped BigOperators

namespace InfiniteDyson

private theorem summable_stretched_exp {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Summable (fun j : ℕ => Real.exp (-c * ((j : ℝ)+1)^a)) := by
  obtain ⟨p, hp⟩ := exists_nat_ge ((2 : ℝ)/a)
  have hp' : (2 : ℝ) ≤ a * (p : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hp
  let C : ℝ := p.factorial / c^p
  have hbase : Summable fun j : ℕ => (((j : ℝ)+1)^2)⁻¹ := by
    have hs := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num))
    have hs' := (summable_nat_add_iff 1).mpr hs
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_two] using hs'
  apply (hbase.mul_left C).of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
  intro j
  let x : ℝ := (j : ℝ)+1
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx0 := zero_lt_one.trans_le hx
  have hp0 : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hpower : x^2 ≤ (x^a)^p := by
    rw [← Real.rpow_two, ← Real.rpow_mul_natCast hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hp'
  have hgm := Real.pow_div_factorial_le_exp (c*x^a)
    (mul_nonneg hc.le (Real.rpow_nonneg hx0.le _)) p
  have hgm' := (div_le_iff₀ hp0).mp hgm
  rw [mul_pow] at hgm'
  have hlow := (mul_le_mul_of_nonneg_left hpower (pow_nonneg hc.le p)).trans hgm'
  change Real.exp (-c * x^a) ≤ C * (x^2)⁻¹
  rw [neg_mul, Real.exp_neg]
  have he : C * (x^2)⁻¹ = (p.factorial : ℝ)/(c^p * x^2) := by
    dsimp [C]
    field_simp
  rw [he, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm (Real.exp (c * x^a))] using hlow

private theorem summable_comp_tsaiGapBlockIndex {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun b : ℤ => f (tsaiGapBlockIndex b) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · convert hf using 1
    funext n
    simp [tsaiGapBlockIndex]
  · apply (summable_nat_add_iff 1).mp
    convert hf using 1
    funext n
    have hneg : ¬ (0 : ℤ) ≤ -(↑(n+1) : ℤ) := by omega
    rw [tsaiGapBlockIndex, ite_eq_right hneg, neg_neg]
    have he : (↑(n+1) : ℤ) - 1 = (n : ℤ) := by omega
    rw [he, Int.toNat_natCast]

/-- The finite integer shifts `k = k' + 2` cover exactly all block scales
used in the paper. The bound sums over all block positions at every scale. -/
theorem summable_exp_neg_tsaiGapBlock_card {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c) :
    Summable fun kb : ℕ × ℤ => Real.exp (-c * ((tsaiGapBlock θ (kb.1+2) kb.2).card : ℝ)) := by
  let q := c/(2*(2 : ℝ)^θ)
  have hq : 0 < q := by unfold q; positivity
  let f (k : ℕ) := Real.exp (-q * ((k : ℝ)+2))
  let gNat (j : ℕ) := Real.exp (-q * ((j : ℝ) + 1) ^ (θ - 1))
  let g (b : ℤ) := gNat (tsaiGapBlockIndex b)
  have hf : Summable f := by
    have hs := (summable_stretched_exp hq (show (0 : ℝ) < 1 by norm_num)).comp_injective
      Nat.succ_injective
    simpa only [Function.comp_def, Nat.cast_succ, add_assoc, one_add_one_eq_two, Real.rpow_one] using hs
  have hgNat : Summable gNat := summable_stretched_exp hq (by linarith : 0 < θ - 1)
  have hg : Summable g := summable_comp_tsaiGapBlockIndex (f := gNat) hgNat
  have hr : Summable fun kb : ℕ × ℤ => f kb.1 * g kb.2 := by
    apply (summable_prod_of_nonneg (fun kb => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr
    change (∀ k, Summable (fun b => f k * g b)) ∧ _
    refine ⟨fun k => hg.mul_left (f k), ?_⟩
    simp_rw [tsum_mul_left]
    exact hf.mul_right _
  apply hr.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
  rintro ⟨k,b⟩
  let K : ℝ := (k : ℝ)+2
  let x : ℝ := (tsaiGapBlockIndex b : ℝ)+1
  let m : ℝ := (tsaiGapBlock θ (k+2) b).card
  let v := x^(θ-1)
  have hbound : K^θ * v ≤ (2 : ℝ)^θ * m := by
    simpa only [K, x, m, v, Nat.cast_add, Nat.cast_ofNat] using
      (tsaiGapBlock_card_polynomial hθ (show 2 ≤ k+2 by omega) b).1
  have hK : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hv : 1 ≤ v := by
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) (tsaiGapBlockIndex b)]
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hx (by linarith : 0 ≤ θ-1)
  have hKθ : K ≤ K^θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hθ.le
  have h₁ : K ≤ (2 : ℝ)^θ*m := (hKθ.trans (le_mul_of_one_le_right (by positivity) hv)).trans hbound
  have h₂ : v ≤ (2 : ℝ)^θ*m := (le_mul_of_one_le_left (by positivity) (hK.trans hKθ)).trans hbound
  have hsum : K+v ≤ (2*(2 : ℝ)^θ)*m := by linarith only [h₁,h₂]
  have hmul := mul_le_mul_of_nonneg_left hsum hq.le
  have hqc : q * (2*(2 : ℝ)^θ) = c := by unfold q; field_simp
  change Real.exp (-c*m) ≤ Real.exp (-q*K) * Real.exp (-q*v)
  rw [← Real.exp_add]
  apply Real.exp_monotone
  have he : q * ((2 * 2^θ) * m) = c*m := by rw [← mul_assoc, hqc]
  rw [he] at hmul
  linarith only [hmul]

end InfiniteDyson
