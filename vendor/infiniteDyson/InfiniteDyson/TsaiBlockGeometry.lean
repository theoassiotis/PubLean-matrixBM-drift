module

public import InfiniteDyson.TsaiBlockAnchors
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Geometry of the rounded Tsai blocks in (8.30)–(8.31). The exponent
argument `θ` of each boundary is `1/κ` in the source. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators

namespace InfiniteDyson

/-- The paper's signed, rounded boundary `m_(k i)`. The argument `θ` is the
reciprocal of the regularity exponent `κ`. -/
def tsaiBlockBoundary (θ : ℝ) (k : ℕ) (i : ℤ) : ℤ :=
  if 0 ≤ i then ⌊((k : ℝ) * i) ^ θ⌋ else -⌊((k : ℝ) * (-i : ℤ)) ^ θ⌋

/-- The gap label `i` represents the half-integer `i + 1/2`. -/
def tsaiGapBlock (θ : ℝ) (k : ℕ) (b : ℤ) : Finset ℤ :=
  Finset.Ico (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1))

private def positivePowerStep (θ u : ℝ) : ℝ := (u+1)^θ - u^θ

private theorem positivePowerStep_integral {θ : ℝ} (hθ : 1 < θ) (u : ℝ) :
    positivePowerStep θ u = θ * ∫ x in u..u+1, x^(θ-1) := by
  rw [integral_rpow (Or.inl (by linarith)), show θ - 1 + 1 = θ by ring]
  unfold positivePowerStep
  field_simp

private theorem positivePowerStep_bounds {θ u : ℝ} (hθ : 1 < θ) (hu : 0 ≤ u) :
    θ * u^(θ-1) ≤ positivePowerStep θ u ∧
      positivePowerStep θ u ≤ θ * (u+1)^(θ-1) := by
  have hc : Continuous (fun x : ℝ => x^(θ-1)) := Real.continuous_rpow_const (by linarith)
  rw [positivePowerStep_integral hθ]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      u^(θ-1) = ∫ x in u..u+1, u^(θ-1) := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
        (fun x hx => Real.rpow_le_rpow hu hx.1 (by linarith))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∫ x in u..u+1, (u+1)^(θ-1) := intervalIntegral.integral_mono_on (by linarith)
        (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx => Real.rpow_le_rpow (hu.trans hx.1) hx.2 (by linarith))
      _ = (u+1)^(θ-1) := by simp

private theorem positivePowerStep_succ {θ u : ℝ} (hθ : 1 < θ) (hu : 0 ≤ u) :
    positivePowerStep θ u ≤ positivePowerStep θ (u+1) := by
  rw [positivePowerStep_integral hθ, positivePowerStep_integral hθ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_comp_add_right (a:=u) (b:=u+1) (d:=1)]
  have hc : Continuous (fun x : ℝ => x^(θ-1)) := Real.continuous_rpow_const (by linarith)
  exact intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
    ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    (fun x hx => Real.rpow_le_rpow (hu.trans hx.1) (by linarith) (by linarith))

private theorem positivePowerStep_one_le {θ : ℝ} (hθ : 1 < θ) (j : ℕ) :
    1 ≤ positivePowerStep θ j := by
  induction j with
  | zero => simp [positivePowerStep, Real.zero_rpow (by linarith : θ ≠ 0)]
  | succ j ih =>
    exact ih.trans (by exact_mod_cast positivePowerStep_succ hθ (Nat.cast_nonneg j))

private theorem positivePowerStep_succ_le {θ : ℝ} (hθ : 1 < θ) (j : ℕ) :
    positivePowerStep θ ((j : ℝ)+1) ≤ (2 : ℝ)^θ * positivePowerStep θ j := by
  by_cases hj : j = 0
  · subst j
    simp [positivePowerStep, Real.zero_rpow (by linarith : θ ≠ 0)]
    norm_num
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hc : Continuous (fun x : ℝ => x^(θ-1)) := Real.continuous_rpow_const (by linarith)
  rw [positivePowerStep_integral hθ, positivePowerStep_integral hθ,
    ← intervalIntegral.integral_comp_add_right (a:=(j : ℝ)) (b:=(j : ℝ)+1) (d:=1)]
  rw [mul_left_comm ((2 : ℝ)^θ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  intro x hx
  have hx₁ : 1 ≤ x := hj'.trans hx.1
  calc
    (x+1)^(θ-1) ≤ (2*x)^(θ-1) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    _ = (2 : ℝ)^(θ-1) * x^(θ-1) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)

theorem tsaiBlockBoundary_eq_floor_of_nonneg {θ : ℝ} {k : ℕ} {j : ℤ} (hj : 0 ≤ j) :
    tsaiBlockBoundary θ k j = ⌊(k : ℝ)^θ * (j : ℝ)^θ⌋ := by
  rw [tsaiBlockBoundary, ite_eq_left hj, Real.mul_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj)]

theorem tsaiBlockBoundary_zero {θ : ℝ} (hθ : 1 < θ) (k : ℕ) :
    tsaiBlockBoundary θ k 0 = 0 := by
  rw [tsaiBlockBoundary_eq_floor_of_nonneg le_rfl]
  simp [Real.zero_rpow (by linarith : θ ≠ 0)]

theorem tsaiBlockBoundary_neg {θ : ℝ} (hθ : 1 < θ) (k : ℕ) (j : ℤ) :
    tsaiBlockBoundary θ k (-j) = -tsaiBlockBoundary θ k j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [tsaiBlockBoundary, tsaiBlockBoundary, ite_eq_left (show 0 ≤ -j by omega),
      ite_eq_right hj.not_ge, neg_neg]
  · simp [tsaiBlockBoundary_zero hθ]
  · rw [tsaiBlockBoundary, tsaiBlockBoundary, ite_eq_right (show ¬ 0 ≤ -j by omega),
      ite_eq_left hj.le, neg_neg]

private theorem tsai_positive_length_bounds {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    (j : ℕ) :
    let d := (k : ℝ)^θ * positivePowerStep θ j
    d/2 ≤ ((tsaiBlockBoundary θ k ((j : ℤ)+1) - tsaiBlockBoundary θ k j : ℤ) : ℝ) ∧
      ((tsaiBlockBoundary θ k ((j : ℤ)+1) - tsaiBlockBoundary θ k j : ℤ) : ℝ) ≤ 3*d/2 := by
  let a := (k : ℝ)^θ * (j : ℝ)^θ
  let b := (k : ℝ)^θ * ((j : ℝ)+1)^θ
  have hdiff : (k : ℝ)^θ * positivePowerStep θ j = b-a := by unfold a b positivePowerStep; ring
  have hd : 2 ≤ b-a := by
    rw [← hdiff]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hK : (k : ℝ) ≤ (k : ℝ)^θ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ k by linarith) hθ.le
    have hlow := positivePowerStep_one_le hθ j
    calc
      (2 : ℝ) ≤ (k : ℝ)^θ := hk'.trans hK
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlow
  have hlo := Int.sub_one_lt_floor b
  have hhi := Int.sub_one_lt_floor a
  have hba := Int.floor_le b
  have haa := Int.floor_le a
  change _ ≤ _ ∧ _ ≤ _
  rw [hdiff, tsaiBlockBoundary_eq_floor_of_nonneg (show (0 : ℤ) ≤ j by omega),
    tsaiBlockBoundary_eq_floor_of_nonneg (show (0 : ℤ) ≤ (j : ℤ)+1 by omega)]
  push_cast
  change (b-a)/2 ≤ (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) ∧
    (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) ≤ 3*(b-a)/2
  constructor <;> linarith only [hd, hlo, hhi, hba, haa]

theorem tsaiBlockBoundary_strictMono {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) :
    StrictMono (tsaiBlockBoundary θ k) := by
  have hs (j : ℕ) : tsaiBlockBoundary θ k (j : ℤ) < tsaiBlockBoundary θ k ((j : ℤ)+1) := by
    have hh := (tsai_positive_length_bounds hθ hk j).1
    have hd := positivePowerStep_one_le hθ j
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hp : 0 < (k : ℝ)^θ * positivePowerStep θ j / 2 := by positivity
    have hreal := hp.trans_le hh
    exact sub_pos.mp (by exact_mod_cast hreal)
  apply strictMono_int_of_lt_succ
  intro j
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    exact hs j
  · let r := (-j-1).toNat
    have hr : (r : ℤ) = -j-1 := by dsimp [r]; omega
    have hh := neg_lt_neg (hs r)
    rwa [← tsaiBlockBoundary_neg hθ, ← tsaiBlockBoundary_neg hθ, hr,
      show -(-j-1+1) = j by omega, show -(-j-1) = j+1 by omega] at hh

theorem tsaiGapBlock_card {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    ((tsaiGapBlock θ k b).card : ℤ) = tsaiBlockBoundary θ k (b+1) - tsaiBlockBoundary θ k b := by
  rw [tsaiGapBlock, Int.card_Ico, Int.toNat_of_nonneg]
  exact sub_nonneg.mpr ((tsaiBlockBoundary_strictMono hθ hk).monotone (by omega))

theorem tsaiGapBlock_nonempty {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    (tsaiGapBlock θ k b).Nonempty :=
  ⟨tsaiBlockBoundary θ k b, Finset.mem_Ico.mpr
    ⟨le_rfl, tsaiBlockBoundary_strictMono hθ hk (by omega)⟩⟩

theorem tsaiGapBlock_card_reflect {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    (tsaiGapBlock θ k (-b-1)).card = (tsaiGapBlock θ k b).card := by
  apply Int.natCast_inj.mp
  rw [tsaiGapBlock_card hθ hk, tsaiGapBlock_card hθ hk,
    show -b - 1 + 1 = -b by omega, show -b-1 = -(b+1) by omega,
    tsaiBlockBoundary_neg hθ, tsaiBlockBoundary_neg hθ, neg_sub_neg]

theorem tsaiGapBlock_card_real {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    ((tsaiGapBlock θ k b).card : ℝ) =
      ((tsaiBlockBoundary θ k (b+1) - tsaiBlockBoundary θ k b : ℤ) : ℝ) := by
  exact_mod_cast tsaiGapBlock_card hθ hk b

private theorem tsaiGapBlock_card_pos_length_bounds {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    (j : ℕ) :
    let d := (k : ℝ)^θ * positivePowerStep θ j
    d/2 ≤ ((tsaiGapBlock θ k (j : ℤ)).card : ℝ) ∧
      ((tsaiGapBlock θ k (j : ℤ)).card : ℝ) ≤ 3*d/2 := by
  rw [tsaiGapBlock_card_real hθ hk]
  exact tsai_positive_length_bounds hθ hk j

private theorem positivePowerStep_rpow_le {θ : ℝ} (hθ : 1 < θ) (j : ℕ) :
    ((j : ℝ)+1)^(θ-1) ≤ (2 : ℝ)^(θ-1) * positivePowerStep θ j := by
  by_cases hj : j = 0
  · subst j
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ 2 by norm_num) (show 0 ≤ θ-1 by linarith)
    simpa [positivePowerStep, Real.zero_rpow (by linarith : θ ≠ 0)] using h
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hlo := (positivePowerStep_bounds hθ (Nat.cast_nonneg j)).1
  calc
    _ ≤ (2*(j : ℝ))^(θ-1) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ = (2 : ℝ)^(θ-1) * (j : ℝ)^(θ-1) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_mul_of_one_le_left (by positivity) hθ.le).trans hlo

/-- On the positive side the rounded lengths are bounded above and below
at the unrounded scale `k^θ (j+1)^(θ-1)`. -/
theorem tsaiGapBlock_card_positive_polynomial {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k)
    (j : ℕ) :
    (k : ℝ)^θ * ((j : ℝ)+1)^(θ-1) ≤ (2 : ℝ)^θ * (tsaiGapBlock θ k (j : ℤ)).card ∧
    ((tsaiGapBlock θ k (j : ℤ)).card : ℝ) ≤ (3/2 : ℝ) * (k : ℝ)^θ * θ * ((j : ℝ)+1)^(θ-1) := by
  have h := tsaiGapBlock_card_pos_length_bounds hθ hk j
  dsimp only at h
  have hp := positivePowerStep_rpow_le hθ j
  have hu := (positivePowerStep_bounds hθ (Nat.cast_nonneg j)).2
  constructor
  · have ha : (k : ℝ)^θ * positivePowerStep θ j ≤ 2 * (tsaiGapBlock θ k (j : ℤ)).card := by linarith [h.1]
    calc
      _ ≤ (k : ℝ)^θ * ((2 : ℝ)^(θ-1) * positivePowerStep θ j) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (2 : ℝ)^(θ-1) * ((k : ℝ)^θ * positivePowerStep θ j) := by ring
      _ ≤ (2 : ℝ)^(θ-1) * (2 * (tsaiGapBlock θ k (j : ℤ)).card) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by
        rw [← mul_assoc]
        have he : (2 : ℝ)^(θ-1) * (2 : ℝ) = (2 : ℝ)^θ := by
          calc
            _ = (2 : ℝ)^(θ-1) * (2 : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
        rw [he]
  · calc
      _ ≤ (3/2 : ℝ) * (k : ℝ)^θ * positivePowerStep θ j := by linarith [h.2]
      _ ≤ (3/2 : ℝ) * (k : ℝ)^θ * (θ * ((j : ℝ)+1)^(θ-1)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring

/-- The positive block index after reflecting the negative gap labels. -/
def tsaiGapBlockIndex (b : ℤ) : ℕ := if 0 ≤ b then b.toNat else (-b-1).toNat

theorem tsaiGapBlock_card_at_index {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    (tsaiGapBlock θ k b).card = (tsaiGapBlock θ k (tsaiGapBlockIndex b : ℤ)).card := by
  by_cases hb : 0 ≤ b
  · rw [tsaiGapBlockIndex, ite_eq_left hb, Int.toNat_of_nonneg hb]
  · rw [tsaiGapBlockIndex, ite_eq_right hb, Int.toNat_of_nonneg (by omega),
      tsaiGapBlock_card_reflect hθ hk]

theorem tsaiGapBlock_card_polynomial {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    let j : ℝ := tsaiGapBlockIndex b
    (k : ℝ)^θ * (j+1)^(θ-1) ≤ (2 : ℝ)^θ * (tsaiGapBlock θ k b).card ∧
    ((tsaiGapBlock θ k b).card : ℝ) ≤ (3/2 : ℝ) * (k : ℝ)^θ * θ * (j+1)^(θ-1) := by
  rw [tsaiGapBlock_card_at_index hθ hk b]
  exact tsaiGapBlock_card_positive_polynomial hθ hk (tsaiGapBlockIndex b)

private theorem tsaiGapBlock_card_positive_adjacent {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) (j : ℕ) :
    let a : ℝ := (tsaiGapBlock θ k (j : ℤ)).card
    let b : ℝ := (tsaiGapBlock θ k ((j : ℤ)+1)).card
    b ≤ (2 : ℝ)^(θ+2) * a ∧ a ≤ (2 : ℝ)^(θ+2) * b := by
  let a : ℝ := (tsaiGapBlock θ k (j : ℤ)).card
  let b : ℝ := (tsaiGapBlock θ k ((j : ℤ)+1)).card
  let L := (2 : ℝ)^θ
  let d₀ := (k : ℝ)^θ * positivePowerStep θ j
  let d₁ := (k : ℝ)^θ * positivePowerStep θ ((j : ℝ)+1)
  have hL : 1 ≤ L := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (by linarith : 0 ≤ θ)
  have h₀ : d₀/2 ≤ a ∧ a ≤ 3*d₀/2 := tsaiGapBlock_card_pos_length_bounds hθ hk j
  have h₁ : d₁/2 ≤ b ∧ b ≤ 3*d₁/2 := by
    simpa only [Int.natCast_succ, Nat.cast_succ] using tsaiGapBlock_card_pos_length_bounds hθ hk (j+1)
  have hstep : d₀ ≤ d₁ := mul_le_mul_of_nonneg_left
    (positivePowerStep_succ hθ (Nat.cast_nonneg j)) (by positivity)
  have hstep' : d₁ ≤ L*d₀ := by
    unfold d₁ d₀ L
    rw [mul_left_comm ((2 : ℝ)^θ)]
    exact mul_le_mul_of_nonneg_left (positivePowerStep_succ_le hθ j) (by positivity)
  have hLa : 0 ≤ L*a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hLb := mul_le_mul_of_nonneg_right hL hb0
  have hL0 := mul_le_mul_of_nonneg_left h₀.1 (show 0 ≤ L by positivity)
  change b ≤ (2 : ℝ)^(θ+2) * a ∧ a ≤ (2 : ℝ)^(θ+2) * b
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
  change b ≤ (L*2^2)*a ∧ a ≤ (L*2^2)*b
  constructor <;> nlinarith only [h₀.2, h₁.1, h₁.2, hstep, hstep', hLa, hLb, hL0, hb0]

/-- Both neighboring block ratios have the common bound of (8.30).
It is stated without division and works through the two central blocks. -/
theorem tsaiGapBlock_card_adjacent {θ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    ((tsaiGapBlock θ k (b+1)).card : ℝ) ≤ (2 : ℝ)^(θ+2) * (tsaiGapBlock θ k b).card ∧
    ((tsaiGapBlock θ k b).card : ℝ) ≤ (2 : ℝ)^(θ+2) * (tsaiGapBlock θ k (b+1)).card := by
  rcases le_or_gt 0 b with hb | hb
  · lift b to ℕ using hb
    exact tsaiGapBlock_card_positive_adjacent hθ hk b
  rcases eq_or_lt_of_le (show b ≤ -1 by omega) with rfl | hb'
  · rw [show (-1 : ℤ) + 1 = 0 by norm_num,
      show (tsaiGapBlock θ k (-1)).card = (tsaiGapBlock θ k 0).card by
        simpa only [neg_zero, zero_sub] using tsaiGapBlock_card_reflect hθ hk 0]
    have hR : (1 : ℝ) ≤ (2 : ℝ)^(θ+2) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (by linarith : 0 ≤ θ+2)
    exact ⟨le_mul_of_one_le_left (by positivity) hR, le_mul_of_one_le_left (by positivity) hR⟩
  · let j := (-b-2).toNat
    have hj : (j : ℤ) = -b-2 := by dsimp [j]; omega
    have h₀ : (tsaiGapBlock θ k (b+1)).card = (tsaiGapBlock θ k (j : ℤ)).card := by
      rw [← tsaiGapBlock_card_reflect hθ hk (j : ℤ), hj,
        show -(-b-2)-1 = b+1 by omega]
    have h₁ : (tsaiGapBlock θ k b).card = (tsaiGapBlock θ k ((j : ℤ)+1)).card := by
      rw [← tsaiGapBlock_card_reflect hθ hk ((j : ℤ)+1), hj,
        show -(-b-2+1)-1 = b by omega]
    rw [h₀, h₁]
    exact (tsaiGapBlock_card_positive_adjacent hθ hk j).symm

end InfiniteDyson
