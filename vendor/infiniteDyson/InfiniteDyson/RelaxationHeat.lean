module

public import InfiniteDyson.RelaxationScales
public import InfiniteDyson.ContourGaussianBounds
public import Mathlib.Tactic.Continuity

/-! Fixed-contour residue and backward heat terms in the long-time regime,
Assiotis–Li, arXiv:2609.26386v1, Lemma 7.3 and (7.37). -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace InfiniteDyson

noncomputable section

/-- Shift in time at the local Brownian scale, as used in `longTimeKernel`. -/
def relaxationTime (a : ℕ → ℝ) (T t : ℝ) : ℝ := T + sigma a T ^ 2 * t

theorem PowerCounting.eventually_relaxationTime_ge_half {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (R : ℝ) : ∀ᶠ T : ℝ in atTop,
      ∀ t : ℝ, |t| ≤ R → T / 2 ≤ relaxationTime a T t := by
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  filter_upwards [h.eventually_relaxationLength_bounds, tendsto_atTop.1 hcount (2 * R)]
    with T hT hN
  intro t ht
  have hn : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  have hq : -(criticalIndex a T : ℝ) / 2 ≤ t := by
    linarith [(abs_le.mp ht).1]
  have hdiv : -(1 / 2 : ℝ) ≤ t / (criticalIndex a T : ℝ) := by
    apply (le_div_iff₀ hn).2
    linarith
  rw [relaxationTime, (relaxationLength_sigma_identity a T hT.1 hT.2.1).2.2]
  have hmul := mul_le_mul_of_nonneg_left hdiv hT.1.le
  calc
    T / 2 = T + T * (-(1 / 2 : ℝ)) := by ring
    _ ≤ T + T * (t / (criticalIndex a T : ℝ)) := add_le_add_right hmul T
    _ = _ := by ring

private theorem norm_heat_relaxation_residue_pair (T s t σ X Y u R : ℝ)
    (hT : 1 ≤ T) (hs : T / 2 ≤ s) (ht : T / 2 ≤ t) (hσ : σ ^ 2 ≤ T)
    (hR : 0 ≤ R) (hY : |Y| ≤ R) (hu : u ∈ Icc (-1 : ℝ) 1) :
    ‖heat s ((σ * X : ℝ) : ℂ) (Complex.I * (u : ℂ)) *
      heat t (-Complex.I * ((σ * Y : ℝ) : ℂ)) (u : ℂ)‖ ≤
      Real.exp (1 + R ^ 2) / (Real.pi * T) := by
  have hposT : 0 < T := by linarith
  have hposs : 0 < s := by linarith
  have hpost : 0 < t := by linarith
  have hbase : 0 < Real.sqrt (Real.pi * T) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hposT)
  have hcoef {r : ℝ} (hr : T / 2 ≤ r) :
      (Real.sqrt (2 * Real.pi * r))⁻¹ ≤ (Real.sqrt (Real.pi * T))⁻¹ := by
    apply inv_anti₀ hbase
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hu' : u ^ 2 ≤ 1 := by
    have habs : |u| ≤ 1 := abs_le.mpr hu
    have hsq : u ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using habs)
    linarith
  have hsv : (u ^ 2 - (σ * X) ^ 2) / (2 * s) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (σ * X)]
  have htv : ((σ * Y) ^ 2 - u ^ 2) / (2 * t) ≤ R ^ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    have hY2 : Y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hR] using hY)
    calc
      _ ≤ σ ^ 2 * Y ^ 2 := by rw [mul_pow]; linarith [sq_nonneg u]
      _ ≤ σ ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hY2 (sq_nonneg σ)
      _ ≤ T * R ^ 2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg R)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg R)]
  have hvo : ‖heat s ((σ * X : ℝ) : ℂ) (Complex.I * (u : ℂ))‖ =
      (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp ((u ^ 2 - (σ * X) ^ 2) / (2 * s)) := by
    rw [norm_heat_outer_eq]
    congr 2
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [norm_mul, hvo, norm_heat_inner_eq]
  calc
    _ ≤ ((Real.sqrt (Real.pi * T))⁻¹ * Real.exp 1) *
        ((Real.sqrt (Real.pi * T))⁻¹ * Real.exp (R ^ 2)) := by
      exact mul_le_mul
        (mul_le_mul (hcoef hs) (Real.exp_le_exp.mpr hsv) (by positivity) (by positivity))
        (mul_le_mul (hcoef ht) (Real.exp_le_exp.mpr htv) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt (Real.pi * T))⁻¹ ^ 2 * (Real.exp 1 * Real.exp (R ^ 2)) := by ring
        _ = _ := by
          rw [Real.exp_add, inv_pow, Real.sq_sqrt (mul_pos Real.pi_pos hposT).le]
          ring

/-- The exact (7.12) bound uniformly on each fixed box, hence on every compact subset. -/
theorem PowerCounting.eventually_norm_scaled_residueCorrection_le {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, ∀ s t X Y : ℝ, |s| ≤ R → |t| ≤ R → |X| ≤ R → |Y| ≤ R →
      ‖(sigma a T : ℂ) * residueCorrection (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y)‖ ≤
      (2 * Real.exp (1 + R ^ 2) / Real.pi) / relaxationLength a T := by
  filter_upwards [h.eventually_relaxationLength_bounds, h.eventually_relaxationTime_ge_half R,
    eventually_ge_atTop (1 : ℝ)] with T hT htime hlarge
  intro s t X Y hs ht _ hY
  let σ := sigma a T
  have hn : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  have h1n : (1 : ℝ) ≤ criticalIndex a T := by exact_mod_cast hT.2.1
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (mul_pos hT.1 hn)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hidentity := relaxationLength_sigma_identity a T hT.1 hT.2.1
  have hsq : σ ^ 2 ≤ T := by
    change sigma a T ^ 2 ≤ T
    rw [hidentity.2.2]
    exact div_le_self hT.1.le h1n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ]
  calc
    _ ≤ σ * (Real.exp (1 + R ^ 2) / (Real.pi * T) * 2) := by
      apply mul_le_mul_of_nonneg_left _ hσ
      unfold residueCorrection
      have est := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
        (C := Real.exp (1 + R ^ 2) / (Real.pi * T)) (fun u hu =>
          norm_heat_relaxation_residue_pair T _ _ σ X Y u R hlarge (htime s hs) (htime t ht) hsq
            hR hY (Ioc_subset_Icc_self (by simpa [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hu)))
      convert est using 1
      norm_num [σ]
    _ = _ := by
      dsimp only [σ]
      rw [hidentity.2.1]
      field_simp [hT.1.ne', hL.ne', Real.pi_ne_zero]

/-- The rescaled real heat kernel in (7.37), for positive time and scale. -/
theorem heat_brownian_scale (σ t x y : ℝ) (hσ : 0 < σ) (ht : 0 < t) :
    (σ : ℂ) * heat (σ ^ 2 * t) ((σ * x : ℝ) : ℂ) ((σ * y : ℝ) : ℂ) =
      heat t (x : ℂ) (y : ℂ) := by
  have hsC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hroot : Real.sqrt (2 * Real.pi * (σ ^ 2 * t)) =
      σ * Real.sqrt (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (σ ^ 2 * t) = σ ^ 2 * (2 * Real.pi * t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le]
  unfold heat
  rw [hroot]
  push_cast
  have hexp : -((σ : ℂ) * (x : ℂ) - (σ : ℂ) * (y : ℂ)) ^ 2 /
      (2 * ((σ : ℂ) ^ 2 * (t : ℂ))) = -((x : ℂ) - (y : ℂ)) ^ 2 / (2 * (t : ℂ)) := by
    field_simp [hsC, htC]
  rw [hexp, mul_inv_rev]
  field_simp [hsC]

theorem scaled_backwardHeat (a : ℕ → ℝ) (T s t X Y : ℝ)
    (hσ : 0 < sigma a T) :
    (sigma a T : ℂ) * backwardHeat (relaxationTime a T s) (sigma a T * X)
      (relaxationTime a T t) (sigma a T * Y) = backwardHeat s X t Y := by
  have hσ2 : 0 < sigma a T ^ 2 := sq_pos_of_pos hσ
  have horder : relaxationTime a T t < relaxationTime a T s ↔ t < s := by
    simp only [relaxationTime, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hσ2]
  unfold backwardHeat
  rw [if_congr horder rfl rfl]
  split_ifs with hst
  · rw [show relaxationTime a T s - relaxationTime a T t = sigma a T ^ 2 * (s - t) by
      unfold relaxationTime; ring]
    exact heat_brownian_scale _ _ _ _ hσ (sub_pos.mpr hst)
  · simp

end
end InfiniteDyson
