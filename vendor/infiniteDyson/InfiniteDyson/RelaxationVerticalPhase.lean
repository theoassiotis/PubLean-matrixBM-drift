module

public import InfiniteDyson.TheoremA
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The limiting positive saddle and the imaginary-axis part of Lemma 7.7,
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

def limitingSaddleAmplitude (q : ℝ) : ℝ := q * Real.pi / Real.sin (Real.pi * q / 2)

def limitingSaddleHeight (q : ℝ) : ℝ := limitingSaddleAmplitude q ^ (1 / (2 - q) : ℝ)

theorem sineDensity_mul_pi_eq_limitingSaddleHeight (q : ℝ) :
    sineDensity q * Real.pi = limitingSaddleHeight q := by
  unfold sineDensity limitingSaddleHeight limitingSaddleAmplitude
  change Real.pi⁻¹ * (q * Real.pi / Real.sin (Real.pi * q / 2)) ^ (1 / (2 - q) : ℝ) * Real.pi = _
  field_simp [Real.pi_ne_zero]

theorem limitingSaddleAmplitude_pos {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    0 < limitingSaddleAmplitude q := by
  apply div_pos (mul_pos hq Real.pi_pos)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hq₂)]

theorem limitingSaddleHeight_pos {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    0 < limitingSaddleHeight q := Real.rpow_pos_of_pos (limitingSaddleAmplitude_pos hq hq₂) _

theorem limitingSaddleHeight_rpow {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    limitingSaddleHeight q ^ (2 - q : ℝ) = limitingSaddleAmplitude q := by
  unfold limitingSaddleHeight
  rw [← Real.rpow_mul (limitingSaddleAmplitude_pos hq hq₂).le,
    one_div, inv_mul_cancel₀ (sub_pos.mpr hq₂).ne', Real.rpow_one]

theorem limitingSaddleAmplitude_mul_height_rpow {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    limitingSaddleAmplitude q * limitingSaddleHeight q ^ (q - 2 : ℝ) = 1 := by
  rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg (limitingSaddleHeight_pos hq hq₂).le,
    limitingSaddleHeight_rpow hq hq₂, mul_inv_cancel₀ (limitingSaddleAmplitude_pos hq hq₂).ne']

/-- The real part of the limiting phase on the imaginary axis. -/
def limitingVerticalPhase (q r : ℝ) : ℝ :=
  -r ^ 2 / 2 + (limitingSaddleAmplitude q / q) * |r| ^ q

theorem limitingVerticalPhase_neg (q r : ℝ) : limitingVerticalPhase q (-r) = limitingVerticalPhase q r := by
  simp [limitingVerticalPhase]

theorem continuous_limitingVerticalPhase {q : ℝ} (hq : 0 ≤ q) : Continuous (limitingVerticalPhase q) := by
  unfold limitingVerticalPhase
  exact (((continuous_id.pow 2).neg).div_const 2).add
    (((Real.continuous_rpow_const hq).comp continuous_abs).const_mul (limitingSaddleAmplitude q / q))

theorem hasDerivAt_limitingVerticalPhase {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    HasDerivAt (limitingVerticalPhase q) (r * (limitingSaddleAmplitude q * r ^ (q - 2 : ℝ) - 1)) r := by
  have hp : HasDerivAt (fun t : ℝ => t ^ q) (q * r ^ (q - 1)) r :=
    Real.hasDerivAt_rpow_const (.inl hr.ne')
  have hpoly : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-r) r := by
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).pow 2 using 1
      · funext t
        rfl
      · simp
    convert hp2.neg.div_const 2 using 1
    ring
  have hformula : r ^ (q - 1 : ℝ) = r * r ^ (q - 2 : ℝ) := by
    rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hr, Real.rpow_one]
  have h' := hpoly.add (hp.const_mul (limitingSaddleAmplitude q / q))
  have hv : -r + limitingSaddleAmplitude q / q * (q * r ^ (q - 1 : ℝ)) =
      r * (limitingSaddleAmplitude q * r ^ (q - 2 : ℝ) - 1) := by
    rw [hformula]
    field_simp [hq.ne']
    ring
  rw [hv] at h'
  exact h'.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    simp [limitingVerticalPhase, abs_of_pos hx])

theorem strictMonoOn_limitingVerticalPhase {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    StrictMonoOn (limitingVerticalPhase q) (Icc 0 (limitingSaddleHeight q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_limitingVerticalPhase hq.le).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  rw [(hasDerivAt_limitingVerticalPhase hq hr.1).deriv]
  apply mul_pos hr.1
  rw [sub_pos, ← limitingSaddleAmplitude_mul_height_rpow hq hq₂]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hr.1 hr.2 (sub_neg.mpr hq₂))
    (limitingSaddleAmplitude_pos hq hq₂)

theorem strictAntiOn_limitingVerticalPhase {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    StrictAntiOn (limitingVerticalPhase q) (Ici (limitingSaddleHeight q)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_limitingVerticalPhase hq.le).continuousOn
  intro r hr
  rw [interior_Ici] at hr
  have hpos := (limitingSaddleHeight_pos hq hq₂).trans hr
  rw [(hasDerivAt_limitingVerticalPhase hq hpos).deriv]
  apply mul_neg_of_pos_of_neg hpos
  rw [sub_neg, ← limitingSaddleAmplitude_mul_height_rpow hq hq₂]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (limitingSaddleHeight_pos hq hq₂) hr (sub_neg.mpr hq₂))
    (limitingSaddleAmplitude_pos hq hq₂)

/-- The only global vertical maxima are the two exact limiting saddles. -/
theorem limitingVerticalPhase_strict_maxima {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) (r : ℝ)
    (hrPlus : r ≠ limitingSaddleHeight q) (hrMinus : r ≠ -limitingSaddleHeight q) :
    limitingVerticalPhase q r < limitingVerticalPhase q (limitingSaddleHeight q) := by
  let u := limitingSaddleHeight q
  have hu : 0 < u := limitingSaddleHeight_pos hq hq₂
  have habs : |r| ≠ u := by
    by_cases hp : 0 ≤ r
    · simpa [abs_of_nonneg hp, u] using hrPlus
    · rw [abs_of_neg (lt_of_not_ge hp)]
      intro he
      apply hrMinus
      linarith
  have he : limitingVerticalPhase q r = limitingVerticalPhase q |r| := by
    by_cases hp : 0 ≤ r
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg (lt_of_not_ge hp), limitingVerticalPhase_neg]
  rw [he]
  rcases lt_or_gt_of_ne habs with hl | hh
  · exact strictMonoOn_limitingVerticalPhase hq hq₂
      ⟨abs_nonneg _, hl.le⟩ ⟨hu.le, le_rfl⟩ hl
  · exact strictAntiOn_limitingVerticalPhase hq hq₂ le_rfl hh.le hh

theorem limitingVerticalPhase_at_height {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    limitingVerticalPhase q (limitingSaddleHeight q) =
      (2 - q) / (2 * q) * limitingSaddleHeight q ^ 2 := by
  let u := limitingSaddleHeight q
  have hu := limitingSaddleHeight_pos hq hq₂
  have hAu : limitingSaddleAmplitude q * u ^ q = u ^ 2 := by
    rw [← limitingSaddleHeight_rpow hq hq₂]
    change u ^ (2 - q : ℝ) * u ^ q = u ^ 2
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_two]
  change -u ^ 2 / 2 + (limitingSaddleAmplitude q / q) * |u| ^ q = _
  rw [abs_of_pos hu, div_mul_eq_mul_div, hAu]
  field_simp [hq.ne']
  ring

end
end InfiniteDyson
