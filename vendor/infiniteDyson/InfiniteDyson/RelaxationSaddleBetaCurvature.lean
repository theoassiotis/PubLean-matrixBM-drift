module

public import InfiniteDyson.RelaxationSaddleBetaIntegral

/-! The squared-denominator beta integral determining the limiting saddle
curvature in arXiv:2609.26386v1, (7.21). -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace InfiniteDyson

private theorem quadraticBeta_real_integrand_squared {q u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (2 * ((q : ℂ) / 2) - 1) * (1 + (u : ℂ) ^ 2) ^ (-(2 : ℂ)) =
      ((u ^ (q - 1) / (u ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
  rw [show 2 * ((q : ℂ) / 2) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu.le (q - 1)]
  simp only [Complex.cpow_neg, Complex.cpow_ofNat, div_eq_mul_inv]
  push_cast
  rw [add_comm]

private theorem integrableOn_relaxationBeta_squared_unit {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    IntegrableOn (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + 1) ^ 2) (Ioi 0) := by
  have hi := CauchyMoments.integrableOn_quadraticBeta ((q : ℂ) / 2) 2
    (by norm_num; linarith) (by norm_num; linarith)
  have he : IntegrableOn (fun u : ℝ => ((u ^ (q - 1) / (u ^ 2 + 1) ^ 2 : ℝ) : ℂ)) (Ioi 0) :=
    hi.congr_fun (fun u hu => quadraticBeta_real_integrand_squared hu) measurableSet_Ioi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using he.re

private theorem integral_relaxationBeta_squared_unit {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    (∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) ^ 2) =
      (2 - q) * Real.pi / (4 * Real.sin (Real.pi * q / 2)) := by
  have hβ := CauchyMoments.integral_quadraticBeta ((q : ℂ) / 2) 2
    (by norm_num; linarith) (by norm_num; linarith)
  have he : (∫ u : ℝ in Ioi 0,
      (u : ℂ) ^ (2 * ((q : ℂ) / 2) - 1) * (1 + (u : ℂ) ^ 2) ^ (-(2 : ℂ))) =
      ((∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => quadraticBeta_real_integrand_squared hu)
  rw [he] at hβ
  have hG2 : Complex.Gamma 2 = 1 := by
    simpa only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one] using Complex.Gamma_nat_eq_factorial 1
  have hcast : Complex.Gamma ((q : ℂ) / 2) * Complex.Gamma (2 - (q : ℂ) / 2) /
      (2 * Complex.Gamma 2) =
      ((Real.Gamma (q / 2) * Real.Gamma (2 - q / 2) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [hG2]
    simp only [← Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_sub]
    ring
  rw [hcast] at hβ
  have hr : (∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) ^ 2) =
      Real.Gamma (q / 2) * Real.Gamma (2 - q / 2) / 2 := Complex.ofReal_injective hβ
  have hG : Real.Gamma (2 - q / 2) = (1 - q / 2) * Real.Gamma (1 - q / 2) := by
    rw [show 2 - q / 2 = (1 - q / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [hr, hG]
  have hprod : Real.Gamma (q / 2) * ((1 - q / 2) * Real.Gamma (1 - q / 2)) =
      (1 - q / 2) * (Real.Gamma (q / 2) * Real.Gamma (1 - q / 2)) := by ring
  rw [hprod, Real.Gamma_mul_Gamma_one_sub,
    show Real.pi * (q / 2) = Real.pi * q / 2 by ring]
  ring

private theorem relaxationBeta_squared_scale_integrand {q w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    (w * u) ^ (q - 1) / ((w * u) ^ 2 + w ^ 2) ^ 2 =
      w ^ (q - 5) * (u ^ (q - 1) / (u ^ 2 + 1) ^ 2) := by
  have hp : w ^ (q - 1) = w ^ (q - 5) * w ^ 4 := by
    rw [← Real.rpow_natCast w 4, ← Real.rpow_add hw]
    congr 1
    norm_num
    ring
  rw [Real.mul_rpow hw.le hu.le, hp]
  field_simp [hw.ne']

/-- Genuine integrability of the curvature density at the source range. -/
theorem integrableOn_powerCounting_saddleCurvature {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ => (q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹) ^ 2) (Ioi 0) := by
  have hunit : IntegrableOn (fun u : ℝ => w ^ (q - 5) *
      (u ^ (q - 1) / (u ^ 2 + 1) ^ 2)) (Ioi 0) :=
    (integrableOn_relaxationBeta_squared_unit hq hq₂).const_mul (w ^ (q - 5))
  have hi : IntegrableOn (fun u : ℝ => (w * u) ^ (q - 1) /
      ((w * u) ^ 2 + w ^ 2) ^ 2) (Ioi 0) :=
    IntegrableOn.congr_fun hunit
      (fun u hu => (relaxationBeta_squared_scale_integrand hw hu).symm) measurableSet_Ioi
  have hraw : IntegrableOn (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2) ^ 2) (Ioi 0) := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2) ^ 2) 0 hw).mp hi
  have hmul : IntegrableOn (fun u : ℝ => q * (u ^ (q - 1) / (u ^ 2 + w ^ 2) ^ 2)) (Ioi 0) :=
    hraw.const_mul q
  apply IntegrableOn.congr_fun hmul _ measurableSet_Ioi
  intro u _
  simp only [div_eq_mul_inv, inv_pow, mul_assoc]

/-- The full curvature density evaluates to `(2-q)` times the saddle profile. -/
theorem integral_powerCounting_saddleCurvature {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    4 * w ^ 2 * (∫ u : ℝ in Ioi 0,
      (q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹) ^ 2) =
      (2 - q) * limitingSaddleAmplitude q * w ^ (q - 2) := by
  have hs := integral_comp_mul_left_Ioi'
    (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2) ^ 2) 0 hw
  simp only [mul_zero, smul_eq_mul] at hs
  have he : (∫ u : ℝ in Ioi 0, (w * u) ^ (q - 1) / ((w * u) ^ 2 + w ^ 2) ^ 2) =
      w ^ (q - 5) * ∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => relaxationBeta_squared_scale_integrand hw hu
  rw [he, integral_relaxationBeta_squared_unit hq hq₂] at hs
  have hraw : (∫ u : ℝ in Ioi 0, (q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹) ^ 2) =
      q * ∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + w ^ 2) ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only [div_eq_mul_inv, inv_pow, mul_assoc]
  rw [hraw, ← hs]
  have hp : w ^ 2 * w * w ^ (q - 5) = w ^ (q - 2) := by
    calc
      _ = w ^ (3 : ℝ) * w ^ (q - 5) := by norm_num [Real.rpow_natCast, pow_succ]
      _ = w ^ (3 + (q - 5)) := (Real.rpow_add hw _ _).symm
      _ = _ := by congr 1; ring
  unfold limitingSaddleAmplitude
  calc
    _ = (2 - q) * (q * Real.pi / Real.sin (Real.pi * q / 2)) * (w ^ 2 * w * w ^ (q - 5)) := by ring
    _ = _ := by rw [hp]

end InfiniteDyson
