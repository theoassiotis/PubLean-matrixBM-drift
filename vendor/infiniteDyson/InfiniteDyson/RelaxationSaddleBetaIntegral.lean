module

public import InfiniteDyson.RelaxationVerticalPhase
public import CauchyMoments.QuadraticBeta

/-! The scalar Euler beta integral determining the actual relaxation saddle
profile, arXiv:2609.26386v1, (7.19)–(7.23). The half-line beta substitution
and convergence are reused from the pinned CauchyMoments dependency. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace InfiniteDyson

private theorem quadraticBeta_real_integrand {q u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (2 * ((q : ℂ) / 2) - 1) * (1 + (u : ℂ) ^ 2) ^ (-(1 : ℂ)) =
      ((u ^ (q - 1) / (u ^ 2 + 1) : ℝ) : ℂ) := by
  rw [show 2 * ((q : ℂ) / 2) - 1 = ((q - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu.le (q - 1)]
  simp only [Complex.cpow_neg_one, div_eq_mul_inv]
  push_cast
  rw [add_comm]

/-- Genuine convergence of the unit-scale beta kernel at both endpoints. -/
theorem integrableOn_relaxationBeta_unit {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    IntegrableOn (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + 1)) (Ioi 0) := by
  have hi := CauchyMoments.integrableOn_quadraticBeta ((q : ℂ) / 2) 1
    (by norm_num; linarith) (by norm_num; linarith)
  have he : IntegrableOn (fun u : ℝ => ((u ^ (q - 1) / (u ^ 2 + 1) : ℝ) : ℂ)) (Ioi 0) :=
    hi.congr_fun (fun u hu => quadraticBeta_real_integrand hu) measurableSet_Ioi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using he.re

/-- Euler's beta/reflection evaluation at unit scale, with exact convergence
range `0 < q < 2`. -/
theorem integral_relaxationBeta_unit {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    (∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1)) =
      Real.pi / (2 * Real.sin (Real.pi * q / 2)) := by
  have hβ := CauchyMoments.integral_quadraticBeta ((q : ℂ) / 2) 1
    (by norm_num; linarith) (by norm_num; linarith)
  have he : (∫ u : ℝ in Ioi 0,
      (u : ℂ) ^ (2 * ((q : ℂ) / 2) - 1) * (1 + (u : ℂ) ^ 2) ^ (-(1 : ℂ))) =
      ((∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => quadraticBeta_real_integrand hu)
  rw [he] at hβ
  have hcast : Complex.Gamma ((q : ℂ) / 2) * Complex.Gamma (1 - (q : ℂ) / 2) /
      (2 * Complex.Gamma 1) =
      ((Real.Gamma (q / 2) * Real.Gamma (1 - q / 2) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [Complex.Gamma_one]
    simp only [← Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hcast] at hβ
  have hr : (∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1)) =
      Real.Gamma (q / 2) * Real.Gamma (1 - q / 2) / 2 := Complex.ofReal_injective hβ
  rw [hr, Real.Gamma_mul_Gamma_one_sub, div_div,
    show Real.pi * (q / 2) = Real.pi * q / 2 by ring,
    mul_comm (Real.sin (Real.pi * q / 2)) 2]

private theorem relaxationBeta_scale_integrand {q w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    (w * u) ^ (q - 1) / ((w * u) ^ 2 + w ^ 2) =
      w ^ (q - 3) * (u ^ (q - 1) / (u ^ 2 + 1)) := by
  have hp : w ^ (q - 1) = w ^ (q - 3) * w ^ 2 := by
    rw [← Real.rpow_two w, ← Real.rpow_add hw]
    congr 1
    ring
  rw [Real.mul_rpow hw.le hu.le, hp]
  field_simp [hw.ne']

/-- The raw source beta kernel is integrable on the entire positive half-line. -/
theorem integrableOn_relaxationSaddleBeta {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2)) (Ioi 0) := by
  have hunit : IntegrableOn (fun u : ℝ => w ^ (q - 3) *
      (u ^ (q - 1) / (u ^ 2 + 1))) (Ioi 0) :=
    (integrableOn_relaxationBeta_unit hq hq₂).const_mul (w ^ (q - 3))
  have hi : IntegrableOn (fun u : ℝ => (w * u) ^ (q - 1) /
      ((w * u) ^ 2 + w ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun hunit
      (fun u hu => (relaxationBeta_scale_integrand hw hu).symm) measurableSet_Ioi
  simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2)) 0 hw).mp hi

/-- The scalar beta/pi integral used to identify the actual limiting saddle
profile. The full source range is `0 < q < 2` and `w > 0`. -/
theorem integral_relaxationSaddleBeta {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    (∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + w ^ 2)) =
      Real.pi * w ^ (q - 2) / (2 * Real.sin (Real.pi * q / 2)) := by
  have hs := integral_comp_mul_left_Ioi'
    (fun u : ℝ => u ^ (q - 1) / (u ^ 2 + w ^ 2)) 0 hw
  simp only [mul_zero, smul_eq_mul] at hs
  rw [← hs]
  have he : (∫ u : ℝ in Ioi 0, (w * u) ^ (q - 1) / ((w * u) ^ 2 + w ^ 2)) =
      w ^ (q - 3) * ∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => relaxationBeta_scale_integrand hw hu
  rw [he, integral_relaxationBeta_unit hq hq₂]
  have hp : w * w ^ (q - 3) = w ^ (q - 2) := by
    calc
      _ = w ^ (1 : ℝ) * w ^ (q - 3) := by rw [Real.rpow_one]
      _ = w ^ (1 + (q - 3)) := (Real.rpow_add hw _ _).symm
      _ = _ := by congr 1; ring
  rw [← mul_assoc, hp]
  ring

/-- Integrability in the literal power-counting density form used by the
empirical-measure limit theorem. -/
theorem integrableOn_powerCounting_saddleProfile {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ => (q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹)) (Ioi 0) := by
  have hi : IntegrableOn (fun u : ℝ => q * (u ^ (q - 1) / (u ^ 2 + w ^ 2))) (Ioi 0) :=
    (integrableOn_relaxationSaddleBeta hq hq₂ hw).const_mul q
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
  intro u _
  simp only [div_eq_mul_inv, mul_assoc]

/-- Exact real density evaluation: the empirical kernel limit is half the
limiting saddle profile, with no normalization or beta-integral input left. -/
theorem integral_powerCounting_saddleProfile {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    (∫ u : ℝ in Ioi 0, (q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹)) =
      limitingSaddleAmplitude q * w ^ (q - 2) / 2 := by
  calc
    _ = q * ∫ u : ℝ in Ioi 0, u ^ (q - 1) / (u ^ 2 + w ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      simp only [div_eq_mul_inv, mul_assoc]
    _ = _ := by
      rw [integral_relaxationSaddleBeta hq hq₂ hw, limitingSaddleAmplitude]
      ring

/-- Source (7.23), in direct kernel-density form. -/
theorem integral_two_powerCounting_saddleProfile {q w : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hw : 0 < w) :
    (∫ u : ℝ in Ioi 0, 2 * ((q * u ^ (q - 1)) * ((u ^ 2 + w ^ 2)⁻¹))) =
      limitingSaddleAmplitude q * w ^ (q - 2) := by
  rw [integral_const_mul, integral_powerCounting_saddleProfile hq hq₂ hw]
  ring

end InfiniteDyson
