module

public import MatrixBMDrift.WideBesselCoefficients
public import MatrixBMDrift.ScaleSpeedFlux
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Explicit scale and speed bounds for the squared-Bessel coefficients in
arXiv:2107.05028v2, Section 4.3. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MatrixBMDrift

theorem scaleDensity_bessel {ν x : ℝ} (hx : 0 < x) :
    scaleDensity (fun y => 2 * y) (fun _ => 2 * (ν + 1)) x = x ^ (-ν - 1) := by
  unfold scaleDensity
  have heq : (fun y : ℝ => 2 * (ν + 1) / (2 * y)) =
      (fun y : ℝ => (ν + 1) * y⁻¹) := by
    funext y
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) hx]
  rw [div_one, Real.rpow_def_of_pos hx]
  congr 1
  ring

theorem speedDensity_bessel {ν x : ℝ} (hx : 0 < x) :
    speedDensity (fun y => 2 * y) (fun _ => 2 * (ν + 1)) x = (1 / 2) * x ^ ν := by
  rw [speedDensity, scaleDensity_bessel hx,
    show -ν - 1 = -(ν + 1) by ring, Real.rpow_neg hx.le,
    Real.rpow_add hx, Real.rpow_one]
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx ν).ne']

theorem scaleDensity_wideBessel {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 < x) :
    scaleDensity (fun y => 2 * y)
      (wideDrift (fun y => 2 * y) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) x =
      x ^ (-ν - 1) * (besselPhi ν rate 1 / besselPhi ν rate x)^2 := by
  rw [scaleDensity_wideDrift (a := fun y => 2 * y) (b := fun _ => 2 * (ν + 1))
    isOpen_Ioi ordConnected_Ioi
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by fun_prop)
    continuousOn_const (fun y hy => (mul_pos (by norm_num : (0 : ℝ) < 2) hy).ne')
    ((contDiff_besselPhi hν rate).of_le (by simp)).contDiffOn
    (fun y hy => besselPhi_pos hν hrate hy.le) hx,
    scaleDensity_bessel hx]

theorem speedDensity_wideBessel {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 < x) :
    speedDensity (fun y => 2 * y)
      (wideDrift (fun y => 2 * y) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) x =
      (besselPhi ν rate x / besselPhi ν rate 1)^2 * ((1 / 2) * x ^ ν) := by
  rw [speedDensity_wideDrift (a := fun y => 2 * y) (b := fun _ => 2 * (ν + 1))
    isOpen_Ioi ordConnected_Ioi
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by fun_prop)
    continuousOn_const (fun y hy => (mul_pos (by norm_num : (0 : ℝ) < 2) hy).ne')
    ((contDiff_besselPhi hν rate).of_le (by simp)).contDiffOn
    (fun y hy => besselPhi_pos hν hrate hy.le) hx,
    speedDensity_bessel hx]

theorem bessel_scale_mass_zero {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) = ∞ := by
  have heq : (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) =
      ∫⁻ y in Ioo 0 x, ENNReal.ofReal (y ^ (-ν - 1)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [scaleDensity_bessel hy.1]
  rw [heq]
  by_contra hfinite
  have hc : ContinuousOn (fun y : ℝ => y ^ (-ν - 1)) (Ioo 0 x) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl hy.1.ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] (fun y : ℝ => y ^ (-ν - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact Real.rpow_nonneg hy.1.le _
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hc.aestronglyMeasurable measurableSet_Ioo) hn).mp hfinite
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hx).mp hi
  linarith

private theorem bessel_speed_integral_zero {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) =
        ENNReal.ofReal ((1 / 2) * x ^ (ν + 1) / (ν + 1)) := by
  have heq : (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) =
      ∫⁻ y in Ioo 0 x, ENNReal.ofReal ((1 / 2) * y ^ ν) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [speedDensity_bessel hy.1]
  rw [heq]
  have hi : IntegrableOn (fun y : ℝ => (1 / 2) * y ^ ν) (Ioo 0 x) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr (by linarith)).const_mul (1 / 2)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] (fun y : ℝ => (1 / 2) * y ^ ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul]
  have hr := integral_rpow (a := 0) (b := x) (r := ν) (Or.inl (by linarith : -1 < ν))
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    Real.zero_rpow (by linarith : ν + 1 ≠ 0), sub_zero] at hr
  rw [hr]
  congr 1
  ring

theorem bessel_entrance_integral_finite {ν : ℝ} (hν : 0 ≤ ν) :
    endpointIntegral true
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)))
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1))) < ∞ := by
  unfold endpointIntegral
  simp only [ite_true]
  have heq : (∫⁻ x in Ioo (0 : ℝ) 1,
      (∫⁻ y in Ioo 0 x, ENNReal.ofReal
        (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y)) *
        ENNReal.ofReal (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) x)) =
      ∫⁻ _x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 / 2) / (ν + 1)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [bessel_speed_integral_zero hν hx.1, scaleDensity_bessel hx.1,
      ← ENNReal.ofReal_mul (div_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)) (by linarith))]
    congr 1
    rw [show -ν - 1 = -(ν + 1) by ring, Real.rpow_neg hx.1.le]
    field_simp [(Real.rpow_pos_of_pos hx.1 (ν + 1)).ne']
  rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private theorem endpointIntegral_left_eq_top_of_mass {f g : ℝ → ℝ}
    (hf : ∀ x > 0, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (f y)) = ∞)
    (hg : ∀ x > 0, 0 < g x) : endpointIntegral true f g = ∞ := by
  unfold endpointIntegral
  simp only [ite_true]
  have heq : (∫⁻ x in Ioo (0 : ℝ) 1,
      (∫⁻ y in Ioo 0 x, ENNReal.ofReal (f y)) * ENNReal.ofReal (g x)) =
      ∫⁻ _x in Ioo (0 : ℝ) 1, (∞ : ℝ≥0∞) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [hf x hx.1, ENNReal.top_mul]
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (hg x hx.1)]
  rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

theorem bessel_exit_integral_infinite {ν : ℝ} (hν : 0 ≤ ν) :
    endpointIntegral true
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)))
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1))) = ∞ := by
  apply endpointIntegral_left_eq_top_of_mass (fun x hx => bessel_scale_mass_zero hν hx)
  intro x hx
  rw [speedDensity_bessel hx]
  positivity

theorem besselPhi_monotone {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    MonotoneOn (besselPhi ν rate) (Ici 0) := by
  by_cases hr : rate = 0
  · subst rate
    intro x hx y hy hxy
    simp only [besselPhi_zero]
    exact le_rfl
  · exact (strictMonoOn_besselPhi hν (lt_of_le_of_ne hrate (Ne.symm hr))).monotoneOn

theorem wideBessel_scale_mass_zero {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 < x) :
    (∫⁻ y in Ioo 0 x, ENNReal.ofReal
      (scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) y)) = ∞ := by
  apply top_le_iff.mp
  calc
    ∞ = ∫⁻ y in Ioo 0 (min x 1), ENNReal.ofReal
        (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y) :=
      (bessel_scale_mass_zero hν (lt_min hx (by norm_num))).symm
    _ ≤ ∫⁻ y in Ioo 0 (min x 1), ENNReal.ofReal
        (scaleDensity (fun z => 2 * z)
          (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) y) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      rw [scaleDensity_bessel hy.1, scaleDensity_wideBessel hν hrate hy.1]
      have hmono := besselPhi_monotone hν hrate hy.1.le (by norm_num : (1 : ℝ) ∈ Ici 0)
        (hy.2.trans_le (min_le_right x 1)).le
      have hp := besselPhi_pos hν hrate hy.1.le
      have hratio : 1 ≤ besselPhi ν rate 1 / besselPhi ν rate y :=
        (one_le_div hp).mpr hmono
      have hsquare : 1 ≤ (besselPhi ν rate 1 / besselPhi ν rate y)^2 := by nlinarith
      exact le_mul_of_one_le_right (Real.rpow_nonneg hy.1.le _) hsquare
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left x 1))

theorem wideBessel_exit_integral_infinite {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    endpointIntegral true
      (scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)))
      (speedDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate))) = ∞ := by
  apply endpointIntegral_left_eq_top_of_mass (fun x hx => wideBessel_scale_mass_zero hν hrate hx)
  intro x hx
  unfold speedDensity
  exact inv_pos.mpr (mul_pos (by positivity) (scaleDensity_pos _ _ _))

private theorem wideBessel_speed_scale_le {ν rate x y : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    speedDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) y *
      scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) x ≤
      speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) y *
        scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)) x := by
  rw [speedDensity_wideBessel hν hrate hy, scaleDensity_wideBessel hν hrate hx,
    speedDensity_bessel hy, scaleDensity_bessel hx]
  have hp₁ := besselPhi_pos hν hrate (by norm_num : (0 : ℝ) ≤ 1)
  have hpx := besselPhi_pos hν hrate hx.le
  have hpy := besselPhi_pos hν hrate hy.le
  have hm := besselPhi_monotone hν hrate hy.le hx.le hyx
  have hr : 0 ≤ besselPhi ν rate y / besselPhi ν rate x ∧
      besselPhi ν rate y / besselPhi ν rate x ≤ 1 :=
    ⟨div_nonneg hpy.le hpx.le, (div_le_one hpx).mpr hm⟩
  have hr₂ : (besselPhi ν rate y / besselPhi ν rate x)^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have heq : (besselPhi ν rate y / besselPhi ν rate 1)^2 * ((1 / 2) * y ^ ν) *
      (x ^ (-ν - 1) * (besselPhi ν rate 1 / besselPhi ν rate x)^2) =
      ((1 / 2) * y ^ ν * x ^ (-ν - 1)) *
        (besselPhi ν rate y / besselPhi ν rate x)^2 := by
    field_simp [hp₁.ne', hpx.ne']
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) hr₂

theorem wideBessel_entrance_integral_finite {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    endpointIntegral true
      (speedDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)))
      (scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate))) < ∞ := by
  apply lt_of_le_of_lt _ (bessel_entrance_integral_finite hν)
  unfold endpointIntegral
  simp only [ite_true]
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro y hy
  rw [← ENNReal.ofReal_mul (by
      unfold speedDensity
      exact inv_nonneg.mpr (mul_nonneg (by linarith [hy.1]) (scaleDensity_pos _ _ _).le)),
    ← ENNReal.ofReal_mul (by
      unfold speedDensity
      exact inv_nonneg.mpr (mul_nonneg (by linarith [hy.1]) (scaleDensity_pos _ _ _).le))]
  exact ENNReal.ofReal_le_ofReal (wideBessel_speed_scale_le hν hrate hx.1 hy.1 hy.2.le)

private theorem lintegral_const_div_two_mul_Ioi_eq_top {c : ℝ} (hc : 0 < c) :
    (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (c / (2 * x))) = ∞ := by
  by_contra hfinite
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun x : ℝ => c / (2 * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact div_nonneg hc.le (by have hh : 1 < x := hx; linarith)
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_const.div (measurable_const.mul measurable_id)).aestronglyMeasurable) hn).mp hfinite
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi 1) := by
    have hs : (2 / c) * c * (2 : ℝ)⁻¹ = 1 := by field_simp
    have hfun : (fun x : ℝ => x⁻¹) = (fun x : ℝ => (2 / c) * (c / (2 * x))) := by
      funext x
      simp only [div_eq_mul_inv, mul_inv_rev] at hs ⊢
      linear_combination -x⁻¹ * hs
    rw [hfun]
    exact hi.const_mul (2 / c)
  exact not_integrableOn_Ioi_inv hinv

private theorem scaleDensity_local_lower {a b : ℝ → ℝ} {K x y : ℝ}
    (hf : ContinuousOn (fun z => b z / a z) (Ioi 0)) (hK : 0 ≤ K)
    (hbound : ∀ z ≥ 1, b z / a z ≤ K) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    Real.exp (-K) * scaleDensity a b x ≤ scaleDensity a b y := by
  have hxpos : 0 < x := by linarith
  have h1x : IntervalIntegrable (fun z => b z / a z) volume 1 x :=
    (hf.mono (ordConnected_Ioi.uIcc_subset (by norm_num : (1 : ℝ) ∈ Ioi 0) hxpos)).intervalIntegrable
  have hxyi : IntervalIntegrable (fun z => b z / a z) volume x y :=
    (hf.mono (ordConnected_Ioi.uIcc_subset hxpos (hxpos.trans_le hxy))).intervalIntegrable
  have hi : (∫ z in x..y, b z / a z) ≤ K := by
    have hh := intervalIntegral.integral_mono_on hxy hxyi
      (intervalIntegrable_const (c := K)) (fun z hz => hbound z (hx.trans hz.1))
    rw [intervalIntegral.integral_const] at hh
    simp only [smul_eq_mul] at hh
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hy)]
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1x hxyi
  unfold scaleDensity
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

private theorem endpointIntegral_right_scale_infinite {b : ℝ → ℝ} {K : ℝ}
    (hf : ContinuousOn (fun z => b z / (2 * z)) (Ioi 0)) (hK : 0 ≤ K)
    (hbound : ∀ z ≥ 1, b z / (2 * z) ≤ K) :
    endpointIntegral false (scaleDensity (fun z => 2 * z) b)
      (speedDensity (fun z => 2 * z) b) = ∞ := by
  unfold endpointIntegral
  simp only [Bool.false_eq_true, ite_false]
  have hlower : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-K) / (2 * x))) ≤
      ∫⁻ x in Ioi (1 : ℝ),
        (∫⁻ y in Ioi x, ENNReal.ofReal (scaleDensity (fun z => 2 * z) b y)) *
          ENNReal.ofReal (speedDensity (fun z => 2 * z) b x) := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := by have hh : 1 < x := hx; linarith
    have hinner : ENNReal.ofReal (Real.exp (-K) * scaleDensity (fun z => 2 * z) b x) ≤
        ∫⁻ y in Ioi x, ENNReal.ofReal (scaleDensity (fun z => 2 * z) b y) := by
      calc
        _ = ∫⁻ _y in Ioo x (x + 1),
            ENNReal.ofReal (Real.exp (-K) * scaleDensity (fun z => 2 * z) b x) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          simp
        _ ≤ ∫⁻ y in Ioo x (x + 1), ENNReal.ofReal (scaleDensity (fun z => 2 * z) b y) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro y hy
          exact ENNReal.ofReal_le_ofReal (scaleDensity_local_lower hf hK hbound hx.le hy.1.le hy.2.le)
        _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
    have heq : (Real.exp (-K) * scaleDensity (fun z => 2 * z) b x) *
        speedDensity (fun z => 2 * z) b x = Real.exp (-K) / (2 * x) := by
      unfold speedDensity
      field_simp [hxpos.ne', scaleDensity_ne_zero (fun z => 2 * z) b x]
    rw [← heq, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (scaleDensity_pos _ _ _).le)]
    exact mul_le_mul' hinner le_rfl
  rw [lintegral_const_div_two_mul_Ioi_eq_top (Real.exp_pos _)] at hlower
  exact top_le_iff.mp hlower

private theorem endpointIntegral_right_speed_infinite_of_lower {s m : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hm : ∀ x ≥ 1, c ≤ m x) (hs : ∀ x > 1, 0 < s x) :
    endpointIntegral false m s = ∞ := by
  have hinner (x : ℝ) (hx : 1 < x) : (∫⁻ y in Ioi x, ENNReal.ofReal (m y)) = ∞ := by
    apply top_le_iff.mp
    calc
      ∞ = ∫⁻ _y in Ioi x, ENNReal.ofReal c := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi
        (fun y hy => ENNReal.ofReal_le_ofReal (hm y (hx.trans hy).le))
  unfold endpointIntegral
  simp only [Bool.false_eq_true, ite_false]
  have heq : (∫⁻ x in Ioi (1 : ℝ),
      (∫⁻ y in Ioi x, ENNReal.ofReal (m y)) * ENNReal.ofReal (s x)) =
      ∫⁻ _x in Ioi (1 : ℝ), (∞ : ℝ≥0∞) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [hinner x hx, ENNReal.top_mul]
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (hs x hx)]
  rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
  simp

theorem bessel_natural_scale_integral_infinite {ν : ℝ} (hν : 0 ≤ ν) :
    endpointIntegral false
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)))
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1))) = ∞ := by
  apply endpointIntegral_right_scale_infinite (K := ν + 1)
  · exact continuousOn_const.div (by fun_prop)
      (fun x hx => (mul_pos (by norm_num : (0 : ℝ) < 2) hx).ne')
  · linarith
  · intro x hx
    have hxpos : 0 < x := by linarith
    apply (div_le_iff₀ (show 0 < 2 * x by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ ν + 1 by linarith) (sub_nonneg.mpr hx)]

theorem bessel_natural_speed_integral_infinite {ν : ℝ} (hν : 0 ≤ ν) :
    endpointIntegral false
      (speedDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1)))
      (scaleDensity (fun z => 2 * z) (fun _ => 2 * (ν + 1))) = ∞ := by
  apply endpointIntegral_right_speed_infinite_of_lower (c := 1 / 2) (by norm_num)
  · intro x hx
    rw [speedDensity_bessel (show 0 < x by linarith)]
    have h := Real.one_le_rpow hx hν
    linarith
  · intro x hx
    exact scaleDensity_pos _ _ _

/-- All four literal endpoint quadratures for the base squared-Bessel diffusion. -/
theorem entranceZeroNaturalInfinity_bessel {ν : ℝ} (hν : 0 ≤ ν) :
    EntranceZeroNaturalInfinity (fun x => 2 * x) (fun _ => 2 * (ν + 1)) :=
  ⟨bessel_exit_integral_infinite hν, bessel_entrance_integral_finite hν,
    bessel_natural_scale_integral_infinite hν, bessel_natural_speed_integral_infinite hν⟩

private theorem wideBessel_drift_continuousOn {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    ContinuousOn
      (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) (Ioi 0) := by
  have hD := (contDiff_besselPhi hν rate).continuous_deriv (by simp)
  unfold wideDrift
  apply continuousOn_const.add
  have ha : ContinuousOn (fun x : ℝ => 2 * (2 * x)) (Ioi 0) := by fun_prop
  exact (ha.mul hD.continuousOn).div (contDiff_besselPhi hν rate).continuous.continuousOn
    (fun x hx => (besselPhi_pos hν hrate hx.le).ne')

private theorem wideBessel_drift_ratio_le {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 1 ≤ x) :
    wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) x / (2 * x) ≤
      ν + 1 + rate := by
  have hxpos : 0 < x := by linarith
  have hh := wideDrift_besselPhi_lipschitz hν hrate hxpos.le (le_refl 0)
  rw [wideDrift_besselPhi_eq hν rate 0] at hh
  simp only [besselLogSlope, mul_zero, zero_mul, add_zero, sub_zero, abs_of_pos hxpos] at hh
  have hu := le_abs_self
    (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) x - 2 * (ν + 1))
  apply (div_le_iff₀ (show 0 < 2 * x by positivity)).mpr
  nlinarith [mul_nonneg (show 0 ≤ ν + 1 by linarith) (sub_nonneg.mpr hx)]

theorem wideBessel_natural_scale_integral_infinite {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    endpointIntegral false
      (scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)))
      (speedDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate))) = ∞ := by
  apply endpointIntegral_right_scale_infinite (K := ν + 1 + rate)
  · exact (wideBessel_drift_continuousOn hν hrate).div (by fun_prop)
      (fun x hx => (mul_pos (by norm_num : (0 : ℝ) < 2) hx).ne')
  · linarith
  · exact fun x hx => wideBessel_drift_ratio_le hν hrate hx

theorem wideBessel_natural_speed_integral_infinite {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    endpointIntegral false
      (speedDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)))
      (scaleDensity (fun z => 2 * z)
        (wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate))) = ∞ := by
  apply endpointIntegral_right_speed_infinite_of_lower (c := 1 / 2) (by norm_num)
  · intro x hx
    have hxpos : 0 < x := by linarith
    rw [speedDensity_wideBessel hν hrate hxpos]
    have hmono := besselPhi_monotone hν hrate (by norm_num : (1 : ℝ) ∈ Ici 0) hxpos.le hx
    have hp := besselPhi_pos hν hrate (by norm_num : (0 : ℝ) ≤ 1)
    have hr : 1 ≤ besselPhi ν rate x / besselPhi ν rate 1 := (one_le_div hp).mpr hmono
    have hr₂ : 1 ≤ (besselPhi ν rate x / besselPhi ν rate 1)^2 := by nlinarith
    have hpow := Real.one_le_rpow hx hν
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * x ^ ν := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hr₂) hnonneg]
  · intro x hx
    exact scaleDensity_pos _ _ _

/-- The wide-sense squared-Bessel coefficients have entrance zero and natural
infinity, for the exact scale/speed normalization and endpoint tests. -/
theorem entranceZeroNaturalInfinity_wideBessel {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    EntranceZeroNaturalInfinity (fun x => 2 * x)
      (wideDrift (fun x => 2 * x) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) :=
  ⟨wideBessel_exit_integral_infinite hν hrate, wideBessel_entrance_integral_finite hν hrate,
    wideBessel_natural_scale_integral_infinite hν hrate, wideBessel_natural_speed_integral_infinite hν hrate⟩

end MatrixBMDrift
