module

public import MatrixBMDrift.ScaleSpeedFlux
public import MatrixBMDrift.FellerCompatibility
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import InterlacingDiffusions.Stochastic.FellerUpperFiniteBounds






@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MatrixBMDrift

private theorem speedDensity_pos_of_pos {a b : ℝ → ℝ} {x : ℝ} (ha : 0 < a x) :
    0 < speedDensity a b x := inv_pos.mpr (mul_pos ha (scaleDensity_pos a b x))

/-- The transformed speed--scale product depends on a single eigenfunction ratio. -/
theorem wideDrift_speed_scale_product {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    speedDensity a (wideDrift a b ψ) y * scaleDensity a (wideDrift a b ψ) x =
      (speedDensity a b y * scaleDensity a b x) * (ψ y / ψ x)^2 := by
  rw [speedDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb
      (fun z hz => (hapos z hz).ne') hψ hψpos hy,
    scaleDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb
      (fun z hz => (hapos z hz).ne') hψ hψpos hx]
  field_simp [(hψpos 1 (by norm_num)).ne', (hψpos x hx).ne']

theorem wideDrift_speed_scale_le {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    speedDensity a (wideDrift a b ψ) y * scaleDensity a (wideDrift a b ψ) x ≤
      speedDensity a b y * scaleDensity a b x := by
  rw [wideDrift_speed_scale_product ha hb hapos hψ hψpos hx hy]
  have hr : 0 ≤ ψ y / ψ x ∧ ψ y / ψ x ≤ 1 :=
    ⟨div_nonneg (hψpos y hy).le (hψpos x hx).le,
      (div_le_one (hψpos x hx)).mpr (hψmono hy hx hyx)⟩
  have hr2 : (ψ y / ψ x)^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  exact mul_le_of_le_one_right
    (mul_nonneg (speedDensity_pos_of_pos (hapos y hy)).le (scaleDensity_pos a b x).le) hr2

theorem wideDrift_speed_scale_ge {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    speedDensity a b y * scaleDensity a b x ≤
      speedDensity a (wideDrift a b ψ) y * scaleDensity a (wideDrift a b ψ) x := by
  rw [wideDrift_speed_scale_product ha hb hapos hψ hψpos hx hy]
  have hr : 1 ≤ ψ y / ψ x :=
    (one_le_div (hψpos x hx)).mpr (hψmono hx hy hxy)
  have hr2 : 1 ≤ (ψ y / ψ x)^2 := by nlinarith
  exact le_mul_of_one_le_right
    (mul_nonneg (speedDensity_pos_of_pos (hapos y hy)).le (scaleDensity_pos a b x).le) hr2

theorem wideDrift_left_entrance_integral_le {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0)) :
    endpointIntegral true (speedDensity a (wideDrift a b ψ))
      (scaleDensity a (wideDrift a b ψ)) ≤
      endpointIntegral true (speedDensity a b) (scaleDensity a b) := by
  unfold endpointIntegral
  simp only [ite_true]
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro y hy
  rw [← ENNReal.ofReal_mul (speedDensity_pos_of_pos (b := wideDrift a b ψ) (hapos y hy.1)).le,
    ← ENNReal.ofReal_mul (speedDensity_pos_of_pos (b := b) (hapos y hy.1)).le]
  exact ENNReal.ofReal_le_ofReal (wideDrift_speed_scale_le ha hb hapos hψ hψpos hψmono
    hx.1 hy.1 hy.2.le)

theorem wideDrift_right_natural_integral_ge {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0)) :
    endpointIntegral false (speedDensity a b) (scaleDensity a b) ≤
      endpointIntegral false (speedDensity a (wideDrift a b ψ))
        (scaleDensity a (wideDrift a b ψ)) := by
  unfold endpointIntegral
  simp only [Bool.false_eq_true, ite_false]
  apply setLIntegral_mono' measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro y hy
  have hy0 := hx0.trans hy
  rw [← ENNReal.ofReal_mul (speedDensity_pos_of_pos (b := b) (hapos y hy0)).le,
    ← ENNReal.ofReal_mul (speedDensity_pos_of_pos (b := wideDrift a b ψ) (hapos y hy0)).le]
  exact ENNReal.ofReal_le_ofReal (wideDrift_speed_scale_ge ha hb hapos hψ hψpos hψmono
    hx0 hy0 hy.le)

theorem wideDrift_scale_mass_zero {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0))
    (hboundary : EntranceZeroNaturalInfinity a b) {x : ℝ} (hx : 0 < x) :
    (∫⁻ y in Ioo 0 x, ENNReal.ofReal (scaleDensity a (wideDrift a b ψ) y)) = ∞ := by
  have hs := scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
    ha hb (fun z hz => (hapos z hz).ne')
  have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
    ha hb (fun z hz => (hapos z hz).ne')
  have hmass := (entranceEndpoint_masses (y := min x 1) hs hm
    (fun z _ => scaleDensity_pos a b z)
    hboundary.2.1 hboundary.1 (lt_min hx zero_lt_one)).2
  apply top_le_iff.mp
  calc
    ∞ = ∫⁻ y in Ioo 0 (min x 1), ENNReal.ofReal (scaleDensity a b y) := hmass.symm
    _ ≤ ∫⁻ y in Ioo 0 (min x 1), ENNReal.ofReal (scaleDensity a (wideDrift a b ψ) y) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      rw [scaleDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb
        (fun z hz => (hapos z hz).ne') hψ hψpos hy.1]
      have hr : 1 ≤ ψ 1 / ψ y := (one_le_div (hψpos y hy.1)).mpr
        (hψmono hy.1 (by norm_num) (hy.2.trans_le (min_le_right x 1)).le)
      have hr2 : 1 ≤ (ψ 1 / ψ y)^2 := by nlinarith
      exact le_mul_of_one_le_right (scaleDensity_pos a b y).le hr2
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right (min_le_left x 1))

/-- Three endpoint tests in Lemma 4.7 follow from monotonicity alone;
the upper exit test is handled separately by a nonexplosion comparison. -/
theorem wideDrift_three_endpoint_tests {a b ψ : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0))
    (hboundary : EntranceZeroNaturalInfinity a b) :
    endpointIntegral true (scaleDensity a (wideDrift a b ψ))
        (speedDensity a (wideDrift a b ψ)) = ∞ ∧
      endpointIntegral true (speedDensity a (wideDrift a b ψ))
        (scaleDensity a (wideDrift a b ψ)) < ∞ ∧
      endpointIntegral false (speedDensity a (wideDrift a b ψ))
        (scaleDensity a (wideDrift a b ψ)) = ∞ := by
  refine ⟨?_, (wideDrift_left_entrance_integral_le ha hb hapos hψ hψpos hψmono).trans_lt
    hboundary.2.1, ?_⟩
  · unfold endpointIntegral
    simp only [ite_true]
    have heq : (∫⁻ x in Ioo (0 : ℝ) 1,
        (∫⁻ y in Ioo 0 x, ENNReal.ofReal (scaleDensity a (wideDrift a b ψ) y)) *
          ENNReal.ofReal (speedDensity a (wideDrift a b ψ) x)) =
        ∫⁻ _x in Ioo (0 : ℝ) 1, (∞ : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [wideDrift_scale_mass_zero ha hb hapos hψ hψpos hψmono hboundary hx.1,
        ENNReal.top_mul]
      simp [ENNReal.ofReal_eq_zero,
        not_le.mpr (speedDensity_pos_of_pos (b := wideDrift a b ψ) (hapos x hx.1))]
    rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  · apply top_le_iff.mp
    rw [← hboundary.2.2.2]
    exact wideDrift_right_natural_integral_ge ha hb hapos hψ hψpos hψmono

/-- A nonnegative generator and nonnegative initial derivative force increase
to the right, by monotonicity of the scale flux. -/
theorem monotoneOn_right_of_generator_nonneg {a b f : ℝ → ℝ}
    (R : InterlacingDiffusions.ScalarDiffusionRegularOn a b (Ioi 0))
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hL : ∀ x ≥ 1, 0 ≤ diffusionGenerator a b f x) (hd1 : 0 ≤ deriv f 1) :
    MonotoneOn f (Ici 1) := by
  let H := fun x => deriv f x / scaleDensity a b x
  have hHD (x : ℝ) (hx : 0 < x) :
      HasDerivAt H (diffusionGenerator a b f x * speedDensity a b x) x :=
    hasDerivAt_scaleFlux isOpen_Ioi ordConnected_Ioi (by norm_num)
      R.diffusion.continuousOn R.drift (fun z hz => (R.positive z hz).ne') hf hx
  have hHmono : MonotoneOn H (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hHD x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
    · intro x hx
      have hx' : 1 < x := by simpa only [interior_Ici, mem_Ioi] using hx
      exact (hHD x (zero_lt_one.trans hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 < x := by simpa only [interior_Ici, mem_Ioi] using hx
      rw [(hHD x (zero_lt_one.trans hx')).deriv]
      exact mul_nonneg (hL x hx'.le)
        (speedDensity_pos_of_pos (R.positive x (zero_lt_one.trans hx'))).le
  have hder (x : ℝ) (hx : 1 ≤ x) : 0 ≤ deriv f x := by
    have hH0 : 0 ≤ H 1 := div_nonneg hd1 (scaleDensity_pos a b 1).le
    have hHx : 0 ≤ H x := hH0.trans (hHmono (le_refl 1) hx hx)
    have hh := mul_nonneg hHx (scaleDensity_pos a b x).le
    simpa only [H, div_mul_cancel₀ _ (scaleDensity_ne_zero a b x)] using hh
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (hf.continuousOn.mono (fun x hx => zero_lt_one.trans_le hx))
  · intro x hx
    have hx' : 1 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    exact ((hf.contDiffAt (isOpen_Ioi.mem_nhds (zero_lt_one.trans hx'))).differentiableAt
      (by norm_num)).differentiableWithinAt
  · intro x hx
    have hx' : 1 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    exact hder x hx'.le

noncomputable def boundaryLyapunov (x : ℝ) : ℝ := Real.log x + x⁻¹ - 1

theorem boundaryLyapunov_contDiffOn : ContDiffOn ℝ 2 boundaryLyapunov (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono (fun x hx => by simpa using ne_of_gt hx)
  exact (hl.add (contDiffOn_id.inv (fun x hx => ne_of_gt hx))).sub contDiffOn_const

theorem hasDerivAt_boundaryLyapunov {x : ℝ} (hx : 0 < x) :
    HasDerivAt boundaryLyapunov ((x-1) / x^2) x := by
  convert ((Real.hasDerivAt_log hx.ne').add (hasDerivAt_inv hx.ne')).sub_const 1 using 1
  · funext y
    dsimp [boundaryLyapunov]
  · field_simp [hx.ne']
    ring

theorem iteratedDeriv_two_boundaryLyapunov {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 boundaryLyapunov x = (2-x) / x^3 := by
  have heq : deriv boundaryLyapunov =ᶠ[𝓝 x] fun y => y⁻¹ - (y^2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [(hasDerivAt_boundaryLyapunov hy).deriv]
    field_simp
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  have hd := (hasDerivAt_inv hx.ne').sub
    ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne'))
  convert hd.deriv using 1
  field_simp [hx.ne']
  ring

theorem diffusionGenerator_boundaryLyapunov_le {a b : ℝ → ℝ}
    (hapos : ∀ x > 0, 0 < a x) (hYW : YamadaWatanabe a b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ 1, diffusionGenerator a b boundaryLyapunov x ≤ K := by
  obtain ⟨ρ, C₁, C₂, _, _, _, _, hC₁, hC₂, ha, hb⟩ := hYW
  refine ⟨2*C₁ + |b 1| + C₂, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx2 : 0 < x^2 := pow_pos hx0 2
  have hx3 : 0 < x^3 := pow_pos hx0 3
  have ha' : a x ≤ C₁ * (1+x^2) := by
    simpa only [Real.sq_sqrt (hapos x hx0).le] using ha x hx0
  have hb' : b x ≤ |b 1| + C₂*(x-1) := by
    by_cases hx1 : x = 1
    · subst x
      simpa using le_abs_self (b 1)
    · have hh := (hb x 1 hx0 zero_lt_one hx1).2
      rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hh
      linarith [le_abs_self (b x - b 1), le_abs_self (b 1)]
  have hfp0 : 0 ≤ (x-1)/x^2 := div_nonneg (sub_nonneg.mpr hx) hx2.le
  have hfp : (x-1)/x^2 ≤ 1/x := by
    apply (div_le_div_iff₀ hx2 hx0).mpr
    nlinarith
  have hbx : b x ≤ (|b 1|+C₂)*x := by
    nlinarith [mul_nonneg (abs_nonneg (b 1)) (sub_nonneg.mpr hx)]
  have hfirst : b x * ((x-1)/x^2) ≤ |b 1|+C₂ := by
    calc
      _ ≤ ((|b 1|+C₂)*x) * ((x-1)/x^2) := mul_le_mul_of_nonneg_right hbx hfp0
      _ ≤ ((|b 1|+C₂)*x) * (1/x) := mul_le_mul_of_nonneg_left hfp (by positivity)
      _ = _ := by field_simp
  have hfdd : (2-x)/x^3 ≤ 1/x^2 := by
    apply (div_le_div_iff₀ hx3 hx2).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have hsecond : a x * ((2-x)/x^3) ≤ 2*C₁ := by
    calc
      _ ≤ a x * (1/x^2) := mul_le_mul_of_nonneg_left hfdd (hapos x hx0).le
      _ = a x / x^2 := by ring
      _ ≤ (C₁*(1+x^2)) / x^2 := div_le_div_of_nonneg_right ha' hx2.le
      _ ≤ 2*C₁ := by
        apply (div_le_iff₀ hx2).mpr
        have hsquare : 1 ≤ x^2 := by nlinarith
        nlinarith [mul_nonneg hC₁ (sub_nonneg.mpr hsquare)]
  rw [diffusionGenerator, iteratedDeriv_two_boundaryLyapunov hx0,
    (hasDerivAt_boundaryLyapunov hx0).deriv]
  linarith

/-- A generator upper bound compares a normalized C² test with the actual
Feller potential, by the scale-flux maximum principle. -/
theorem le_fellerPotential_of_generator_le {a b f : ℝ → ℝ}
    (R : InterlacingDiffusions.ScalarDiffusionRegularOn a b (Ioi 0))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hf1 : f 1 = 0) (hdf1 : deriv f 1 = 0)
    (K : ℝ) (hL : ∀ x ≥ 1, diffusionGenerator a b f x ≤ K)
    {x : ℝ} (hx : 1 ≤ x) :
    f x ≤ K * InterlacingDiffusions.scalarFellerPotential a b 1 1 1 x := by
  let P := InterlacingDiffusions.scalarFellerPotential a b 1 1 1
  let g := fun y => K * P y - f y
  have hp : ContDiffOn ℝ 2 P (Ioi 0) :=
    R.fellerPotential_contDiffOn zero_lt_one zero_lt_one zero_lt_one
  have hkp : ContDiffOn ℝ 2 (fun y => K * P y) (Ioi 0) := contDiffOn_const.mul hp
  have hg : ContDiffOn ℝ 2 g (Ioi 0) := hkp.sub hf
  have hpL (y : ℝ) (hy : 0 < y) : diffusionGenerator a b P y = 1 := by
    simpa only [diffusionGenerator, InterlacingDiffusions.scalarDiffusionGenerator,
      iteratedDeriv_succ, iteratedDeriv_zero] using
      R.fellerPotential_generator (c := 1) (k := 1) (x := 1)
        zero_lt_one zero_lt_one zero_lt_one hy
  have hgL (y : ℝ) (hy : 1 ≤ y) : 0 ≤ diffusionGenerator a b g y := by
    have hy0 := zero_lt_one.trans_le hy
    have hpAt := hp.contDiffAt (isOpen_Ioi.mem_nhds hy0)
    have hfAt := hf.contDiffAt (isOpen_Ioi.mem_nhds hy0)
    have hkAt : ContDiffAt ℝ 2 (fun z => K * P z) y := contDiffAt_const.mul hpAt
    have hlin : diffusionGenerator a b g y =
        K * diffusionGenerator a b P y - diffusionGenerator a b f y := by
      dsimp [g, diffusionGenerator]
      rw [iteratedDeriv_fun_sub hkAt hfAt, iteratedDeriv_const_mul_field,
        deriv_fun_sub (hkAt.differentiableAt (by norm_num)) (hfAt.differentiableAt (by norm_num)),
        deriv_const_mul_field]
      ring
    rw [hlin, hpL y hy0, mul_one]
    exact sub_nonneg.mpr (hL y hy)
  have hg1 : g 1 = 0 := by
    simp [g, P, InterlacingDiffusions.scalarFellerPotential, hf1]
  have hgd1 : deriv g 1 = 0 := by
    dsimp [g]
    rw [deriv_fun_sub
      ((hkp.contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one)).differentiableAt (by norm_num))
      ((hf.contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one)).differentiableAt (by norm_num)),
      deriv_const_mul_field, (R.hasDerivAt_fellerPotential (c := 1) (k := 1) (x := 1) (z := 1)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one).deriv, hdf1]
    simp [InterlacingDiffusions.scalarFellerIntegrand]
  have hmono := monotoneOn_right_of_generator_nonneg R hg hgL (by rw [hgd1])
  have hh := hmono (le_refl 1) hx hx
  rw [hg1] at hh
  dsimp [g, P] at hh
  linarith

theorem boundaryLyapunov_unbounded (M : ℝ) :
    ∃ x ≥ 1, M < boundaryLyapunov x := by
  let x := Real.exp (max M 0 + 2)
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨x, hx, ?_⟩
  dsimp [boundaryLyapunov, x]
  rw [Real.log_exp]
  have hh : 0 ≤ (Real.exp (max M 0 + 2))⁻¹ := inv_nonneg.mpr (Real.exp_nonneg _)
  linarith [le_max_left M 0]

/-- Yamada--Watanabe growth and drift bounds force the literal upper exit
quadrature to diverge. The argument is entirely deterministic. -/
theorem endpointIntegral_right_exit_eq_top_of_yamada {a b : ℝ → ℝ}
    (R : InterlacingDiffusions.ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) :
    endpointIntegral false (scaleDensity a b) (speedDensity a b) = ∞ := by
  by_contra hne
  have hfin : InterlacingDiffusions.scalarFellerUpperSigma a b (Ioi 0) 1 1 1 < ∞ := by
    rw [(endpointIntegrals_eq_feller R).2.2.1]
    exact lt_top_iff_ne_top.mpr hne
  obtain ⟨K, hK, hL⟩ := diffusionGenerator_boundaryLyapunov_le R.positive hYW
  have hcomp (x : ℝ) (hx : 1 ≤ x) := le_fellerPotential_of_generator_le R
    boundaryLyapunov_contDiffOn (by simp [boundaryLyapunov])
    (by rw [(hasDerivAt_boundaryLyapunov zero_lt_one).deriv]; norm_num) K hL hx
  obtain ⟨x, hx, hlarge⟩ := boundaryLyapunov_unbounded
    (K * (InterlacingDiffusions.scalarFellerUpperSigma a b (Ioi 0) 1 1 1).toReal)
  have hpot := R.fellerPotential_le_upperSigma_toReal (c := 1) (k := 1) (q := 1)
    zero_lt_one zero_lt_one zero_lt_one (zero_lt_one.trans_le hx) hx hfin
  exact (not_le_of_gt hlarge) ((hcomp x hx).trans (mul_le_mul_of_nonneg_left hpot hK))

/-- Lemma 4.7 endpoint classification for an increasing positive C²
eigenfunction transform under the actual tilted Yamada--Watanabe bounds. -/
theorem entranceZeroNaturalInfinity_wideDrift {a b ψ : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x > 0, 0 < a x) (hψ : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψpos : ∀ x > 0, 0 < ψ x) (hψmono : MonotoneOn ψ (Ioi 0))
    (hboundary : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a (wideDrift a b ψ)) :
    EntranceZeroNaturalInfinity a (wideDrift a b ψ) := by
  have hwide : ContinuousOn (wideDrift a b ψ) (Ioi 0) := by
    unfold wideDrift
    exact hb.add (((continuousOn_const.mul ha.continuousOn).mul
      (hψ.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).div hψ.continuousOn
        (fun x hx => (hψpos x hx).ne'))
  let R : InterlacingDiffusions.ScalarDiffusionRegularOn a (wideDrift a b ψ) (Ioi 0) :=
    ⟨isOpen_Ioi, ordConnected_Ioi, ha, hapos, hwide⟩
  have hthree := wideDrift_three_endpoint_tests ha.continuousOn hb hapos hψ hψpos hψmono hboundary
  exact ⟨hthree.1, hthree.2.1, endpointIntegral_right_exit_eq_top_of_yamada R hYW, hthree.2.2⟩

 
theorem DiffusionFamily.HasSmoothCoefficients.entranceZeroNaturalInfinity_wideDrift
    {D : DiffusionFamily} (hcoef : D.HasSmoothCoefficients) {θ : ℝ}
    (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) (hI : D.interval = Ioi 0)
    (hboundary : EntranceZeroNaturalInfinity D.a D.b)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction θ))) :
    EntranceZeroNaturalInfinity D.a (wideDrift D.a D.b (D.eigenfunction θ)) := by
  have ha := hcoef.2.1
  have hb := hcoef.2.2.1
  have hapos := hcoef.2.2.2
  rw [hI] at ha hb hapos
  have hψ := (hθ.eigenfunction_smooth_generator_on hθ0 isOpen_Ioi hI.ge).1
  have hmono := DiffusionFamily.IsAdmissibleAt.eigenfunction_monotoneOn hθ0 hθ
  rw [hI] at hmono
  exact MatrixBMDrift.entranceZeroNaturalInfinity_wideDrift (ha.of_le (by norm_num))
    hb.continuousOn hapos hψ (fun x hx => hθ.2.2.1 x (hI.ge hx)) hmono hboundary hYW

/-- The checked primal and induced-dual Feller inputs needed by both widths
of the Section 4 interlacing construction. -/
theorem DiffusionFamily.HasSmoothCoefficients.wideDrift_interlacing_boundary_bounds
    {D : DiffusionFamily} (hcoef : D.HasSmoothCoefficients) {θ : ℝ}
    (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) (hI : D.interval = Ioi 0)
    (hboundary : EntranceZeroNaturalInfinity D.a D.b)
    (hYW : YamadaWatanabe D.a (wideDrift D.a D.b (D.eigenfunction θ))) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    InterlacingDiffusions.scalarFellerLowerSigma D.a bθ (Ioi 0) 1 1 1 = ∞ ∧
    InterlacingDiffusions.scalarFellerUpperSigma D.a bθ (Ioi 0) 1 1 1 = ∞ ∧
    InterlacingDiffusions.scalarFellerLowerN D.a (fun x => deriv D.a x - bθ x)
      (Ioi 0) 1 (1 / (D.a 1 * 1)) 1 = ∞ ∧
    InterlacingDiffusions.scalarFellerUpperSigma D.a (fun x => deriv D.a x - bθ x)
      (Ioi 0) 1 (1 / (D.a 1 * 1)) 1 = ∞ :=
  (hcoef.entranceZeroNaturalInfinity_wideDrift hθ hθ0 hI hboundary hYW).interlacing_nonregular_bounds
    (hcoef.wideDrift_regularOn hθ hθ0 hI)

end MatrixBMDrift
