module

public import InfiniteDyson.DenseSaddleVerticalPhaseGraph
public import InfiniteDyson.FiniteDysonContourIdentification

/-! Vertical-line movement for the finite dense polynomial integrand,
Assiotis–Li v1, (5.41). All vertical lines are oriented upward. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology Interval
namespace InfiniteDyson

/-- A point on the upward vertical line at real abscissa `r`. -/
def denseVerticalLinePoint (r s : ℝ) : ℂ := (r : ℂ) + Complex.I * (s : ℂ)

/-- The literal upward integral, including `dw=i ds`. -/
def denseVerticalLineIntegral (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  Complex.I * ∫ s : ℝ, f (denseVerticalLinePoint r s)

/-- Positively oriented rectangle: bottom, upward right, reversed top,
and downward left. -/
def denseVerticalRectangleIntegral (f : ℂ → ℂ) (l r R : ℝ) : ℂ :=
  finiteContourSegmentIntegral f (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint r (-R)) +
  finiteContourSegmentIntegral f (denseVerticalLinePoint r (-R)) (denseVerticalLinePoint r R) -
  finiteContourSegmentIntegral f (denseVerticalLinePoint l R) (denseVerticalLinePoint r R) -
  finiteContourSegmentIntegral f (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint l R)

private theorem dense_log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring

private theorem dense_log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z - Complex.log (-z) = -(Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, neg_zero, add_zero]
    ring

private theorem dense_segment_re (a b : ℂ) (q : ℝ) :
    (finiteContourSegment a b q).re = (1 - q) * a.re + q * b.re := by
  simp [finiteContourSegment, Complex.mul_re]
  ring

private theorem dense_segment_im (a b : ℂ) (q : ℝ) :
    (finiteContourSegment a b q).im = (1 - q) * a.im + q * b.im := by
  simp [finiteContourSegment, Complex.mul_im]
  ring

/-- Exact residue calculation on the finite rectangle. The entire
numerator is evaluated at the pole; no contour identity is assumed. -/
theorem denseVerticalRectangleIntegral_cauchy
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ} {l r R : ℝ}
    (hzr : z.re < r) (hzl : z.re ≠ l) (hR : |z.im| < R) :
    denseVerticalRectangleIntegral (fun w => F w / (w - z)) l r R =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F z *
        (if l < z.re then (1 : ℂ) else 0) := by
  obtain ⟨G, hG⟩ := exists_entire_divided_difference_primitive hF z
  let P := finiteCauchyPrimitive F G z (1 : ℂ)
  let Q := finiteCauchyPrimitive F G z (-1 : ℂ)
  have hright := finiteContourSegmentIntegral_cauchy hF z (1 : ℂ)
    (denseVerticalLinePoint r (-R)) (denseVerticalLinePoint r R) hG one_ne_zero (by
      intro q hq
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp only [one_mul, Complex.sub_re, dense_segment_re, denseVerticalLinePoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      nlinarith)
  have htop := finiteContourSegmentIntegral_cauchy hF z (1 : ℂ)
    (denseVerticalLinePoint l R) (denseVerticalLinePoint r R) hG one_ne_zero (by
      intro q hq
      apply Complex.mem_slitPlane_iff.mpr
      right
      simp only [one_mul, Complex.sub_im, dense_segment_im, denseVerticalLinePoint,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_add]
      have hh := (abs_lt.mp hR).2
      nlinarith)
  have hbottom := finiteContourSegmentIntegral_cauchy hF z (1 : ℂ)
    (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint r (-R)) hG one_ne_zero (by
      intro q hq
      apply Complex.mem_slitPlane_iff.mpr
      right
      simp only [one_mul, Complex.sub_im, dense_segment_im, denseVerticalLinePoint,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, zero_mul, mul_zero, one_mul, zero_add]
      have hh := (abs_lt.mp hR).1
      nlinarith)
  by_cases hleft : l < z.re
  · have hleftInt := finiteContourSegmentIntegral_cauchy hF z (-1 : ℂ)
      (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint l R) hG (by norm_num) (by
        intro q hq
        apply Complex.mem_slitPlane_iff.mpr
        left
        simp only [neg_one_mul, Complex.neg_re, Complex.sub_re, dense_segment_re, denseVerticalLinePoint,
          Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        nlinarith)
    have hlogTop := dense_log_sub_log_neg_pos
      (z := denseVerticalLinePoint l R - z) (by
        simp only [denseVerticalLinePoint, Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
          zero_mul, one_mul, zero_add]
        exact sub_pos.mpr (abs_lt.mp hR).2)
    have hlogBot := dense_log_sub_log_neg_neg
      (z := denseVerticalLinePoint l (-R) - z) (by
        simp only [denseVerticalLinePoint, Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_neg, Complex.neg_re,
          zero_mul, one_mul, zero_add]
        linarith [(abs_lt.mp hR).1])
    rw [denseVerticalRectangleIntegral, hright, htop, hbottom, hleftInt]
    simp only [hleft, ↓reduceIte, mul_one, finiteCauchyPrimitive, one_mul, neg_one_mul]
    push_cast
    linear_combination F z * hlogTop - F z * hlogBot
  · have hl : z.re < l := lt_of_le_of_ne (le_of_not_gt hleft) hzl
    have hleftInt := finiteContourSegmentIntegral_cauchy hF z (1 : ℂ)
      (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint l R) hG one_ne_zero (by
        intro q hq
        apply Complex.mem_slitPlane_iff.mpr
        left
        simp only [one_mul, Complex.sub_re, dense_segment_re, denseVerticalLinePoint,
          Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        nlinarith)
    rw [denseVerticalRectangleIntegral, hright, htop, hbottom, hleftInt]
    simp only [hleft, ↓reduceIte, mul_zero]
    ring

/-- Exact parameterization of a finite upward vertical segment. -/
theorem denseVerticalSegmentIntegral_eq (f : ℂ → ℂ) (r R : ℝ) :
    finiteContourSegmentIntegral f (denseVerticalLinePoint r (-R)) (denseVerticalLinePoint r R) =
      Complex.I * ∫ s in (-R)..R, f (denseVerticalLinePoint r s) := by
  have he (s : ℝ) : denseVerticalLinePoint r s = (r : ℂ) + (s : ℂ) * Complex.I := by
    unfold denseVerticalLinePoint
    ring
  rw [he, he, finiteContourSegmentIntegral_affine, intervalIntegral.integral_const_mul]
  apply congrArg (fun q : ℂ => Complex.I * q)
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [he]

/-- Exact real parameterization of a horizontal connector. -/
theorem denseHorizontalSegmentIntegral_eq (f : ℂ → ℂ) (l r s : ℝ) :
    finiteContourSegmentIntegral f (denseVerticalLinePoint l s) (denseVerticalLinePoint r s) =
      ∫ q in l..r, f (denseVerticalLinePoint q s) := by
  have he (q : ℝ) : denseVerticalLinePoint q s = Complex.I * (s : ℂ) + (q : ℂ) * 1 := by
    unfold denseVerticalLinePoint
    ring
  rw [he, he, finiteContourSegmentIntegral_affine]
  simp only [one_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  rw [he]

/-- Gaussian control on a vertical strip proves genuine integrability
on every vertical line separated in real part from the pole. -/
theorem integrable_denseVertical_cauchy_of_gaussian
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ} {r K κ : ℝ}
    (hr : r ≠ z.re) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hbound : ∀ s : ℝ, ‖F (denseVerticalLinePoint r s)‖ ≤ K * Real.exp (-κ * s ^ 2)) :
    Integrable (fun s : ℝ => F (denseVerticalLinePoint r s) / (denseVerticalLinePoint r s - z)) := by
  have hsep : 0 < |r - z.re| := abs_pos.mpr (sub_ne_zero.mpr hr)
  apply ((integrable_exp_neg_mul_sq hκ).const_mul (K / |r - z.re|)).mono'
  · have hFm := hF.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold denseVerticalLinePoint
    fun_prop
  · exact Eventually.of_forall (fun s => by
      have hnorm : |r - z.re| ≤ ‖denseVerticalLinePoint r s - z‖ := by
        simpa [denseVerticalLinePoint, Complex.sub_re, Complex.add_re, Complex.mul_re] using
          Complex.abs_re_le_norm (denseVerticalLinePoint r s - z)
      rw [norm_div]
      calc
        _ ≤ (K * Real.exp (-κ * s ^ 2)) / |r - z.re| :=
          div_le_div₀ (by positivity) (hbound s) hsep hnorm
        _ = _ := by ring)

/-- A horizontal connector at height separated from the pole is
uniformly Gaussian-small. -/
theorem norm_denseHorizontal_cauchy_le {F : ℂ → ℂ} {z : ℂ} {l r s K κ : ℝ}
    (hlr : l ≤ r) (hsep : 1 ≤ |s - z.im|) (hK : 0 ≤ K)
    (hbound : ∀ q ∈ Icc l r, ‖F (denseVerticalLinePoint q s)‖ ≤ K * Real.exp (-κ * s ^ 2)) :
    ‖finiteContourSegmentIntegral (fun w => F w / (w - z))
      (denseVerticalLinePoint l s) (denseVerticalLinePoint r s)‖ ≤
        (r - l) * K * Real.exp (-κ * s ^ 2) := by
  rw [denseHorizontalSegmentIntegral_eq]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := K * Real.exp (-κ * s ^ 2)) (f := fun q => F (denseVerticalLinePoint q s) /
      (denseVerticalLinePoint q s - z)) (by
        intro q hq
        have hq' : q ∈ Icc l r := by
          rw [uIoc_of_le hlr] at hq
          exact ⟨hq.1.le, hq.2⟩
        have hnorm : 1 ≤ ‖denseVerticalLinePoint q s - z‖ := hsep.trans (by
          simpa [denseVerticalLinePoint, Complex.sub_im, Complex.add_im, Complex.mul_im] using
            Complex.abs_im_le_norm (denseVerticalLinePoint q s - z))
        rw [norm_div]
        exact (div_le_self (norm_nonneg _) hnorm).trans (hbound q hq'))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hlr), mul_assoc, mul_comm, mul_left_comm] using hh

/-- The two horizontal sides vanish under the stated Gaussian strip
bound. This is the actual infinite-height rectangle limit. -/
theorem tendsto_denseHorizontal_cauchy_zero
    {F : ℂ → ℂ} {z : ℂ} {l r K κ : ℝ} (hlr : l ≤ r) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hbound : ∀ q ∈ Icc l r, ∀ s : ℝ,
      ‖F (denseVerticalLinePoint q s)‖ ≤ K * Real.exp (-κ * s ^ 2)) (sign : ℝ) (hsgn : |sign| = 1) :
    Tendsto (fun R : ℝ => finiteContourSegmentIntegral (fun w => F w / (w - z))
      (denseVerticalLinePoint l (sign * R)) (denseVerticalLinePoint r (sign * R))) atTop (𝓝 0) := by
  have hG : Tendsto (fun R : ℝ => (r - l) * K * Real.exp (-κ * R ^ 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun R : ℝ => κ * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop hκ
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul ((r - l) * K)
  apply squeeze_zero_norm' _ hG
  filter_upwards [eventually_ge_atTop (|z.im| + 1)] with R hR
  have hRp : 0 ≤ R := by linarith [abs_nonneg z.im]
  have hsep : 1 ≤ |sign * R - z.im| := by
    have hh : |sign * R| ≤ |sign * R - z.im| + |z.im| := by
      simpa only [sub_add_cancel] using abs_add_le (sign * R - z.im) z.im
    rw [abs_mul, hsgn, one_mul, abs_of_nonneg hRp] at hh
    linarith
  have hs2 : (sign * R) ^ 2 = R ^ 2 := by
    have hsign : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
    rw [mul_pow, hsign, one_mul]
  simpa only [hs2] using norm_denseHorizontal_cauchy_le hlr hsep hK
    (fun q hq => hbound q hq (sign * R))

/-- Upward right equals upward left plus the positive residue switch.
Entire numerators with the explicit Gaussian strip bound satisfy every
integrability and limiting premise used by the rectangle argument. -/
theorem denseVerticalLineIntegral_cauchy_shift_of_gaussian
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ} {l r K κ : ℝ}
    (hlr : l < r) (hzr : z.re < r) (hzl : z.re ≠ l) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hbound : ∀ q ∈ Icc l r, ∀ s : ℝ,
      ‖F (denseVerticalLinePoint q s)‖ ≤ K * Real.exp (-κ * s ^ 2)) :
    denseVerticalLineIntegral (fun w => F w / (w - z)) r =
      denseVerticalLineIntegral (fun w => F w / (w - z)) l +
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F z *
          (if l < z.re then (1 : ℂ) else 0) := by
  have hiL := integrable_denseVertical_cauchy_of_gaussian hF hzl.symm hK hκ
    (hbound l ⟨le_rfl, hlr.le⟩)
  have hiR := integrable_denseVertical_cauchy_of_gaussian hF hzr.ne' hK hκ
    (hbound r ⟨hlr.le, le_rfl⟩)
  have hL := (tendsto_centered_intervalIntegral hiL).const_mul Complex.I
  have hR := (tendsto_centered_intervalIntegral hiR).const_mul Complex.I
  have hTop := tendsto_denseHorizontal_cauchy_zero (z := z) hlr.le hK hκ hbound 1 (by norm_num)
  have hBottom := tendsto_denseHorizontal_cauchy_zero (z := z) hlr.le hK hκ hbound (-1) (by norm_num)
  have hLim := ((hBottom.add hR).sub hTop).sub hL
  have hEq : (fun R : ℝ =>
      finiteContourSegmentIntegral (fun w => F w / (w - z))
        (denseVerticalLinePoint l (-R)) (denseVerticalLinePoint r (-R)) +
      Complex.I * (∫ s in (-R)..R, F (denseVerticalLinePoint r s) / (denseVerticalLinePoint r s - z)) -
      finiteContourSegmentIntegral (fun w => F w / (w - z))
        (denseVerticalLinePoint l R) (denseVerticalLinePoint r R) -
      Complex.I * (∫ s in (-R)..R, F (denseVerticalLinePoint l s) / (denseVerticalLinePoint l s - z))) =ᶠ[atTop]
      (fun _ => (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F z *
        (if l < z.re then (1 : ℂ) else 0)) := by
    filter_upwards [eventually_gt_atTop |z.im|] with R hRad
    have hh := denseVerticalRectangleIntegral_cauchy hF hzr hzl hRad
    simpa only [denseVerticalRectangleIntegral, denseVerticalSegmentIntegral_eq] using hh
  have hConst := tendsto_const_nhds.congr' hEq.symm
  have hh := tendsto_nhds_unique (by
    simpa only [one_mul, neg_one_mul] using hLim) hConst
  dsimp only [denseVerticalLineIntegral]
  simp only [zero_add, sub_zero] at hh
  linear_combination hh

end InfiniteDyson
