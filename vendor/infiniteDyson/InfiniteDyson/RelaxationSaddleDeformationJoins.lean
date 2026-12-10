module

public import InfiniteDyson.RelaxationSaddleDeformation

/-! Quantitative joining-edge limit for Propositions 7.11 and 7.15.
A Gaussian bound on the actual meromorphic numerator implies the
explicit join limit used by the checked finite deformation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- One joining edge, parameterized using the actual old and new
endpoint heights. -/
def relaxationJoiningPoint (sign side R h r : ℝ) : ℂ :=
  finiteContourSegment
    (finiteContourClosingPoint side R (sign * (R / Real.sqrt 3)))
    (finiteContourClosingPoint side R h) r

/-- Cancellation of connector length against the Cauchy denominator.
The estimate is uniform in the imaginary crossing height `u`. -/
theorem norm_relaxationJoiningIntegral_le {F : ℂ → ℂ}
    {sign side R h B : ℝ} (hsign : |sign| = 1) (hside : |side| = 1)
    (hR : 0 < R) (hh : |h| ≤ R) (hB : 0 ≤ B) (u : ℝ)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, ‖F (relaxationJoiningPoint sign side R h r)‖ ≤ B) :
    ‖finiteContourSegmentIntegral (fun z => F z / (Complex.I * (u : ℂ) - z))
      (finiteContourClosingPoint side R (sign * (R / Real.sqrt 3)))
      (finiteContourClosingPoint side R h)‖ ≤
      (1 + (Real.sqrt 3)⁻¹) * B := by
  let a := finiteContourClosingPoint side R (sign * (R / Real.sqrt 3))
  let b := finiteContourClosingPoint side R h
  have hsr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : b - a = ((h - sign * (R / Real.sqrt 3) : ℝ) : ℂ) * Complex.I := by
    simp only [a, b, finiteContourClosingPoint]
    push_cast
    ring
  have hlen : ‖b - a‖ ≤ (1 + (Real.sqrt 3)⁻¹) * R := by
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    calc
      _ ≤ |h| + |sign * (R / Real.sqrt 3)| := by simpa only [Real.norm_eq_abs] using norm_sub_le h (sign * (R / Real.sqrt 3))
      _ = |h| + R / Real.sqrt 3 := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (div_pos hR hsr)]
      _ ≤ R + R / Real.sqrt 3 := by linarith
      _ = _ := by ring
  have hbound : ∀ r ∈ uIoc (0 : ℝ) 1,
      ‖(b - a) * (F (finiteContourSegment a b r) /
        (Complex.I * (u : ℂ) - finiteContourSegment a b r))‖ ≤
      (1 + (Real.sqrt 3)⁻¹) * B := by
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      simp only [uIoc_of_le zero_le_one, mem_Ioc] at hr
      exact ⟨hr.1.le, hr.2⟩
    have hreal : |(Complex.I * (u : ℂ) - finiteContourSegment a b r).re| = R := by
      simp only [finiteContourSegment, a, b, finiteContourClosingPoint, Complex.sub_re,
        Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_self, mul_one,
        zero_sub, add_zero, abs_neg, abs_mul, hside, one_mul, abs_of_pos hR]
    have hsep : R ≤ ‖Complex.I * (u : ℂ) - finiteContourSegment a b r‖ := by
      rw [← hreal]
      exact Complex.abs_re_le_norm _
    have hInv : ‖(Complex.I * (u : ℂ) - finiteContourSegment a b r)⁻¹‖ ≤ R⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hR hsep
    rw [norm_mul, div_eq_mul_inv, norm_mul]
    calc
      _ ≤ ((1 + (Real.sqrt 3)⁻¹) * R) * (B * R⁻¹) :=
        mul_le_mul hlen (mul_le_mul (hF r hr') hInv (norm_nonneg _) hB)
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [finiteContourSegmentIntegral, a, b, sub_zero, abs_one, mul_one] using hi

/-- Gaussian decay of the numerator on both actual connectors suffices
for their vanishing, uniformly in the fixed crossing height. -/
theorem tendsto_relaxationContourJoins_of_gaussian {F : ℂ → ℂ}
    {sign h c B : ℝ} (hsign : |sign| = 1) (hc : 0 < c) (hB : 0 ≤ B) (u : ℝ)
    (hF : ∀ᶠ R : ℝ in atTop, ∀ side ∈ ({-1, 1} : Finset ℝ),
      ∀ r ∈ Icc (0 : ℝ) 1,
        ‖F (relaxationJoiningPoint sign side R h r)‖ ≤ B * Real.exp (-c * R ^ 2)) :
    Tendsto (fun R : ℝ => relaxationContourJoins
      (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R h) atTop (𝓝 0) := by
  have hgauss : Tendsto (fun R : ℝ => 2 * (1 + (Real.sqrt 3)⁻¹) * B *
      Real.exp (-c * R ^ 2)) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun R : ℝ => c * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hc
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpoly).const_mul (2 * (1 + (Real.sqrt 3)⁻¹) * B)
  apply squeeze_zero_norm' _ hgauss
  filter_upwards [hF, eventually_gt_atTop (max 0 |h|)] with R hFR hR
  have hRp : 0 < R := (le_max_left _ _).trans_lt hR
  have hhR : |h| ≤ R := ((le_max_right _ _).trans_lt hR).le
  have hRgt := norm_relaxationJoiningIntegral_le hsign (by norm_num : |(1 : ℝ)| = 1)
    hRp hhR (mul_nonneg hB (Real.exp_pos _).le) u (hFR 1 (by simp))
  have hLgt := norm_relaxationJoiningIntegral_le hsign (by norm_num : |(-1 : ℝ)| = 1)
    hRp hhR (mul_nonneg hB (Real.exp_pos _).le) u (hFR (-1) (by simp))
  have hvertexR : finiteContourGraphVertex sign R 3 =
      finiteContourClosingPoint 1 R (sign * (R / Real.sqrt 3)) := by
    simp [finiteContourGraphVertex, finiteContourClosingPoint]
  have hvertexL : finiteContourGraphVertex sign R 0 =
      finiteContourClosingPoint (-1) R (sign * (R / Real.sqrt 3)) := by
    simp [finiteContourGraphVertex, finiteContourClosingPoint]
  have hnew (side : ℝ) : relaxationHorizontalEndpoint h R side = finiteContourClosingPoint side R h := by
    simp only [relaxationHorizontalEndpoint, finiteContourClosingPoint]
    ring
  rw [relaxationContourJoins, hvertexR, hvertexL, hnew, hnew]
  exact (norm_sub_le _ _).trans ((add_le_add hRgt hLgt).trans_eq (by ring))

end InfiniteDyson
