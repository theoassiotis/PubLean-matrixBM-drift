module

public import InfiniteDyson.RelaxationSaddleDeformation

/-! Cauchy integration on a finite saddle graph, including its terminal
zero-height endpoint. Derivatives are needed only in the open parameter
interval; integrability of the tangent is retained explicitly. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- Oriented integral on a real parameterized complex curve. -/
def denseSaddleCurveIntegral (f : ℂ → ℂ) (γ γ' : ℝ → ℂ) (U R : ℝ) : ℂ :=
  ∫ u in U..R, γ' u * f (γ u)

/-- The primitive theorem with no differentiability requirement at either
endpoint, suitable for the square-root closing point of the saddle graph. -/
theorem denseSaddleCurveIntegral_eq_sub {f P : ℂ → ℂ} {γ γ' : ℝ → ℂ}
    {U R : ℝ} (hUR : U ≤ R) (hγ : ContinuousOn γ (Icc U R))
    (hdγ : ∀ u ∈ Ioo U R, HasDerivAt γ (γ' u) u)
    (hP : ∀ u ∈ Icc U R, HasDerivAt P (f (γ u)) (γ u))
    (hi : IntervalIntegrable (fun u => γ' u * f (γ u)) volume U R) :
    denseSaddleCurveIntegral f γ γ' U R = P (γ R) - P (γ U) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hUR
  · intro u hu
    exact (hP u hu).continuousAt.comp_continuousWithinAt (hγ u hu)
  · intro u hu
    simpa only [Function.comp_def, mul_comm] using (hP u (Ioo_subset_Icc_self hu)).comp u (hdγ u hu)
  · exact hi

/-- Entire divided-difference primitive computes the Cauchy transform on
any finite graph lying in one chosen logarithmic slit. -/
theorem denseSaddleCurveIntegral_cauchy {F G : ℂ → ℂ} {γ γ' : ℝ → ℂ} {ζ : ℂ}
    {U R : ℝ} (hUR : U ≤ R) (hγ : ContinuousOn γ (Icc U R))
    (hdγ : ∀ u ∈ Ioo U R, HasDerivAt γ (γ' u) u)
    (hG : ∀ z, HasDerivAt G (dslope F ζ z) z) {c : ℂ} (hc : c ≠ 0)
    (hslit : ∀ u ∈ Icc U R, c * (γ u - ζ) ∈ Complex.slitPlane)
    (hi : IntervalIntegrable (fun u => γ' u * (F (γ u) / (γ u - ζ))) volume U R) :
    denseSaddleCurveIntegral (fun z => F z / (z - ζ)) γ γ' U R =
      finiteCauchyPrimitive F G ζ c (γ R) - finiteCauchyPrimitive F G ζ c (γ U) := by
  exact denseSaddleCurveIntegral_eq_sub hUR hγ hdγ
    (fun u hu => hasDerivAt_finiteCauchyPrimitive hG hc (hslit u hu)) hi

/-- Upper or lower graph point. -/
def denseSaddleGraphPoint (H : ℝ → ℝ) (sign u : ℝ) : ℂ :=
  (u : ℂ) + Complex.I * ((sign * H u : ℝ) : ℂ)

/-- Tangent of the upper or lower graph. -/
def denseSaddleGraphTangent (H' : ℝ → ℝ) (sign u : ℝ) : ℂ :=
  1 + Complex.I * ((sign * H' u : ℝ) : ℂ)

theorem continuousOn_denseSaddleGraphPoint {H : ℝ → ℝ} {D : Set ℝ}
    (hH : ContinuousOn H D) (sign : ℝ) : ContinuousOn (denseSaddleGraphPoint H sign) D := by
  unfold denseSaddleGraphPoint
  fun_prop

theorem hasDerivAt_denseSaddleGraphPoint {H : ℝ → ℝ} {u H' : ℝ}
    (hH : HasDerivAt H H' u) (sign : ℝ) :
    HasDerivAt (denseSaddleGraphPoint H sign) (1 + Complex.I * ((sign * H' : ℝ) : ℂ)) u := by
  change HasDerivAt (fun u : ℝ => (u : ℂ) + Complex.I * ((sign * H u : ℝ) : ℂ)) _ u
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
    (Complex.ofRealCLM.hasDerivAt).add (((hH.const_mul sign).ofReal_comp).const_mul Complex.I)

/-- Integrable height derivative implies integrable complex graph tangent. -/
theorem intervalIntegrable_denseSaddleGraphTangent {H' : ℝ → ℝ} {U R : ℝ}
    (hi : IntervalIntegrable H' volume U R) (sign : ℝ) :
    IntervalIntegrable (denseSaddleGraphTangent H' sign) volume U R := by
  have hiC : IntervalIntegrable (fun u => ((H' u : ℝ) : ℂ)) volume U R := by
    rw [intervalIntegrable_iff] at hi ⊢
    exact Complex.ofRealCLM.integrable_comp hi
  change IntervalIntegrable (fun u => 1 + Complex.I * ((sign * H' u : ℝ) : ℂ)) volume U R
  simpa only [Complex.ofReal_mul] using
    (intervalIntegrable_const (c := (1 : ℂ))).add ((hiC.const_mul (sign : ℂ)).const_mul Complex.I)

/-- Positively oriented finite upper/lower graph closed by the left chord.
The upper graph runs right to left and the lower graph left to right. -/
def denseSaddleZContourIntegral (f : ℂ → ℂ) (H H' : ℝ → ℝ) (U R : ℝ) : ℂ :=
  -denseSaddleCurveIntegral f (denseSaddleGraphPoint H 1) (denseSaddleGraphTangent H' 1) U R +
    finiteContourSegmentIntegral f (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) +
    denseSaddleCurveIntegral f (denseSaddleGraphPoint H (-1)) (denseSaddleGraphTangent H' (-1)) U R

/-- Continuous Cauchy coefficient times an integrable tangent. -/
theorem intervalIntegrable_denseSaddle_cauchy {F : ℂ → ℂ} {γ γ' : ℝ → ℂ}
    {U R : ℝ} (hF : Continuous F) (hγ : ContinuousOn γ (uIcc U R))
    (hi : IntervalIntegrable γ' volume U R) {ζ : ℂ}
    (hne : ∀ u ∈ uIcc U R, γ u ≠ ζ) :
    IntervalIntegrable (fun u => γ' u * (F (γ u) / (γ u - ζ))) volume U R := by
  apply hi.mul_continuousOn
  exact (hF.comp_continuousOn hγ).div (hγ.sub continuousOn_const)
    (fun u hu => sub_ne_zero.mpr (hne u hu))

private theorem zContour_log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring

private theorem zContour_log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z - Complex.log (-z) = -(Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, neg_zero, add_zero]
    ring

/-- Exact simple-pole winding of the finite positive saddle tail.
The contour closes at height zero at `R`; no endpoint derivative is assumed.
The entire numerator is evaluated at the enclosed real pole. -/
theorem denseSaddleZContourIntegral_cauchy_inside {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {H H' : ℝ → ℝ} {U R a : ℝ}
    (hUa : U < a) (haR : a < R) (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral (fun z => F z / (z - (a : ℂ))) H H' U R =
      (2 * (Real.pi : ℂ) * Complex.I) * F (a : ℂ) := by
  have hUR := hUa.trans haR
  obtain ⟨G, hG⟩ := exists_entire_divided_difference_primitive hF (a : ℂ)
  have hCont (sign : ℝ) := continuousOn_denseSaddleGraphPoint hH sign
  have hDer (sign : ℝ) (u : ℝ) (hu : u ∈ Ioo U R) :
      HasDerivAt (denseSaddleGraphPoint H sign) (denseSaddleGraphTangent H' sign u) u :=
    hasDerivAt_denseSaddleGraphPoint (hdH u hu) sign
  have hSlit (sign : ℝ) (hsign : sign ≠ 0) (u : ℝ) (hu : u ∈ Icc U R) :
      denseSaddleGraphPoint H sign u - (a : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    by_cases huR : u < R
    · right
      simpa [denseSaddleGraphPoint, Complex.mul_im] using
        mul_ne_zero hsign (hPos u ⟨hu.1, huR⟩).ne'
    · have he : u = R := le_antisymm hu.2 (le_of_not_gt huR)
      subst u
      left
      simpa [denseSaddleGraphPoint, hZero] using sub_pos.mpr haR
  have hInt (sign : ℝ) (hsign : sign ≠ 0) :
      IntervalIntegrable (fun u => denseSaddleGraphTangent H' sign u *
        (F (denseSaddleGraphPoint H sign u) / (denseSaddleGraphPoint H sign u - (a : ℂ)))) volume U R := by
    apply intervalIntegrable_denseSaddle_cauchy hF.continuous
      (by simpa only [uIcc_of_le hUR.le] using hCont sign)
      (intervalIntegrable_denseSaddleGraphTangent hiH sign)
    intro u hu
    exact sub_ne_zero.mp (Complex.slitPlane_ne_zero (hSlit sign hsign u
      (by simpa only [uIcc_of_le hUR.le] using hu)))
  have hUpper := denseSaddleCurveIntegral_cauchy hUR.le (hCont 1) (hDer 1) hG
    (c := (1 : ℂ)) one_ne_zero (by simpa only [one_mul] using hSlit 1 one_ne_zero)
    (hInt 1 one_ne_zero)
  have hLower := denseSaddleCurveIntegral_cauchy hUR.le (hCont (-1)) (hDer (-1)) hG
    (c := (1 : ℂ)) one_ne_zero (by simpa only [one_mul] using hSlit (-1) (by norm_num))
    (hInt (-1) (by norm_num))
  have hChordSlit (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (-1 : ℂ) * (finiteContourSegment (denseSaddleGraphPoint H 1 U)
        (denseSaddleGraphPoint H (-1) U) r - (a : ℂ)) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re] using sub_pos.mpr hUa
  have hChord := finiteContourSegmentIntegral_cauchy hF (a : ℂ) (-1)
    (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) hG (by norm_num) hChordSlit
  have hP := hPos U ⟨le_rfl, hUR⟩
  have hPlus := zContour_log_sub_log_neg_pos
    (z := denseSaddleGraphPoint H 1 U - (a : ℂ)) (by simpa [denseSaddleGraphPoint] using hP)
  have hMinus := zContour_log_sub_log_neg_neg
    (z := denseSaddleGraphPoint H (-1) U - (a : ℂ)) (by simpa [denseSaddleGraphPoint] using neg_neg_of_pos hP)
  have hEnd : denseSaddleGraphPoint H 1 R = denseSaddleGraphPoint H (-1) R := by
    simp [denseSaddleGraphPoint, hZero]
  unfold denseSaddleZContourIntegral
  rw [hUpper, hLower, hChord, hEnd]
  simp only [finiteCauchyPrimitive, one_mul, neg_one_mul]
  linear_combination F (a : ℂ) * hPlus - F (a : ℂ) * hMinus

end InfiniteDyson
