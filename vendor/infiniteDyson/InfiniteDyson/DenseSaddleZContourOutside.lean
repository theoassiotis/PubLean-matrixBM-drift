module

public import InfiniteDyson.DenseSaddleZContour

/-! Vanishing of the finite saddle contour at poles outside its real
strip. In particular the Cauchy pole `w` is excluded when `R < re w`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- If one logarithmic slit contains the entire closed graph, its Cauchy
integral vanishes, with the derivative required only in the interior. -/
theorem denseSaddleZContourIntegral_cauchy_of_slit {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {H H' : ℝ → ℝ} {U R : ℝ} {ζ c : ℂ}
    (hUR : U ≤ R) (hH : ContinuousOn H (Icc U R)) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) (hc : c ≠ 0)
    (hSlit : ∀ sign ∈ ({-1, 1} : Finset ℝ), ∀ u ∈ Icc U R,
      c * (denseSaddleGraphPoint H sign u - ζ) ∈ Complex.slitPlane)
    (hChord : ∀ r ∈ Icc (0 : ℝ) 1,
      c * (finiteContourSegment (denseSaddleGraphPoint H 1 U)
        (denseSaddleGraphPoint H (-1) U) r - ζ) ∈ Complex.slitPlane) :
    denseSaddleZContourIntegral (fun z => F z / (z - ζ)) H H' U R = 0 := by
  obtain ⟨G, hG⟩ := exists_entire_divided_difference_primitive hF ζ
  have hCont (sign : ℝ) := continuousOn_denseSaddleGraphPoint hH sign
  have hDer (sign : ℝ) (u : ℝ) (hu : u ∈ Ioo U R) :
      HasDerivAt (denseSaddleGraphPoint H sign) (denseSaddleGraphTangent H' sign u) u :=
    hasDerivAt_denseSaddleGraphPoint (hdH u hu) sign
  have hInt (sign : ℝ) (hsign : sign ∈ ({-1, 1} : Finset ℝ)) :
      IntervalIntegrable (fun u => denseSaddleGraphTangent H' sign u *
        (F (denseSaddleGraphPoint H sign u) / (denseSaddleGraphPoint H sign u - ζ))) volume U R := by
    apply intervalIntegrable_denseSaddle_cauchy hF.continuous
      (by simpa only [uIcc_of_le hUR] using hCont sign)
      (intervalIntegrable_denseSaddleGraphTangent hiH sign)
    intro u hu
    have hz := Complex.slitPlane_ne_zero (hSlit sign hsign u
      (by simpa only [uIcc_of_le hUR] using hu))
    exact sub_ne_zero.mp (mul_ne_zero_iff.mp hz).2
  have hUpper := denseSaddleCurveIntegral_cauchy hUR (hCont 1) (hDer 1) hG hc
    (hSlit 1 (by simp)) (hInt 1 (by simp))
  have hLower := denseSaddleCurveIntegral_cauchy hUR (hCont (-1)) (hDer (-1)) hG hc
    (hSlit (-1) (by simp)) (hInt (-1) (by simp))
  have hChord' := finiteContourSegmentIntegral_cauchy hF ζ c
    (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) hG hc hChord
  have hEnd : denseSaddleGraphPoint H 1 R = denseSaddleGraphPoint H (-1) R := by
    simp [denseSaddleGraphPoint, hZero]
  unfold denseSaddleZContourIntegral
  rw [hUpper, hLower, hChord', hEnd]
  ring

/-- A pole strictly to the right of the graph contributes no residue. -/
theorem denseSaddleZContourIntegral_cauchy_right {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {H H' : ℝ → ℝ} {U R : ℝ} {ζ : ℂ}
    (hUR : U ≤ R) (hRζ : R < ζ.re) (hH : ContinuousOn H (Icc U R)) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral (fun z => F z / (z - ζ)) H H' U R = 0 := by
  apply denseSaddleZContourIntegral_cauchy_of_slit hF hUR hH hZero hdH hiH
    (c := (-1 : ℂ)) (by norm_num)
  · intro sign _ u hu
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [denseSaddleGraphPoint, Complex.mul_re] using sub_pos.mpr (hu.2.trans_lt hRζ)
  · intro r hr
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re] using
      sub_pos.mpr (hUR.trans_lt hRζ)

/-- A pole strictly to the left of the graph contributes no residue. -/
theorem denseSaddleZContourIntegral_cauchy_left {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {H H' : ℝ → ℝ} {U R : ℝ} {ζ : ℂ}
    (hUR : U ≤ R) (hζU : ζ.re < U) (hH : ContinuousOn H (Icc U R)) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral (fun z => F z / (z - ζ)) H H' U R = 0 := by
  apply denseSaddleZContourIntegral_cauchy_of_slit hF hUR hH hZero hdH hiH
    (c := (1 : ℂ)) one_ne_zero
  · intro sign _ u hu
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [denseSaddleGraphPoint, Complex.mul_re] using sub_pos.mpr (hζU.trans_le hu.1)
  · intro r hr
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa [finiteContourSegment, denseSaddleGraphPoint, Complex.mul_re] using sub_pos.mpr hζU

end InfiniteDyson
