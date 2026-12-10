module

public import InfiniteDyson.DenseSaddleSeparatedChart
public import InfiniteDyson.DenseSaddleCrossingResidue

/-! The positive tail charts and their reflected negative counterparts
used in Proposition 5.12 and the origin comparison. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

def denseTailGraphPoint (reflect : Bool) (H : ℝ → ℝ) (sign r : ℝ) : ℂ :=
  if reflect then -denseSaddleGraphPoint H sign r else denseSaddleGraphPoint H sign r

def denseTailGraphTangent (reflect : Bool) (H' : ℝ → ℝ) (sign r : ℝ) : ℂ :=
  if reflect then -denseSaddleGraphTangent H' sign r else denseSaddleGraphTangent H' sign r

theorem denseTailGraphPoint_re (reflect : Bool) (H : ℝ → ℝ) (sign r : ℝ) :
    (denseTailGraphPoint reflect H sign r).re = if reflect then -r else r := by
  cases reflect <;> simp [denseTailGraphPoint, denseSaddleGraphPoint, Complex.mul_re]

theorem denseTailGraphPoint_norm_ge (reflect : Bool) (H : ℝ → ℝ) (sign r : ℝ) :
    |r| ≤ ‖denseTailGraphPoint reflect H sign r‖ := by
  have h := Complex.abs_re_le_norm (denseTailGraphPoint reflect H sign r)
  rw [denseTailGraphPoint_re] at h
  cases reflect <;> simpa using h

theorem denseTailGraphTangent_norm_le (reflect : Bool) (H' : ℝ → ℝ) {sign : ℝ}
    (hsign : |sign| = 1) (r : ℝ) : ‖denseTailGraphTangent reflect H' sign r‖ ≤ 1 + |H' r| := by
  cases reflect <;> simpa [denseTailGraphTangent] using norm_denseSaddleGraphTangent_le H' hsign r

theorem continuous_denseTailGraphPoint (reflect : Bool) {H : ℝ → ℝ}
    (hH : Continuous H) (sign : ℝ) : Continuous (denseTailGraphPoint reflect H sign) := by
  have h : Continuous (denseSaddleGraphPoint H sign) := by unfold denseSaddleGraphPoint; fun_prop
  cases reflect
  · change Continuous (fun r => denseSaddleGraphPoint H sign r)
    exact h
  · change Continuous (fun r => -denseSaddleGraphPoint H sign r)
    exact h.neg

theorem measurable_denseTailGraphTangent (reflect : Bool) {H' : ℝ → ℝ}
    (hH' : Measurable H') (sign : ℝ) : Measurable (denseTailGraphTangent reflect H' sign) := by
  have h : Measurable (denseSaddleGraphTangent H' sign) := by unfold denseSaddleGraphTangent; fun_prop
  cases reflect
  · change Measurable (fun r => denseSaddleGraphTangent H' sign r)
    exact h
  · change Measurable (fun r => -denseSaddleGraphTangent H' sign r)
    exact h.neg

theorem denseTailGraphPoint_poly_ne_zero {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (reflect : Bool) {H : ℝ → ℝ} {sign r : ℝ} (hsign : |sign| = 1)
    (hr : 0 < H r ∨ a N < r) : denseSaddlePairedPolynomial a N (denseTailGraphPoint reflect H sign r) ≠ 0 := by
  have hSign : sign ≠ 0 := by intro h; simp [h] at hsign
  suffices h : denseSaddlePairedPolynomial a N (denseSaddleGraphPoint H sign r) ≠ 0 by
    cases reflect <;> simpa [denseTailGraphPoint, denseSaddlePairedPolynomial_neg] using h
  rcases hr with hPos | hRight
  · apply denseSaddlePairedPolynomial_ne_zero_of_im_ne_zero
      (fun j _ => (ha.1 (j + 1) (by omega)).ne')
    simpa [denseSaddleGraphPoint, Complex.mul_im] using mul_ne_zero hSign hPos.ne'
  · apply denseSaddlePairedPolynomial_ne_zero_of_above ha
    simpa [denseSaddleGraphPoint, Complex.mul_re] using hRight

/-- The two signs of the imaginary coordinate have the same phase. The
reflected graph has the source's nonnegative additional gain. -/
theorem denseSaddleRealPhase_denseTailGraphPoint (a : ℕ → ℝ) (N : ℕ)
    {t : ℝ} (ht : t ≠ 0) (x : ℝ) (H : ℝ → ℝ) (reflect : Bool) {sign : ℝ}
    (hsign : |sign| = 1) (r : ℝ) :
    denseSaddleRealPhase a N t x (denseTailGraphPoint reflect H sign r) =
      denseSaddleVerticalPhase a N t r x (H r) + if reflect then 2 * r * x / t else 0 := by
  have he : sign = 1 ∨ sign = -1 := by
    by_cases h : 0 ≤ sign
    · exact Or.inl ((abs_of_nonneg h).symm.trans hsign)
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hsign
      linarith only [hsign]
  have hEven (s : ℝ) : denseSaddleVerticalPhase a N t r x (-s) = denseSaddleVerticalPhase a N t r x s :=
    denseSaddleVerticalPhase_even a N t r x s
  have hFlip : -denseSaddleGraphPoint H sign r =
      ((-r : ℝ) : ℂ) + Complex.I * ((-(sign * H r) : ℝ) : ℂ) := by
    simp only [denseSaddleGraphPoint, Complex.ofReal_neg]
    ring
  cases reflect
  · simp only [denseTailGraphPoint, Bool.false_eq_true, ↓reduceIte, add_zero, denseSaddleGraphPoint,
      denseSaddleRealPhase_vertical]
    rcases he with rfl | rfl <;> simp [hEven]
  · simp only [denseTailGraphPoint, Bool.true_eq, ↓reduceIte]
    rw [hFlip, denseSaddleRealPhase_reflect_re a N ht, denseSaddleRealPhase_vertical]
    rcases he with rfl | rfl <;> simp [hEven]

end InfiniteDyson
