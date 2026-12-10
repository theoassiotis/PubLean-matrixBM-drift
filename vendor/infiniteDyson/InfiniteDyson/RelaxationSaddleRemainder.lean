module

public import InfiniteDyson.RelaxationGaussianRemainder
public import InfiniteDyson.RelaxationScaledContour

/-! The quantitative horizontal saddle remainder in Assiotis–Li,
arXiv:2609.26386v1, Proposition 7.12 and (7.36) in Proposition 7.15.
The declarations below use the actual multitime exponent (7.35). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace InfiniteDyson

/-- The literal branch integrand, with `dω = i dr` and `dζ = dx`.
The denominator is zero only at the single transverse intersection. -/
def relaxationHorizontalSaddleIntegrand (a : ℕ → ℝ) (ε : Bool)
    (T s X t Y v : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * Complex.exp (relaxationScaledExponent a ε T s X t Y
    ((p.1 : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (p.2 : ℂ))) /
    (Complex.I * (p.2 : ℂ) - ((p.1 : ℂ) + Complex.I * (v : ℂ)))

/-- Joint Lebesgue integral for a horizontal component. Absolute
integrability is proved below before invoking its iterated form. -/
def relaxationHorizontalSaddleIntegral (a : ℕ → ℝ) (ε : Bool)
    (T s X t Y v : ℝ) : ℂ :=
  ∫ p, relaxationHorizontalSaddleIntegrand a ε T s X t Y v p

/-- The exact real part of the time perturbation on the final contours.
The linear imaginary-axis term has zero real part. -/
theorem relaxationTimePerturbation_horizontal_re (a : ℕ → ℝ)
    (T s X t Y x r v : ℝ) :
    (relaxationTimePerturbation a T s X t Y
      ((x : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (r : ℂ))).re =
      (t * relaxationTimeRatio a T t) / 2 * r ^ 2 +
      (s * relaxationTimeRatio a T s) / 2 * (x ^ 2 - v ^ 2) +
      (relaxationTimeRatio a T s * X) * x := by
  simp [relaxationTimePerturbation, pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Elementary uniform estimate on the perturbation for bounded rescaled
times and positions, prior to absorption by the large finite-time phase. -/
theorem relaxationTimePerturbation_horizontal_re_le
    {a : ℕ → ℝ} {T s X t Y x r v R : ℝ} (hR : 0 ≤ R)
    (hs : |s| ≤ R) (ht : |t| ≤ R) (hX : |X| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2) :
    (relaxationTimePerturbation a T s X t Y
      ((x : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (r : ℂ))).re ≤
      R * (r ^ 2 + x ^ 2 + v ^ 2 + 2 * |x|) := by
  rw [relaxationTimePerturbation_horizontal_re]
  have hts : |t * relaxationTimeRatio a T t| ≤ 2 * R := by
    rw [abs_mul]
    nlinarith [mul_le_mul ht hlt (abs_nonneg _) hR]
  have hss : |s * relaxationTimeRatio a T s| ≤ 2 * R := by
    rw [abs_mul]
    nlinarith [mul_le_mul hs hls (abs_nonneg _) hR]
  have hsX : |relaxationTimeRatio a T s * X| ≤ 2 * R := by
    rw [abs_mul]
    nlinarith [mul_le_mul hls hX (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have htr := mul_le_mul_of_nonneg_right (le_abs_self (t * relaxationTimeRatio a T t)) (sq_nonneg r)
  have hsxx := mul_le_mul_of_nonneg_right (le_abs_self (s * relaxationTimeRatio a T s)) (sq_nonneg x)
  have hsvv := mul_le_mul_of_nonneg_right (neg_abs_le (s * relaxationTimeRatio a T s)) (sq_nonneg v)
  have hx := le_abs_self (relaxationTimeRatio a T s * X * x)
  rw [abs_mul] at hx
  have htr' := mul_le_mul_of_nonneg_right hts (sq_nonneg r)
  have hsxx' := mul_le_mul_of_nonneg_right hss (sq_nonneg x)
  have hsvv' := mul_le_mul_of_nonneg_right hss (sq_nonneg v)
  have hx' := mul_le_mul_of_nonneg_right hsX (abs_nonneg x)
  nlinarith

/-- Uniform quadratic absorption: (7.36), once the vertical and horizontal
phase gaps and the bounded parameter perturbation are substituted. -/
theorem saddle_quadratic_absorption {n c C D G P : ℝ}
    (hn : 0 ≤ n) (hD : 0 ≤ D) (hG : G ≤ -c * D)
    (hP : P ≤ C * (1 + D)) (hlarge : 2 * C ≤ c * n) :
    n * G + P ≤ C - (c * n / 2) * D := by
  have hphase := mul_le_mul_of_nonneg_left hG hn
  have habsorb := mul_le_mul_of_nonneg_right hlarge hD
  nlinarith

/-- The bounded saddle height converts the quadratic time correction to
one uniform quadratic expression in the distance to the two saddles. -/
theorem relaxationTimePerturbation_horizontal_re_le_saddle_distance
    {a : ℕ → ℝ} {T s X t Y x r v R w W : ℝ} (hR : 0 ≤ R)
    (hs : |s| ≤ R) (ht : |t| ≤ R) (hX : |X| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hv : |v| = w) :
    (relaxationTimePerturbation a T s X t Y
      ((x : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (r : ℂ))).re ≤
      (R * (3 + 3 * W ^ 2)) * (1 + (x ^ 2 + (|r| - w) ^ 2)) := by
  have hbase := relaxationTimePerturbation_horizontal_re_le
    (a := a) (Y := Y) (x := x) (r := r) (v := v) hR hs ht hX hls hlt
  have hw2 : w ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hw hwW 2
  have hv2 : v ^ 2 = w ^ 2 := by nlinarith [sq_abs v]
  have hr2 : r ^ 2 ≤ 2 * (|r| - w) ^ 2 + 2 * W ^ 2 := by
    nlinarith [sq_nonneg (|r| - 2 * w), sq_abs r]
  have hx : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hstep : r ^ 2 + x ^ 2 + v ^ 2 + 2 * |x| ≤
      (3 + 3 * W ^ 2) * (1 + (x ^ 2 + (|r| - w) ^ 2)) := by
    nlinarith [sq_nonneg x, sq_nonneg (|r| - w),
      mul_nonneg (sq_nonneg W) (sq_nonneg x),
      mul_nonneg (sq_nonneg W) (sq_nonneg (|r| - w))]
  simpa only [mul_assoc] using hbase.trans (mul_le_mul_of_nonneg_left hstep hR)

/-- The actual source exponent satisfies (7.36) under the literal
finite-time vertical and horizontal gaps. -/
theorem relaxationScaledExponent_horizontal_re_le
    {a : ℕ → ℝ} {ε : Bool} {T s X t Y x r v R w W c M : ℝ}
    (hn : 0 ≤ (criticalIndex a T : ℝ)) (hR : 0 ≤ R)
    (hs : |s| ≤ R) (ht : |t| ≤ R) (hX : |X| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hv : |v| = w)
    (hV : c * (|r| - w) ^ 2 ≤ M -
      (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re)
    (hH : c * x ^ 2 ≤
      (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re - M)
    (hlarge : 2 * (R * (3 + 3 * W ^ 2)) ≤ c * (criticalIndex a T : ℝ)) :
    (relaxationScaledExponent a ε T s X t Y
      ((x : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (r : ℂ))).re ≤
      (R * (3 + 3 * W ^ 2)) -
        (c * (criticalIndex a T : ℝ) / 2) * (x ^ 2 + (|r| - w) ^ 2) := by
  have hP := relaxationTimePerturbation_horizontal_re_le_saddle_distance
    (a := a) (Y := Y) (x := x) (r := r) hR hs ht hX hls hlt hw hwW hv
  have hg : (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re -
      (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re ≤
      -c * (x ^ 2 + (|r| - w) ^ 2) := by nlinarith
  have hb := saddle_quadratic_absorption hn (by positivity : 0 ≤ x ^ 2 + (|r| - w) ^ 2)
    hg hP hlarge
  simpa only [relaxationScaledExponent, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using hb

/-- Global measurability includes the total principal logarithm and the
zero convention of the infinite logarithmic series. -/
theorem measurable_relaxationLogPhase (a : ℕ → ℝ) (ε : Bool) (T : ℝ) :
    Measurable (relaxationLogPhase a ε T) := by
  unfold relaxationLogPhase reciprocalRootLogSeries
  apply Measurable.add
  · fun_prop
  · apply Measurable.div_const
    apply Measurable.add
    · fun_prop
    · apply Measurable.tsum
      intro j
      fun_prop

theorem measurable_relaxationHorizontalSaddleIntegrand
    (a : ℕ → ℝ) (ε : Bool) (T s X t Y v : ℝ) :
    Measurable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v) := by
  have hphase := measurable_relaxationLogPhase a ε T
  unfold relaxationHorizontalSaddleIntegrand relaxationScaledExponent relaxationTimePerturbation
  fun_prop

/-- The norm retains the exact near-crossing denominator. -/
theorem norm_relaxationHorizontalSaddleIntegrand
    (a : ℕ → ℝ) (ε : Bool) (T s X t Y v : ℝ) (p : ℝ × ℝ) :
    ‖relaxationHorizontalSaddleIntegrand a ε T s X t Y v p‖ =
      Real.exp ((relaxationScaledExponent a ε T s X t Y
        ((p.1 : ℂ) + Complex.I * (v : ℂ)) (Complex.I * (p.2 : ℂ))).re) *
        ‖crossingCoordinates v p‖⁻¹ := by
  unfold relaxationHorizontalSaddleIntegrand
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
    norm_imaginary_sub_horizontal, crossingCoordinates_apply,
    Complex.norm_def, Complex.normSq_apply]
  simp only [← pow_two, div_eq_mul_inv]

/-- A branch of the exact several-time integrand is absolutely integrable
and has the quantitative bound of Proposition 7.12, uniformly on a box
of rescaled parameters. The finite-time gap hypotheses are precisely
Lemma 7.9, with the same positive constant on both contours. -/
theorem integrable_and_norm_relaxationHorizontalSaddleIntegral_le
    {a : ℕ → ℝ} {ε : Bool} {T s X t Y v R w W c M : ℝ}
    (hc : 0 < c) (hn : 0 < criticalIndex a T) (hR : 0 ≤ R)
    (hs : |s| ≤ R) (ht : |t| ≤ R) (hX : |X| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hv : |v| = w)
    (hV : ∀ r : ℝ, c * (|r| - w) ^ 2 ≤ M -
      (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re)
    (hH : ∀ x : ℝ, c * x ^ 2 ≤
      (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re - M)
    (hlarge : 2 * (R * (3 + 3 * W ^ 2)) ≤ c * (criticalIndex a T : ℝ)) :
    Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v) ∧
      ‖relaxationHorizontalSaddleIntegral a ε T s X t Y v‖ ≤
        (2 * Real.exp (R * (3 + 3 * W ^ 2)) * Real.pi *
          Real.sqrt (Real.pi / (c / 2))) / Real.sqrt (criticalIndex a T : ℝ) := by
  have hnR : 0 < (criticalIndex a T : ℝ) := by exact_mod_cast hn
  apply integrable_and_norm_integral_le_of_saddle_bound (half_pos hc) hnR
    (Real.exp_nonneg _) hw hv
    (measurable_relaxationHorizontalSaddleIntegrand a ε T s X t Y v).aestronglyMeasurable
  intro p _
  rw [norm_relaxationHorizontalSaddleIntegrand]
  have hh := relaxationScaledExponent_horizontal_re_le (Y := Y) hnR.le hR hs ht hX hls hlt
    hw hwW hv (hV p.2) (hH p.1) hlarge
  calc
    _ ≤ Real.exp ((R * (3 + 3 * W ^ 2)) -
        (c * (criticalIndex a T : ℝ) / 2) * (p.1 ^ 2 + (|p.2| - w) ^ 2)) *
          ‖crossingCoordinates v p‖⁻¹ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity)
    _ = _ := by
      rw [show R * (3 + 3 * W ^ 2) - (c * (criticalIndex a T : ℝ) / 2) *
        (p.1 ^ 2 + (|p.2| - w) ^ 2) =
          R * (3 + 3 * W ^ 2) + (-((c / 2) * (criticalIndex a T : ℝ)) *
            (p.1 ^ 2 + (|p.2| - w) ^ 2)) by ring, Real.exp_add]
      ring

/-- The exact exterior factor in Lemma 7.14 and the remainder in (7.35). -/
def relaxationSaddlePrefactor (a : ℕ → ℝ) (T s X t Y : ℝ) : ℂ :=
  (Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℂ) /
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ)

/-- The deformed horizontal remainder `J_{T;s,t}` in Proposition 7.15.
The positively oriented contour has lower-minus-upper horizontal components. -/
def relaxationSaddleRemainder (a : ℕ → ℝ) (ε : Bool) (T s X t Y : ℝ) : ℂ :=
  relaxationSaddlePrefactor a T s X t Y *
    (relaxationHorizontalSaddleIntegral a ε T s X t Y (-relaxationExactSaddle a ε T) -
      relaxationHorizontalSaddleIntegral a ε T s X t Y (relaxationExactSaddle a ε T))

/-- The value at the single transverse intersection is zero. -/
theorem relaxationHorizontalSaddleIntegrand_at_crossing
    (a : ℕ → ℝ) (ε : Bool) (T s X t Y v : ℝ) :
    relaxationHorizontalSaddleIntegrand a ε T s X t Y v (0, v) = 0 := by
  simp [relaxationHorizontalSaddleIntegrand]

/-- The exterior factor is uniformly bounded on compact parameter boxes. -/
theorem norm_relaxationSaddlePrefactor_le
    {a : ℕ → ℝ} {T s X t Y R : ℝ} (_hR : 0 ≤ R)
    (hn : 1 ≤ (criticalIndex a T : ℝ)) (hX : |X| ≤ R) (hY : |Y| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2) :
    ‖relaxationSaddlePrefactor a T s X t Y‖ ≤
      (2 * Real.exp (2 * R ^ 2)) / (2 * Real.pi) ^ 2 := by
  have hroot : Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hb := mul_le_mul hls hlt (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      rw [← abs_mul] at hb
      exact (le_abs_self _).trans (by norm_num at hb ⊢; exact hb)
  have hX2 : X ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs X, pow_le_pow_left₀ (abs_nonneg X) hX 2]
  have hY2 : Y ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs Y, pow_le_pow_left₀ (abs_nonneg Y) hY 2]
  have hnum : relaxationTimeRatio a T t * Y ^ 2 - relaxationTimeRatio a T s * X ^ 2 ≤ 4 * R ^ 2 := by
    have hy := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlt) (sq_nonneg Y)
    have hx := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hls) (sq_nonneg X)
    nlinarith
  have hconst : relaxationScaledConstant a T s X t Y ≤ 2 * R ^ 2 := by
    unfold relaxationScaledConstant
    apply (div_le_iff₀ (by positivity : 0 < 2 * (criticalIndex a T : ℝ))).2
    nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hn)]
  have hden : ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2‖ = (2 * Real.pi) ^ 2 := by
    simp [norm_pow, abs_of_pos Real.pi_pos]
  unfold relaxationSaddlePrefactor
  rw [norm_mul, norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, Complex.ofReal_re]
  calc
    _ ≤ (2 / (2 * Real.pi) ^ 2) * Real.exp (2 * R ^ 2) := by
      exact mul_le_mul (div_le_div_of_nonneg_right hroot (by positivity))
        (Real.exp_le_exp.mpr hconst) (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- One explicit compact-box constant for the full two-branch remainder. -/
def relaxationSaddleRemainderBound (R W c : ℝ) : ℝ :=
  (8 * Real.exp (2 * R ^ 2) * Real.exp (R * (3 + 3 * W ^ 2)) * Real.pi *
    Real.sqrt (Real.pi / (c / 2))) / (2 * Real.pi) ^ 2

theorem relaxationSaddleRemainderBound_pos (R W : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < relaxationSaddleRemainderBound R W c := by
  unfold relaxationSaddleRemainderBound
  positivity

/-- The full literal source remainder has the order `n^{-1/2}` under
Lemma 7.9, with all compact-parameter constants explicit. -/
theorem norm_relaxationSaddleRemainder_le_of_gaps
    {a : ℕ → ℝ} {ε : Bool} {T s X t Y R W c M : ℝ}
    (hc : 0 < c) (hn : 1 ≤ (criticalIndex a T : ℝ)) (hR : 0 ≤ R)
    (hs : |s| ≤ R) (ht : |t| ≤ R) (hX : |X| ≤ R) (hY : |Y| ≤ R)
    (hls : |relaxationTimeRatio a T s| ≤ 2)
    (hlt : |relaxationTimeRatio a T t| ≤ 2)
    (hw : 0 ≤ relaxationExactSaddle a ε T) (hwW : relaxationExactSaddle a ε T ≤ W)
    (hV : ∀ r : ℝ, c * (|r| - relaxationExactSaddle a ε T) ^ 2 ≤ M -
      (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re)
    (hH : ∀ x v : ℝ, |v| = relaxationExactSaddle a ε T → c * x ^ 2 ≤
      (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re - M)
    (hlarge : 2 * (R * (3 + 3 * W ^ 2)) ≤ c * (criticalIndex a T : ℝ)) :
    ‖relaxationSaddleRemainder a ε T s X t Y‖ ≤
      relaxationSaddleRemainderBound R W c / Real.sqrt (criticalIndex a T : ℝ) := by
  have hnN : 0 < criticalIndex a T := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hvm : |-relaxationExactSaddle a ε T| = relaxationExactSaddle a ε T := by
    rw [abs_neg, abs_of_nonneg hw]
  have hvp : |relaxationExactSaddle a ε T| = relaxationExactSaddle a ε T := abs_of_nonneg hw
  have hm := (integrable_and_norm_relaxationHorizontalSaddleIntegral_le (Y := Y)
    hc hnN hR hs ht hX hls hlt hw hwW hvm hV (fun x => hH x _ hvm) hlarge).2
  have hp := (integrable_and_norm_relaxationHorizontalSaddleIntegral_le (Y := Y)
    hc hnN hR hs ht hX hls hlt hw hwW hvp hV (fun x => hH x _ hvp) hlarge).2
  have hpre := norm_relaxationSaddlePrefactor_le hR hn hX hY hls hlt
  unfold relaxationSaddleRemainder
  rw [norm_mul]
  calc
    _ ≤ ((2 * Real.exp (2 * R ^ 2)) / (2 * Real.pi) ^ 2) *
        ((2 * Real.exp (R * (3 + 3 * W ^ 2)) * Real.pi * Real.sqrt (Real.pi / (c / 2))) /
          Real.sqrt (criticalIndex a T : ℝ) +
        (2 * Real.exp (R * (3 + 3 * W ^ 2)) * Real.pi * Real.sqrt (Real.pi / (c / 2))) /
          Real.sqrt (criticalIndex a T : ℝ)) := by
      apply mul_le_mul hpre ((norm_sub_le _ _).trans (add_le_add hm hp)) (norm_nonneg _)
      positivity
    _ = _ := by unfold relaxationSaddleRemainderBound; ring

/-- Quantitative compact-box estimate for the literal deformed remainder.
The only geometric input is the displayed global conclusion of Lemma 7.9. -/
theorem PowerCounting.eventually_norm_relaxationSaddleRemainder_le_of_gaps
    {a : ℕ → ℝ} {q A d : ℝ} (h : PowerCounting a q A) (ε : Bool) (hd : 0 < d)
    (hgap : ∀ᶠ T : ℝ in atTop,
      0 < relaxationExactSaddle a ε T ∧
      (∀ r : ℝ, d * (|r| - relaxationExactSaddle a ε T) ^ 2 ≤
        (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re) ∧
      (∀ x v : ℝ, |v| = relaxationExactSaddle a ε T → d * x ^ 2 ≤
        (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s X t Y : ℝ,
      |s| ≤ R → |X| ≤ R → |t| ≤ R → |Y| ≤ R →
        ‖relaxationSaddleRemainder a ε T s X t Y‖ ≤
          C / Real.sqrt (criticalIndex a T : ℝ) := by
  let W := 3 * limitingSaddleHeight q / 2
  refine ⟨relaxationSaddleRemainderBound R W d,
    relaxationSaddleRemainderBound_pos R W hd, ?_⟩
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  filter_upwards [hgap, h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_bounds_unconditional ε, h.eventually_relaxationTime_ge_half R,
    tendsto_atTop.1 hcount (2 * (R * (3 + 3 * W ^ 2)) / d)]
      with T hg hT hw htime hcountT
  intro s X t Y hs hX ht hY
  have hl (τ : ℝ) (hτ : |τ| ≤ R) : |relaxationTimeRatio a T τ| ≤ 2 := by
    have hτT := htime τ hτ
    have hτp : 0 < relaxationTime a T τ := (half_pos hT.1).trans_le hτT
    rw [relaxationTimeRatio, abs_of_pos (div_pos hT.1 hτp)]
    apply (div_le_iff₀ hτp).mpr
    linarith
  have hn : 1 ≤ (criticalIndex a T : ℝ) := by exact_mod_cast hT.2.1
  have hlarge : 2 * (R * (3 + 3 * W ^ 2)) ≤ d * (criticalIndex a T : ℝ) := by
    have hh := (div_le_iff₀ hd).mp hcountT
    nlinarith
  exact norm_relaxationSaddleRemainder_le_of_gaps hd hn hR hs ht hX hY (hl s hs) (hl t ht)
    hg.1.le hw.2.le hg.2.1 hg.2.2 hlarge

/-- Uniform compact-box bounds with the inverse-square-root scale imply
locally uniform vanishing of the actual two-branch remainder. -/
theorem PowerCounting.tendstoLocallyUniformly_relaxationSaddleRemainder_of_gaps
    {a : ℕ → ℝ} {q A d : ℝ} (h : PowerCounting a q A) (ε : Bool) (hd : 0 < d)
    (hgap : ∀ᶠ T : ℝ in atTop,
      0 < relaxationExactSaddle a ε T ∧
      (∀ r : ℝ, d * (|r| - relaxationExactSaddle a ε T) ^ 2 ≤
        (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re) ∧
      (∀ x v : ℝ, |v| = relaxationExactSaddle a ε T → d * x ^ 2 ≤
        (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re)) :
    TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      relaxationSaddleRemainder a ε T p.1.1 p.1.2 p.2.1 p.2.2) (fun _ => 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨C, hC, hb⟩ := h.eventually_norm_relaxationSaddleRemainder_le_of_gaps ε hd hgap hR.le
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  have hlim : Tendsto (fun T : ℝ => C / Real.sqrt (criticalIndex a T : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcount)).const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [hb, hlim.eventually (Iio_mem_nhds hη)] with T hT hsmall
  intro p hp
  have hpR := (hRK p hp).le
  have hp1 : ‖p.1‖ ≤ R := (le_max_left ‖p.1‖ ‖p.2‖).trans hpR
  have hp2 : ‖p.2‖ ≤ R := (le_max_right ‖p.1‖ ‖p.2‖).trans hpR
  have hs : |p.1.1| ≤ R := (le_max_left |p.1.1| |p.1.2|).trans hp1
  have hX : |p.1.2| ≤ R := (le_max_right |p.1.1| |p.1.2|).trans hp1
  have ht : |p.2.1| ≤ R := (le_max_left |p.2.1| |p.2.2|).trans hp2
  have hY : |p.2.2| ≤ R := (le_max_right |p.2.1| |p.2.2|).trans hp2
  rw [dist_zero_left]
  exact (hT _ _ _ _ hs hX ht hY).trans_lt hsmall

/-- Joint absolute integrability identifies the branch with the source's
iterated integral; in particular almost every inner integral exists. -/
theorem relaxationHorizontalSaddleIntegral_eq_iterated
    {a : ℕ → ℝ} {ε : Bool} {T s X t Y v : ℝ}
    (hi : Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v)) :
    relaxationHorizontalSaddleIntegral a ε T s X t Y v =
      ∫ x : ℝ, ∫ r : ℝ, relaxationHorizontalSaddleIntegrand a ε T s X t Y v (x, r) := by
  exact integral_prod _ hi

/-- Any choice at the transverse crossing gives the same integral and
absolute integrability. This spells out the a.e. crossing convention. -/
theorem relaxationHorizontalSaddleIntegral_crossing_convention
    {a : ℕ → ℝ} {ε : Bool} {T s X t Y v : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : ∀ p, p ≠ (0, v) → f p = relaxationHorizontalSaddleIntegrand a ε T s X t Y v p) :
    (Integrable f ↔ Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v)) ∧
      (∫ p, f p) = relaxationHorizontalSaddleIntegral a ε T s X t Y v := by
  have hae : f =ᵐ[volume] relaxationHorizontalSaddleIntegrand a ε T s X t Y v := by
    have hpoint : ∀ᵐ p : ℝ × ℝ, p ≠ (0, v) := by rw [ae_iff]; simp
    filter_upwards [hpoint] with p hp
    exact hf p hp
  exact ⟨integrable_congr hae, integral_congr_ae hae⟩

/-- Compact supremum of the source remainder norm. Inserting zero gives
the natural value zero also on the empty compact set. -/
def relaxationSaddleRemainderSup (a : ℕ → ℝ) (ε : Bool) (T : ℝ)
    (K : Set ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  sSup (insert 0 ((fun p =>
    ‖relaxationSaddleRemainder a ε T p.1.1 p.1.2 p.2.1 p.2.2‖) '' K))

/-- The compact supremum form of (7.33) and Proposition 7.15's rate,
conditional only on the explicit global phase gaps of Lemma 7.9. -/
theorem PowerCounting.isBigO_relaxationSaddleRemainderSup_of_gaps
    {a : ℕ → ℝ} {q A d : ℝ} (h : PowerCounting a q A) (ε : Bool) (hd : 0 < d)
    (hgap : ∀ᶠ T : ℝ in atTop,
      0 < relaxationExactSaddle a ε T ∧
      (∀ r : ℝ, d * (|r| - relaxationExactSaddle a ε T) ^ 2 ≤
        (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re) ∧
      (∀ x v : ℝ, |v| = relaxationExactSaddle a ε T → d * x ^ 2 ≤
        (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re))
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K) :
    (fun T => relaxationSaddleRemainderSup a ε T K) =O[atTop]
      (fun T => (Real.sqrt (criticalIndex a T : ℝ))⁻¹) := by
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨C, hC, hb⟩ := h.eventually_norm_relaxationSaddleRemainder_le_of_gaps ε hd hgap hR.le
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hb] with T hT
  have hnonneg : 0 ≤ relaxationSaddleRemainderSup a ε T K := by
    apply Real.sSup_nonneg
    intro z hz
    rcases hz with hz | ⟨p, hp, rfl⟩
    · exact le_of_eq hz.symm
    · positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  unfold relaxationSaddleRemainderSup
  refine csSup_le (α := ℝ) ?_ ?_
  · exact ⟨0, Or.inl rfl⟩
  intro z hz
  rcases hz with hz | ⟨p, hp, rfl⟩
  · rw [hz]
    positivity
  · have hpR := (hRK p hp).le
    have hp1 : ‖p.1‖ ≤ R := (le_max_left ‖p.1‖ ‖p.2‖).trans hpR
    have hp2 : ‖p.2‖ ≤ R := (le_max_right ‖p.1‖ ‖p.2‖).trans hpR
    have hs : |p.1.1| ≤ R := (le_max_left |p.1.1| |p.1.2|).trans hp1
    have hX : |p.1.2| ≤ R := (le_max_right |p.1.1| |p.1.2|).trans hp1
    have ht : |p.2.1| ≤ R := (le_max_left |p.2.1| |p.2.2|).trans hp2
    have hY : |p.2.2| ≤ R := (le_max_right |p.2.1| |p.2.2|).trans hp2
    simpa only [div_eq_mul_inv] using hT _ _ _ _ hs hX ht hY

/-- Absolute joint integrability holds uniformly eventually for every
branch and every parameter in a fixed compact box. -/
theorem PowerCounting.eventually_integrable_relaxationHorizontalSaddleIntegrand_of_gaps
    {a : ℕ → ℝ} {q A d : ℝ} (h : PowerCounting a q A) (ε : Bool) (hd : 0 < d)
    (hgap : ∀ᶠ T : ℝ in atTop,
      0 < relaxationExactSaddle a ε T ∧
      (∀ r : ℝ, d * (|r| - relaxationExactSaddle a ε T) ^ 2 ≤
        (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (r : ℂ))).re) ∧
      (∀ x v : ℝ, |v| = relaxationExactSaddle a ε T → d * x ^ 2 ≤
        (relaxationLogPhase a ε T ((x : ℂ) + Complex.I * (v : ℂ))).re -
          (relaxationLogPhase a ε T (Complex.I * (relaxationExactSaddle a ε T : ℂ))).re))
    {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, ∀ s X t Y v : ℝ,
      |s| ≤ R → |X| ≤ R → |t| ≤ R → |Y| ≤ R →
      |v| = relaxationExactSaddle a ε T →
        Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y v) := by
  let W := 3 * limitingSaddleHeight q / 2
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  filter_upwards [hgap, h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_bounds_unconditional ε, h.eventually_relaxationTime_ge_half R,
    tendsto_atTop.1 hcount (2 * (R * (3 + 3 * W ^ 2)) / d)]
      with T hg hT hw htime hcountT
  intro s X t Y v hs hX ht _ hv
  have hl (τ : ℝ) (hτ : |τ| ≤ R) : |relaxationTimeRatio a T τ| ≤ 2 := by
    have hτT := htime τ hτ
    have hτp : 0 < relaxationTime a T τ := (half_pos hT.1).trans_le hτT
    rw [abs_of_pos (relaxationTimeRatio_pos a hT.1 hτp)]
    exact relaxationTimeRatio_le_two a hT.1 hτT
  have hlarge : 2 * (R * (3 + 3 * W ^ 2)) ≤ d * (criticalIndex a T : ℝ) := by
    have hh := (div_le_iff₀ hd).mp hcountT
    nlinarith
  exact (integrable_and_norm_relaxationHorizontalSaddleIntegral_le (Y := Y)
    hd hT.2.1 hR hs ht hX (hl s hs) (hl t ht) hg.1.le hw.2.le hv
    hg.2.1 (fun x => hg.2.2 x v hv) hlarge).1

end InfiniteDyson
