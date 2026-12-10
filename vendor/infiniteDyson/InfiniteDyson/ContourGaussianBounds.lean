module

public import InfiniteDyson.CanonicalGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Assiotis–Li, arXiv:2609.26386v1, Lemma 3.7, HTML lines 742–766.
Source proof map: lines 753–758 give the exact heat formulas and positive
margin `1 / T - gamma2 - ε`; line 759 gives ray denominator separation and
the compact horizontal reciprocal bound; line 761 is the exact crossing
distance; lines 764–766 give both actual real spatial derivatives and their
polynomial factors. `analyticContourCore_spatial_gaussian_bounds_on_compact`
exports all three operators with the source's compact-set quantifiers.
The source analytic core J is separated from the fixed-contour tangent;
`contourIntegral_eq_integral_contourIntegrand` checks exact agreement with
the existing kernel definition. No existing definition is modified.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

/-- The analytic integrand J in Lemma 3.7, before multiplication by the tangent. -/
def analyticContourCore {b : ℝ} (v : ExtendedInitial b)
    (s x t y : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
    (Complex.I * (u : ℂ) - z)⁻¹ *
      (v.canonical (Complex.I * (u : ℂ)) / v.canonical z)

/-- Explicit pointwise amplitude of the existing joint contour integral. -/
def contourIntegrand {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) : ℂ :=
  analyticContourCore v s x t y (contourPoint sign q) u * contourTangent sign q

 
theorem contourIntegral_eq_integral_contourIntegrand {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign : ℝ) :
    contourIntegral v s x t y sign =
      ∫ p : ℝ × ℝ, contourIntegrand v s x t y sign p.1 p.2 := rfl

/-- Exact heat-kernel norm, with the real Gaussian exponent displayed. -/
theorem norm_heat_eq (s : ℝ) (x z : ℂ) :
    ‖heat s x z‖ = (Real.sqrt (2 * Real.pi * s))⁻¹ *
      Real.exp (-((x - z) ^ 2).re / (2 * s)) := by
  unfold heat
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  congr 2
  have h2 : (2 : ℂ) * (s : ℂ) = ((2 * s : ℝ) : ℂ) := by simp
  rw [h2, Complex.div_ofReal_re, Complex.neg_re]

/-- The exact inner heat factor in the proof of Lemma 3.7. -/
theorem norm_heat_inner_eq (t y u : ℝ) :
    ‖heat t (-Complex.I * (y : ℂ)) (u : ℂ)‖ =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp ((y ^ 2 - u ^ 2) / (2 * t)) := by
  rw [norm_heat_eq]
  congr 2
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.I_re,
    Complex.ofReal_re, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im]
  ring

/-- The exact outer heat factor on either sloped ray. -/
theorem norm_heat_outer_eq_on_ray {z : ℂ} (s x : ℝ)
    (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖heat s (x : ℂ) z‖ = (Real.sqrt (2 * Real.pi * s))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * x * z.re + (2 / 3 : ℝ) * z.re ^ 2) / (2 * s)) := by
  rw [norm_heat_eq]
  congr 2
  have hquad : (((x : ℂ) - z) ^ 2).re =
      x ^ 2 - 2 * x * z.re + (2 / 3 : ℝ) * z.re ^ 2 := by
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im]
    nlinarith
  rw [hquad]

/-- Exact distance to a horizontal contour crossing, including its zero value. -/
theorem norm_crossing_difference (sign q u : ℝ) :
    ‖Complex.I * (u : ℂ) - ((q : ℂ) + (sign : ℂ) * Complex.I)‖ =
      Real.sqrt (q ^ 2 + (u - sign) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.sub_im,
    Complex.mul_im, Complex.add_im]
  congr 1
  ring

/-- On either sloped ray the Cauchy denominator is separated by the real coordinate. -/
theorem inv_norm_crossing_difference_le_on_rays {sign q : ℝ}
    (hq : Real.sqrt 3 ≤ |q|) (u : ℝ) :
    ‖Complex.I * (u : ℂ) - contourPoint sign q‖⁻¹ ≤ (Real.sqrt 3)⁻¹ := by
  have hs3 : 0 < Real.sqrt (3 : ℝ) := by positivity
  apply inv_anti₀ hs3
  apply hq.trans
  simpa only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, zero_mul, mul_zero, sub_zero, contourPoint_re,
    zero_sub, abs_neg] using
    Complex.abs_re_le_norm (Complex.I * (u : ℂ) - contourPoint sign q)

private theorem heat_prefactor_le {a s : ℝ} (ha : 0 < a) (hs : a ≤ s) :
    (Real.sqrt (2 * Real.pi * s))⁻¹ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ := by
  apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_pos]

private theorem inner_gaussian_exponent_le {a T t L y g u : ℝ}
    (ha : 0 < a) (ht : t ∈ Icc a T) (_hL : 0 ≤ L) (hy : |y| ≤ L) :
    (y ^ 2 - u ^ 2) / (2 * t) + g / 2 * u ^ 2 ≤
      L ^ 2 / (2 * a) - (1 / T - g) / 2 * u ^ 2 := by
  have hy2 : y ^ 2 ≤ L ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hydiv : y ^ 2 / (2 * t) ≤ L ^ 2 / (2 * a) :=
    div_le_div₀ (sq_nonneg L) hy2 (by positivity) (by linarith [ht.1])
  have hudiv : u ^ 2 / (2 * T) ≤ u ^ 2 / (2 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by linarith [ht.1]) (by linarith [ht.2])
  have hid : (y ^ 2 - u ^ 2) / (2 * t) + g / 2 * u ^ 2 =
      y ^ 2 / (2 * t) - u ^ 2 / (2 * t) + g / 2 * u ^ 2 := by ring
  have hid' : L ^ 2 / (2 * a) - (1 / T - g) / 2 * u ^ 2 =
      L ^ 2 / (2 * a) - u ^ 2 / (2 * T) + g / 2 * u ^ 2 := by ring
  rw [hid, hid']
  linarith

private theorem outer_gaussian_exponent_le {a T s L x g : ℝ} {z : ℂ}
    (ha : 0 < a) (hs : s ∈ Icc a T) (hL : 0 ≤ L) (hx : |x| ≤ L)
    (hz : 0 ≤ (z ^ 2).re) :
    -(x ^ 2 - 2 * x * z.re + (z ^ 2).re) / (2 * s) + g / 2 * (z ^ 2).re ≤
      L / a * ‖z‖ - (1 / T - g) / 2 * (z ^ 2).re := by
  have hxz : x * z.re ≤ L * ‖z‖ := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hx (Complex.abs_re_le_norm z) (abs_nonneg _) hL
  have hcross : x * z.re / s ≤ L * ‖z‖ / a :=
    div_le_div₀ (mul_nonneg hL (norm_nonneg _)) hxz ha hs.1
  have hsq : 0 ≤ x ^ 2 / (2 * s) := div_nonneg (sq_nonneg _) (by linarith [hs.1])
  have hquad : (z ^ 2).re / (2 * T) ≤ (z ^ 2).re / (2 * s) :=
    div_le_div_of_nonneg_left hz (by linarith [hs.1]) (by linarith [hs.2])
  have hid : -(x ^ 2 - 2 * x * z.re + (z ^ 2).re) / (2 * s) + g / 2 * (z ^ 2).re =
      -(x ^ 2 / (2 * s)) + x * z.re / s - (z ^ 2).re / (2 * s) + g / 2 * (z ^ 2).re := by ring
  have hid' : L / a * ‖z‖ - (1 / T - g) / 2 * (z ^ 2).re =
      L * ‖z‖ / a - (z ^ 2).re / (2 * T) + g / 2 * (z ^ 2).re := by ring
  rw [hid, hid']
  linarith

/-- Uniform Gaussian decay of the inner heat factor times the canonical numerator. -/
theorem norm_heat_inner_mul_canonical_le {b : ℝ} (v : ExtendedInitial b)
    {a T t L C g y u : ℝ} (ha : 0 < a) (ht : t ∈ Icc a T)
    (hL : 0 ≤ L) (hy : |y| ≤ L) (hC : 0 ≤ C)
    (hE : ‖v.canonical (Complex.I * (u : ℂ))‖ ≤ C * Real.exp (g / 2 * u ^ 2)) :
    ‖heat t (-Complex.I * (y : ℂ)) (u : ℂ) * v.canonical (Complex.I * (u : ℂ))‖ ≤
      ((Real.sqrt (2 * Real.pi * a))⁻¹ * C * Real.exp (L ^ 2 / (2 * a))) *
        Real.exp (-(1 / T - g) / 2 * u ^ 2) := by
  rw [norm_mul, norm_heat_inner_eq]
  calc
    _ ≤ ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp ((y ^ 2 - u ^ 2) / (2 * t))) *
        (C * Real.exp (g / 2 * u ^ 2)) := by gcongr
    _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ * C) *
        Real.exp ((y ^ 2 - u ^ 2) / (2 * t) + g / 2 * u ^ 2) := by
      rw [Real.exp_add]
      ring
    _ ≤ ((Real.sqrt (2 * Real.pi * a))⁻¹ * C) *
        Real.exp (L ^ 2 / (2 * a) - (1 / T - g) / 2 * u ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (heat_prefactor_le ha ht.1) hC
      · exact Real.exp_le_exp.mpr (inner_gaussian_exponent_le ha ht hL hy)
      · exact (Real.exp_pos _).le
      · positivity
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf

/-- Exact outer real-coordinate formula, useful on both horizontal segments and rays. -/
theorem norm_heat_outer_eq (s x : ℝ) (z : ℂ) :
    ‖heat s (x : ℂ) z‖ = (Real.sqrt (2 * Real.pi * s))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * x * z.re + (z ^ 2).re) / (2 * s)) := by
  rw [norm_heat_eq]
  congr 2
  congr 1
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im]
  ring

/-- Uniform outer heat/reciprocal estimate on the sloped contour. -/
theorem norm_heat_outer_mul_inv_canonical_le_on_ray {b : ℝ} (v : ExtendedInitial b)
    {a T s L C g x : ℝ} {z : ℂ} (ha : 0 < a) (hs : s ∈ Icc a T)
    (hL : 0 ≤ L) (hx : |x| ≤ L) (hC : 0 ≤ C)
    (hz : z.re ^ 2 = 3 * z.im ^ 2)
    (hE : ‖v.canonical z‖⁻¹ ≤ C * Real.exp (g / 2 * (z ^ 2).re)) :
    ‖heat s (x : ℂ) z‖ * ‖v.canonical z‖⁻¹ ≤
      ((Real.sqrt (2 * Real.pi * a))⁻¹ * C) *
        Real.exp (L / a * ‖z‖ - (1 / T - g) / 4 * ‖z‖ ^ 2) := by
  have hz0 : 0 ≤ (z ^ 2).re := by
    have hnorm := norm_sq_eq_two_re_sq_on_ray hz
    nlinarith [sq_nonneg ‖z‖]
  rw [norm_heat_outer_eq]
  calc
    _ ≤ ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp
        (-(x ^ 2 - 2 * x * z.re + (z ^ 2).re) / (2 * s))) *
        (C * Real.exp (g / 2 * (z ^ 2).re)) := by gcongr
    _ = ((Real.sqrt (2 * Real.pi * s))⁻¹ * C) *
        Real.exp (-(x ^ 2 - 2 * x * z.re + (z ^ 2).re) / (2 * s) + g / 2 * (z ^ 2).re) := by
      rw [Real.exp_add]
      ring
    _ ≤ ((Real.sqrt (2 * Real.pi * a))⁻¹ * C) *
        Real.exp (L / a * ‖z‖ - (1 / T - g) / 2 * (z ^ 2).re) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (heat_prefactor_le ha hs.1) hC
      · exact Real.exp_le_exp.mpr (outer_gaussian_exponent_le ha hs hL hx hz0)
      · exact (Real.exp_pos _).le
      · positivity
    _ = _ := by rw [norm_sq_eq_two_re_sq_on_ray hz]; congr 2; ring

/-- The outer heat factor is uniformly bounded on either horizontal segment. -/
theorem norm_heat_outer_le_on_horizontal {a s sign : ℝ}
    (ha : 0 < a) (hs : a ≤ s) (hsign : |sign| = 1) (x q : ℝ) :
    ‖heat s (x : ℂ) ((q : ℂ) + (sign : ℂ) * Complex.I)‖ ≤
      (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (1 / (2 * a)) := by
  have hsign2 : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hquad : (((x : ℂ) - ((q : ℂ) + (sign : ℂ) * Complex.I)) ^ 2).re =
      (x - q) ^ 2 - 1 := by
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.add_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im]
    nlinarith
  rw [norm_heat_eq, hquad]
  apply mul_le_mul (heat_prefactor_le ha hs)
  · apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (x - q) ^ 2 / (2 * s) := div_nonneg (sq_nonneg _) (by linarith)
    have hdiv : 1 / (2 * s) ≤ 1 / (2 * a) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hid : -((x - q) ^ 2 - 1) / (2 * s) = 1 / (2 * s) - (x - q) ^ 2 / (2 * s) := by ring
    rw [hid]
    linarith
  · exact (Real.exp_pos _).le
  · positivity

/-- Factorisation of the norm of J into its inner Gaussian, outer Gaussian and Cauchy terms. -/
theorem norm_analyticContourCore_eq {b : ℝ} (v : ExtendedInitial b)
    (s x t y : ℝ) (z : ℂ) (u : ℝ) :
    ‖analyticContourCore v s x t y z u‖ =
      ‖heat t (-Complex.I * (y : ℂ)) (u : ℂ) * v.canonical (Complex.I * (u : ℂ))‖ *
        (‖heat s (x : ℂ) z‖ * ‖v.canonical z‖⁻¹) *
        ‖Complex.I * (u : ℂ) - z‖⁻¹ := by
  simp only [analyticContourCore, norm_mul, norm_inv, div_eq_mul_inv]
  ring

private theorem norm_I_mul_real_sq (u : ℝ) : ‖Complex.I * (u : ℂ)‖ ^ 2 = u ^ 2 := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A quantitative ray estimate with the exact positive time margin left visible. -/
theorem norm_analyticContourCore_le_on_rays {b : ℝ} (v : ExtendedInitial b)
    {a T s t L C g x y sign q u : ℝ} (ha : 0 < a)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) (hL : 0 ≤ L)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hC : 0 ≤ C)
    (hsign : |sign| = 1) (hq : Real.sqrt 3 ≤ |q|)
    (hE : ∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (g / 2 * ‖z‖ ^ 2))
    (hI : ‖v.canonical (contourPoint sign q)‖⁻¹ ≤
      C * Real.exp (g / 2 * ((contourPoint sign q) ^ 2).re)) :
    ‖analyticContourCore v s x t y (contourPoint sign q) u‖ ≤
      (((Real.sqrt (2 * Real.pi * a))⁻¹ * C * Real.exp (L ^ 2 / (2 * a))) *
        ((Real.sqrt (2 * Real.pi * a))⁻¹ * C) * (Real.sqrt 3)⁻¹) *
      Real.exp (-(1 / T - g) / 2 * u ^ 2 + L / a * ‖contourPoint sign q‖ -
        (1 / T - g) / 4 * ‖contourPoint sign q‖ ^ 2) := by
  have hnum : ‖v.canonical (Complex.I * (u : ℂ))‖ ≤ C * Real.exp (g / 2 * u ^ 2) := by
    simpa only [norm_I_mul_real_sq] using hE (Complex.I * (u : ℂ))
  rw [norm_analyticContourCore_eq]
  calc
    _ ≤ ((((Real.sqrt (2 * Real.pi * a))⁻¹ * C * Real.exp (L ^ 2 / (2 * a))) *
        Real.exp (-(1 / T - g) / 2 * u ^ 2)) *
        (((Real.sqrt (2 * Real.pi * a))⁻¹ * C) *
        Real.exp (L / a * ‖contourPoint sign q‖ - (1 / T - g) / 4 * ‖contourPoint sign q‖ ^ 2))) *
        (Real.sqrt 3)⁻¹ := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact norm_heat_inner_mul_canonical_le v ha ht hL hy hC hnum
        · exact norm_heat_outer_mul_inv_canonical_le_on_ray v ha hs hL hx hC
            (contourPoint_ray_sq hsign hq) hI
        · positivity
        · positivity
      · exact inv_norm_crossing_difference_le_on_rays hq u
      · positivity
      · positivity
    _ = _ := by simp only [Real.exp_sub, Real.exp_add]; ring

/-- A quantitative horizontal estimate with the exact crossing singularity. -/
theorem norm_analyticContourCore_le_on_horizontal {b : ℝ} (v : ExtendedInitial b)
    {a T s t L C B g x y sign q u : ℝ} (ha : 0 < a)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) (hL : 0 ≤ L)
    (hy : |y| ≤ L) (hC : 0 ≤ C) (_hB : 0 ≤ B) (hsign : |sign| = 1)
    (hE : ∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (g / 2 * ‖z‖ ^ 2))
    (hI : ‖v.canonical ((q : ℂ) + (sign : ℂ) * Complex.I)‖⁻¹ ≤ B) :
    ‖analyticContourCore v s x t y ((q : ℂ) + (sign : ℂ) * Complex.I) u‖ ≤
      (((Real.sqrt (2 * Real.pi * a))⁻¹ * C * Real.exp (L ^ 2 / (2 * a))) *
        ((Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (1 / (2 * a)) * B)) *
      Real.exp (-(1 / T - g) / 2 * u ^ 2) * (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by
  have hnum : ‖v.canonical (Complex.I * (u : ℂ))‖ ≤ C * Real.exp (g / 2 * u ^ 2) := by
    simpa only [norm_I_mul_real_sq] using hE (Complex.I * (u : ℂ))
  rw [norm_analyticContourCore_eq, norm_crossing_difference]
  calc
    _ ≤ ((((Real.sqrt (2 * Real.pi * a))⁻¹ * C * Real.exp (L ^ 2 / (2 * a))) *
        Real.exp (-(1 / T - g) / 2 * u ^ 2)) *
        (((Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (1 / (2 * a))) * B)) *
        (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul
      · exact norm_heat_inner_mul_canonical_le v ha ht hL hy hC hnum
      · exact mul_le_mul (norm_heat_outer_le_on_horizontal ha hs.1 hsign x q) hI
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      · positivity
      · positivity
    _ = _ := by ring

/-- The identity case of (3.7)–(3.8), strengthened by omitting the polynomial factor.
The tangent of the parametrized contour is included in the amplitude. -/
def ContourGaussianBound {b : ℝ} (v : ExtendedInitial b) (a T L c C : ℝ) : Prop :=
  ∀ s ∈ Icc a T, ∀ t ∈ Icc a T, ∀ x : ℝ, |x| ≤ L → ∀ y : ℝ, |y| ≤ L →
    ∀ sign : ℝ, |sign| = 1 → ∀ q u : ℝ,
      (Real.sqrt 3 ≤ |q| →
        ‖contourIntegrand v s x t y sign q u‖ ≤
          C * Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖)) ∧
      (|q| ≤ Real.sqrt 3 →
        ‖contourIntegrand v s x t y sign q u‖ ≤
          C * Real.exp (-c * u ^ 2) * (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹)

/-- The piecewise fixed-contour tangent is uniformly bounded. -/
theorem norm_contourTangent_le_two (sign q : ℝ) (hsign : |sign| = 1) :
    ‖contourTangent sign q‖ ≤ 2 := by
  have hs3 : 1 ≤ Real.sqrt (3 : ℝ) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hsi : (Real.sqrt (3 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs3
  have hslope : |contourSlope q| ≤ 1 := by
    unfold contourSlope
    split_ifs <;> simp only [abs_neg, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), abs_zero] <;> linarith
  unfold contourTangent
  calc
    _ ≤ 1 + ‖((sign * contourSlope q : ℝ) : ℂ) * Complex.I‖ := by
      simpa only [norm_one] using norm_add_le (1 : ℂ) _
    _ = 1 + |contourSlope q| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsign, one_mul]
    _ ≤ 2 := by linarith

/-- The explicit Gaussian bounds are uniform over every canonical function with the same
canonical upper, ray reciprocal and compact horizontal reciprocal bounds. -/
theorem exists_contourGaussianBound_of_canonical_bounds {b a T L C B g : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (hC : 0 < C) (hB : 0 < B)
    (hgap : 0 < 1 / T - g) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ExtendedInitial b,
      (∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (g / 2 * ‖z‖ ^ 2)) →
      (∀ sign : ℝ, |sign| = 1 → ∀ q : ℝ,
        ‖v.canonical (contourPoint sign q)‖⁻¹ ≤
          C * Real.exp (g / 2 * ((contourPoint sign q) ^ 2).re)) →
      (∀ z ∈ horizontalContour, ‖v.canonical z‖⁻¹ ≤ B) →
      ContourGaussianBound v a T L ((1 / T - g) / 4) K := by
  let P := (Real.sqrt (2 * Real.pi * a))⁻¹
  let U := P * C * Real.exp (L ^ 2 / (2 * a))
  let V := P * C
  let R := U * V * (Real.sqrt 3)⁻¹
  let H := U * (P * Real.exp (1 / (2 * a)) * B)
  let K := 2 * R + 2 * H + L / a + 1
  have hP : 0 < P := by dsimp only [P]; positivity
  have hU : 0 < U := mul_pos (mul_pos hP hC) (Real.exp_pos _)
  have hV : 0 < V := mul_pos hP hC
  have hR : 0 < R := by dsimp only [R]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hLa : 0 ≤ L / a := div_nonneg hL ha.le
  have hRK : 2 * R ≤ K := by dsimp only [K]; linarith
  have hHK : 2 * H ≤ K := by dsimp only [K]; linarith
  have hLK : L / a ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro v hE hI hHorz s hs t ht x hx y hy sign hsign q u
  have htan := norm_contourTangent_le_two sign q hsign
  constructor
  · intro hq
    have hbase := norm_analyticContourCore_le_on_rays v (u := u) ha hs ht hL hx hy hC.le hsign hq hE (hI sign hsign q)
    change ‖analyticContourCore v s x t y (contourPoint sign q) u * contourTangent sign q‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (R * Real.exp (-(1 / T - g) / 2 * u ^ 2 + L / a * ‖contourPoint sign q‖ -
          (1 / T - g) / 4 * ‖contourPoint sign q‖ ^ 2)) * 2 :=
        mul_le_mul hbase htan (norm_nonneg _) (by positivity)
      _ = (2 * R) * Real.exp (-(1 / T - g) / 2 * u ^ 2 + L / a * ‖contourPoint sign q‖ -
          (1 / T - g) / 4 * ‖contourPoint sign q‖ ^ 2) := by ring
      _ ≤ K * Real.exp (-((1 / T - g) / 4) * u ^ 2 - ((1 / T - g) / 4) *
          ‖contourPoint sign q‖ ^ 2 + K * ‖contourPoint sign q‖) := by
        apply mul_le_mul hRK
        · apply Real.exp_le_exp.mpr
          have hlinear := mul_le_mul_of_nonneg_right hLK (norm_nonneg (contourPoint sign q))
          nlinarith [sq_nonneg u]
        · exact (Real.exp_pos _).le
        · exact hK.le
  · intro hq
    have hhorz := contourPoint_eq_horizontal (sign := sign) hq
    have hinv : ‖v.canonical ((q : ℂ) + (sign : ℂ) * Complex.I)‖⁻¹ ≤ B := by
      rw [← hhorz]
      exact hHorz _ (contourPoint_mem_horizontalContour hsign hq)
    have hbase := norm_analyticContourCore_le_on_horizontal v (u := u) (x := x) ha hs ht hL hy hC.le hB.le hsign hE hinv
    change ‖analyticContourCore v s x t y (contourPoint sign q) u * contourTangent sign q‖ ≤ _
    rw [norm_mul]
    rw [← hhorz] at hbase
    calc
      _ ≤ (H * Real.exp (-(1 / T - g) / 2 * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹) * 2 :=
        mul_le_mul hbase htan (norm_nonneg _) (by positivity)
      _ = (2 * H) * Real.exp (-(1 / T - g) / 2 * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by ring
      _ ≤ K * Real.exp (-((1 / T - g) / 4) * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul hHK
        · apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg u]
        · exact (Real.exp_pos _).le
        · exact hK.le

/-- Lemma 3.7 for the identity operator, uniformly on the time/spatial box and
for both contour components, with the same constants for all large n and the limit.
The bound is stronger than (3.7)–(3.8): its polynomial factor can be omitted. -/
theorem contourIntegrand_gaussian_bounds {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {a T L : ℝ} (ha : 0 < a) (_haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ n ≥ N, ContourGaussianBound (u n) a T L c C) ∧
      ContourGaussianBound v a T L c C := by
  have hmargin : 0 < 1 / T - v.gamma2 := by
    have hgt : v.gamma2 < 1 / T := (lt_div_iff₀ hT.1).mpr hT.2
    linarith
  let ε := (1 / T - v.gamma2) / 2
  have he : 0 < ε := by dsimp only [ε]; positivity
  have hgap : 0 < 1 / T - (v.gamma2 + ε) := by dsimp only [ε]; linarith
  obtain ⟨C₀, hC₀, N₀, hupper, hinverse, hvupper, hvinverse⟩ := canonical_growth_bounds hb h he
  obtain ⟨B, hB, hcompact, hvcompact⟩ := h.eventually_inv_norm_canonical_bounded_on_compact hb
    isCompact_horizontalContour (fun _ hz => im_ne_zero_of_mem_horizontalContour hz)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hcompact
  obtain ⟨C, hC, hbound⟩ := exists_contourGaussianBound_of_canonical_bounds
    ha hL hC₀ hB hgap (b := b)
  refine ⟨(1 / T - (v.gamma2 + ε)) / 4, by positivity, C, hC, max N₀ N₁, ?_, ?_⟩
  · intro n hn
    exact hbound (u n) (hupper n ((le_max_left _ _).trans hn))
      (hinverse n ((le_max_left _ _).trans hn)) (hN₁ n ((le_max_right _ _).trans hn))
  · exact hbound v hvupper hvinverse hvcompact

theorem hasDerivAt_heat_first_real (s x : ℝ) (z : ℂ) :
    HasDerivAt (fun r : ℝ => heat s (r : ℂ) z)
      (-((x : ℂ) - z) / (s : ℂ) * heat s (x : ℂ) z) x := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ) - z) (1 : ℂ) x :=
    ((hasDerivAt_id x).ofReal_comp).sub_const z
  have he := (((hc.pow 2).neg).div_const (2 * (s : ℂ))).cexp
  have hh := he.const_mul ((Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹)
  convert hh using 1
  · funext r
    rfl
  · dsimp only [heat, Pi.neg_apply, Pi.pow_apply]
    norm_num only [Nat.reduceSub, pow_one, Complex.ofReal_ofNat]
    ring

theorem hasDerivAt_heat_inner_real (t y u : ℝ) :
    HasDerivAt (fun r : ℝ => heat t (-Complex.I * (r : ℂ)) (u : ℂ))
      (((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ) *
        heat t (-Complex.I * (y : ℂ)) (u : ℂ)) y := by
  have hc : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ) - (u : ℂ)) (-Complex.I) y := by
    simpa only [Complex.ofReal_one, mul_one, id_eq] using
      (((hasDerivAt_id y).ofReal_comp).const_mul (-Complex.I)).sub_const (u : ℂ)
  have he := (((hc.pow 2).neg).div_const (2 * (t : ℂ))).cexp
  have hh := he.const_mul ((Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹)
  convert hh using 1
  · funext r
    rfl
  · dsimp only [heat, Pi.neg_apply, Pi.pow_apply]
    norm_num only [Nat.reduceSub, pow_one, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem hasDerivAt_analyticContourCore_x {b : ℝ} (v : ExtendedInitial b)
    (s x t y : ℝ) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => analyticContourCore v s r t y z u)
      (-((x : ℂ) - z) / (s : ℂ) * analyticContourCore v s x t y z u) x := by
  have h := (((hasDerivAt_heat_first_real s x z).mul_const
    (heat t (-Complex.I * (y : ℂ)) (u : ℂ))).mul_const
    (Complex.I * (u : ℂ) - z)⁻¹).mul_const
    (v.canonical (Complex.I * (u : ℂ)) / v.canonical z)
  convert h using 1 <;> simp only [analyticContourCore]
  ring

theorem hasDerivAt_analyticContourCore_y {b : ℝ} (v : ExtendedInitial b)
    (s x t y : ℝ) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => analyticContourCore v s x t r z u)
      (((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ) * analyticContourCore v s x t y z u) y := by
  have h := ((((hasDerivAt_heat_inner_real t y u).const_mul
    (heat s (x : ℂ) z))).mul_const
    (Complex.I * (u : ℂ) - z)⁻¹).mul_const
    (v.canonical (Complex.I * (u : ℂ)) / v.canonical z)
  convert h using 1 <;> simp only [analyticContourCore]
  ring

theorem hasDerivAt_contourIntegrand_x {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) :
    HasDerivAt (fun r : ℝ => contourIntegrand v s r t y sign q u)
      (-((x : ℂ) - contourPoint sign q) / (s : ℂ) * contourIntegrand v s x t y sign q u) x := by
  convert (hasDerivAt_analyticContourCore_x v s x t y (contourPoint sign q) u).mul_const
    (contourTangent sign q) using 1 <;> simp only [contourIntegrand]
  ring

theorem hasDerivAt_contourIntegrand_y {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) :
    HasDerivAt (fun r : ℝ => contourIntegrand v s x t r sign q u)
      (((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ) * contourIntegrand v s x t y sign q u) y := by
  convert (hasDerivAt_analyticContourCore_y v s x t y (contourPoint sign q) u).mul_const
    (contourTangent sign q) using 1 <;> simp only [contourIntegrand]
  ring

inductive ContourSpatialOperator where
  | identity
  | first
  | second
  deriving DecidableEq

def contourSpatialDerivative {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) : ℂ :=
  match D with
  | .identity => contourIntegrand v s x t y sign q u
  | .first => deriv (fun r : ℝ => contourIntegrand v s r t y sign q u) x
  | .second => deriv (fun r : ℝ => contourIntegrand v s x t r sign q u) y

@[simp] theorem contourSpatialDerivative_identity {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) :
    contourSpatialDerivative .identity v s x t y sign q u = contourIntegrand v s x t y sign q u := rfl

@[simp] theorem contourSpatialDerivative_first {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) :
    contourSpatialDerivative .first v s x t y sign q u =
      (-((x : ℂ) - contourPoint sign q) / (s : ℂ)) * contourIntegrand v s x t y sign q u :=
  (hasDerivAt_contourIntegrand_x v s x t y sign q u).deriv

@[simp] theorem contourSpatialDerivative_second {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign q u : ℝ) :
    contourSpatialDerivative .second v s x t y sign q u =
      (((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ)) * contourIntegrand v s x t y sign q u :=
  (hasDerivAt_contourIntegrand_y v s x t y sign q u).deriv

private theorem norm_first_multiplier_le {a s x L : ℝ} {z : ℂ}
    (ha : 0 < a) (hs : a ≤ s) (hL : 0 ≤ L) (hx : |x| ≤ L) :
    ‖-((x : ℂ) - z) / (s : ℂ)‖ ≤ (L + ‖z‖) / a := by
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le hs)]
  apply div_le_div₀ (by positivity) _ ha hs
  exact (norm_sub_le (x : ℂ) z).trans (by simpa using add_le_add_right hx ‖z‖)

private theorem norm_second_multiplier_le {a t y L u : ℝ}
    (ha : 0 < a) (ht : a ≤ t) (hL : 0 ≤ L) (hy : |y| ≤ L) :
    ‖((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ)‖ ≤ (L + |u|) / a := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le ht)]
  apply div_le_div₀ (by positivity) _ ha ht
  apply (norm_sub_le (y : ℂ) (Complex.I * (u : ℂ))).trans
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

private theorem multiplier_le_polynomial {a L r U : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 ≤ r) (hU : 0 ≤ U) :
    1 ≤ (1 + (L + 3) / a) * (1 + U + r) ^ 2 ∧
    (L + r) / a ≤ (1 + (L + 3) / a) * (1 + U + r) ^ 2 ∧
    (L + U) / a ≤ (1 + (L + 3) / a) * (1 + U + r) ^ 2 := by
  let P := 1 + U + r
  let A := 1 + (L + 3) / a
  have hP : 1 ≤ P := by dsimp only [P]; linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hA : 1 ≤ A := by
    dsimp only [A]
    have hdiv : 0 ≤ (L + 3) / a := by positivity
    linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hLA : (L + 3) / a ≤ A := by dsimp only [A]; linarith
  have hdiv0 : 0 ≤ (L + 3) / a := by positivity
  have hh (w : ℝ) (hw : L + w ≤ (L + 3) * P) :
      (L + w) / a ≤ A * P ^ 2 := by
    calc
      _ ≤ ((L + 3) * P) / a := div_le_div_of_nonneg_right hw ha.le
      _ = ((L + 3) / a) * P := by ring
      _ ≤ A * P ^ 2 := mul_le_mul hLA hP2 hP0 hA0
  refine ⟨?_, hh r ?_, hh U ?_⟩
  · nlinarith
  · dsimp only [P]
    nlinarith [mul_nonneg hL hr, mul_nonneg hL hU]
  · dsimp only [P]
    nlinarith [mul_nonneg hL hr, mul_nonneg hL hU]

private theorem norm_contourPoint_le_two_horizontal {sign q : ℝ}
    (hsign : |sign| = 1) (hq : |q| ≤ Real.sqrt 3) : ‖contourPoint sign q‖ ≤ 2 := by
  have hsign2 : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hq2 : q ^ 2 ≤ 3 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg q) hq 2
    rw [sq_abs, Real.sq_sqrt (by norm_num)] at hpow
    exact hpow
  have hn : ‖contourPoint sign q‖ ^ 2 = q ^ 2 + 1 := by
    rw [contourPoint_eq_horizontal hq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    nlinarith
  nlinarith [norm_nonneg (contourPoint sign q)]

/-- The source family D = identity, d/dx, d/dy, now with its displayed polynomial factors. -/
def ContourSpatialGaussianBound {b : ℝ} (v : ExtendedInitial b) (a T L c C : ℝ) : Prop :=
  ∀ D : ContourSpatialOperator, ∀ s ∈ Set.Icc a T, ∀ t ∈ Set.Icc a T,
    ∀ x : ℝ, |x| ≤ L → ∀ y : ℝ, |y| ≤ L → ∀ sign : ℝ, |sign| = 1 → ∀ q u : ℝ,
      (Real.sqrt 3 ≤ |q| →
        ‖contourSpatialDerivative D v s x t y sign q u‖ ≤
          C * (1 + |u| + ‖contourPoint sign q‖) ^ 2 *
          Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖)) ∧
      (|q| ≤ Real.sqrt 3 →
        ‖contourSpatialDerivative D v s x t y sign q u‖ ≤
          C * (1 + |u|) ^ 2 * Real.exp (-c * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹)

/-- A uniform constant absorbs the spatial derivative multipliers in Lemma 3.7. -/
theorem ContourGaussianBound.spatial {b a T L c C : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ExtendedInitial b,
      ContourGaussianBound v a T L c C → ContourSpatialGaussianBound v a T L c K := by
  let A := 1 + ((L + 2) + 3) / a
  let K := A * C + C
  have hA : 0 < A := by dsimp only [A]; positivity
  have hK : 0 < K := add_pos (mul_pos hA hC) hC
  have hCK : C ≤ K := by dsimp only [K]; nlinarith
  have hACK : A * C ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro v hv D s hs t ht x hx y hy sign hsign q u
  have hbase := hv s hs t ht x hx y hy sign hsign q u
  constructor
  · intro hq
    let P := 1 + |u| + ‖contourPoint sign q‖
    have hfac := multiplier_le_polynomial ha (show 0 ≤ L + 2 by linarith)
      (norm_nonneg (contourPoint sign q)) (abs_nonneg u)
    have hnorm : ‖contourSpatialDerivative D v s x t y sign q u‖ ≤
        (A * P ^ 2) * ‖contourIntegrand v s x t y sign q u‖ := by
      cases D with
      | identity =>
        simp only [contourSpatialDerivative_identity]
        exact le_mul_of_one_le_left (norm_nonneg _) hfac.1
      | first =>
        rw [contourSpatialDerivative_first, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_first_multiplier_le ha hs.1 hL hx).trans
          ((div_le_div_of_nonneg_right (by linarith : L + ‖contourPoint sign q‖ ≤ L + 2 + ‖contourPoint sign q‖) ha.le).trans hfac.2.1)
      | second =>
        rw [contourSpatialDerivative_second, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_second_multiplier_le ha ht.1 hL hy).trans
          ((div_le_div_of_nonneg_right (by linarith : L + |u| ≤ L + 2 + |u|) ha.le).trans hfac.2.2)
    calc
      _ ≤ (A * P ^ 2) * (C * Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖)) :=
        hnorm.trans (mul_le_mul_of_nonneg_left (hbase.1 hq) (by positivity))
      _ = (A * C) * P ^ 2 * Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖) := by ring
      _ ≤ K * P ^ 2 * Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + K * ‖contourPoint sign q‖) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hACK (sq_nonneg _)
        · apply Real.exp_le_exp.mpr
          have hlin := mul_le_mul_of_nonneg_right hCK (norm_nonneg (contourPoint sign q))
          linarith
        · exact (Real.exp_pos _).le
        · positivity
  · intro hq
    let P := 1 + |u|
    have hz := norm_contourPoint_le_two_horizontal hsign hq
    have hfac := multiplier_le_polynomial ha (show 0 ≤ L + 2 by linarith)
      (show 0 ≤ (0 : ℝ) by positivity) (abs_nonneg u)
    simp only [add_zero] at hfac
    have hnorm : ‖contourSpatialDerivative D v s x t y sign q u‖ ≤
        (A * P ^ 2) * ‖contourIntegrand v s x t y sign q u‖ := by
      cases D with
      | identity =>
        simp only [contourSpatialDerivative_identity]
        exact le_mul_of_one_le_left (norm_nonneg _) hfac.1
      | first =>
        rw [contourSpatialDerivative_first, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_first_multiplier_le ha hs.1 hL hx).trans
          ((div_le_div_of_nonneg_right (by linarith : L + ‖contourPoint sign q‖ ≤ L + 2) ha.le).trans hfac.2.1)
      | second =>
        rw [contourSpatialDerivative_second, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_second_multiplier_le ha ht.1 hL hy).trans
          ((div_le_div_of_nonneg_right (by linarith : L + |u| ≤ L + 2 + |u|) ha.le).trans hfac.2.2)
    calc
      _ ≤ (A * P ^ 2) * (C * Real.exp (-c * u ^ 2) * (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹) :=
        hnorm.trans (mul_le_mul_of_nonneg_left (hbase.2 hq) (by positivity))
      _ = (A * C) * P ^ 2 * Real.exp (-c * u ^ 2) * (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by ring
      _ ≤ K * P ^ 2 * Real.exp (-c * u ^ 2) * (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹ := by
        gcongr


/-- Lemma 3.7 with all three source operators and the displayed polynomial factors. -/
theorem contourSpatialDerivative_gaussian_bounds {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ n ≥ N, ContourSpatialGaussianBound (u n) a T L c C) ∧
      ContourSpatialGaussianBound v a T L c C := by
  obtain ⟨c, hc, C, hC, N, hnu, hv⟩ := contourIntegrand_gaussian_bounds hb h ha haT hT hL
  obtain ⟨K, hK, hbound⟩ := ContourGaussianBound.spatial ha hL hC (b := b) (T := T) (c := c)
  exact ⟨c, hc, K, hK, N, fun n hn => hbound (u n) (hnu n hn), hbound v hv⟩

/-- The actual spatial operators applied to the source's analytic core J. -/
def analyticContourSpatialDerivative {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  match D with
  | .identity => analyticContourCore v s x t y z u
  | .first => deriv (fun r : ℝ => analyticContourCore v s r t y z u) x
  | .second => deriv (fun r : ℝ => analyticContourCore v s x t r z u) y

theorem contourSpatialDerivative_eq_core_mul_tangent {b : ℝ} (D : ContourSpatialOperator)
    (v : ExtendedInitial b) (s x t y sign q u : ℝ) :
    contourSpatialDerivative D v s x t y sign q u =
      analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u * contourTangent sign q := by
  cases D with
  | identity => rfl
  | first =>
    simp only [contourSpatialDerivative_first, analyticContourSpatialDerivative,
      (hasDerivAt_analyticContourCore_x v s x t y (contourPoint sign q) u).deriv, contourIntegrand]
    ring
  | second =>
    simp only [contourSpatialDerivative_second, analyticContourSpatialDerivative,
      (hasDerivAt_analyticContourCore_y v s x t y (contourPoint sign q) u).deriv, contourIntegrand]
    ring

theorem one_le_norm_contourTangent (sign q : ℝ) : 1 ≤ ‖contourTangent sign q‖ := by
  have h := Complex.abs_re_le_norm (contourTangent sign q)
  simpa [contourTangent] using h

theorem norm_analyticContourSpatialDerivative_le {b : ℝ} (D : ContourSpatialOperator)
    (v : ExtendedInitial b) (s x t y sign q u : ℝ) :
    ‖analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u‖ ≤
      ‖contourSpatialDerivative D v s x t y sign q u‖ := by
  rw [contourSpatialDerivative_eq_core_mul_tangent, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_contourTangent sign q)

/-- Equations (3.7)–(3.8) for the source analytic core J and all three actual operators. -/
def AnalyticContourSpatialGaussianBound {b : ℝ} (v : ExtendedInitial b) (a T L c C : ℝ) : Prop :=
  ∀ D : ContourSpatialOperator, ∀ s ∈ Set.Icc a T, ∀ t ∈ Set.Icc a T,
    ∀ x : ℝ, |x| ≤ L → ∀ y : ℝ, |y| ≤ L → ∀ sign : ℝ, |sign| = 1 → ∀ q u : ℝ,
      (Real.sqrt 3 ≤ |q| →
        ‖analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u‖ ≤
          C * (1 + |u| + ‖contourPoint sign q‖) ^ 2 *
          Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖)) ∧
      (|q| ≤ Real.sqrt 3 →
        ‖analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u‖ ≤
          C * (1 + |u|) ^ 2 * Real.exp (-c * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹)

theorem ContourSpatialGaussianBound.analyticCore {b a T L c C : ℝ}
    {v : ExtendedInitial b} (h : ContourSpatialGaussianBound v a T L c C) :
    AnalyticContourSpatialGaussianBound v a T L c C := by
  intro D s hs t ht x hx y hy sign hsign q u
  have hh := h D s hs t ht x hx y hy sign hsign q u
  have hnorm := norm_analyticContourSpatialDerivative_le D v s x t y sign q u
  exact ⟨fun hq => hnorm.trans (hh.1 hq), fun hq => hnorm.trans (hh.2 hq)⟩

theorem analyticContourCore_spatial_gaussian_bounds {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ n ≥ N, AnalyticContourSpatialGaussianBound (u n) a T L c C) ∧
      AnalyticContourSpatialGaussianBound v a T L c C := by
  obtain ⟨c, hc, C, hC, N, hnu, hv⟩ := contourSpatialDerivative_gaussian_bounds hb h ha haT hT hL
  exact ⟨c, hc, C, hC, N, fun n hn => (hnu n hn).analyticCore, hv.analyticCore⟩
/-- The exact spatial compact-set quantifiers in Lemma 3.7. -/
def AnalyticContourSpatialGaussianBoundOn {b : ℝ} (v : ExtendedInitial b)
    (a T : ℝ) (B : Set ℝ) (c C : ℝ) : Prop :=
  ∀ D : ContourSpatialOperator, ∀ s ∈ Set.Icc a T, ∀ t ∈ Set.Icc a T,
    ∀ x ∈ B, ∀ y ∈ B, ∀ sign : ℝ, |sign| = 1 → ∀ q u : ℝ,
      (Real.sqrt 3 ≤ |q| →
        ‖analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u‖ ≤
          C * (1 + |u| + ‖contourPoint sign q‖) ^ 2 *
          Real.exp (-c * u ^ 2 - c * ‖contourPoint sign q‖ ^ 2 + C * ‖contourPoint sign q‖)) ∧
      (|q| ≤ Real.sqrt 3 →
        ‖analyticContourSpatialDerivative D v s x t y (contourPoint sign q) u‖ ≤
          C * (1 + |u|) ^ 2 * Real.exp (-c * u ^ 2) *
          (Real.sqrt (q ^ 2 + (u - sign) ^ 2))⁻¹)

/-- Assiotis–Li, Lemma 3.7 (3.7)–(3.8), including all three actual spatial operators.
The same c,C,N work for all parameters of Q and both fixed-contour components;
the limiting estimates have exactly the same constants. -/
theorem analyticContourCore_spatial_gaussian_bounds_on_compact {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    {B : Set ℝ} (hB : IsCompact B) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ n ≥ N, AnalyticContourSpatialGaussianBoundOn (u n) a T B c C) ∧
      AnalyticContourSpatialGaussianBoundOn v a T B c C := by
  obtain ⟨r, hr⟩ := hB.isBounded.subset_closedBall (0 : ℝ)
  let L := max r 0
  have hL : 0 ≤ L := le_max_right _ _
  have hbound : ∀ x ∈ B, |x| ≤ L := by
    intro x hx
    have hx' : |x| ≤ r := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr hx
    exact hx'.trans (le_max_left _ _)
  obtain ⟨c, hc, C, hC, N, hnu, hv⟩ := analyticContourCore_spatial_gaussian_bounds hb h ha haT hT hL
  refine ⟨c, hc, C, hC, N, ?_, ?_⟩
  · intro n hn D s hs t ht x hx y hy sign hsign q uu
    exact hnu n hn D s hs t ht x (hbound x hx) y (hbound y hy) sign hsign q uu
  · intro D s hs t ht x hx y hy sign hsign q uu
    exact hv D s hs t ht x (hbound x hx) y (hbound y hy) sign hsign q uu

end
end InfiniteDyson
