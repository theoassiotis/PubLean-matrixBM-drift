module

public import InfiniteDyson.FiniteGaussianContourDual

/-! Exact finite vertical-line Gaussian polynomial bridge for
Assiotis–Li, arXiv:2609.26386v1, §5.6.  The line shift follows from the
checked entire Gaussian tilt identity and has no root-count premise. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

def denseSaddleVerticalGaussian (t : ℝ≥0) (x B s : ℝ) : ℂ :=
  Complex.exp (((B : ℂ) + Complex.I * (s : ℂ) - x)^2 / (2*(t : ℂ)))

theorem denseSaddleVerticalGaussian_factorization
    (t : ℝ≥0) (ht : t ≠ 0) (x B s : ℝ) :
    (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ * denseSaddleVerticalGaussian t x B s =
      Complex.exp (((B-x : ℝ) : ℂ)^2 / (2*(t:ℂ))) *
        ((gaussianPDFReal 0 t s : ℂ) *
          Complex.exp (-Complex.I * (((x-B)/(t:ℝ) : ℝ) : ℂ) * (s:ℂ))) := by
  have htC : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have he : ((B : ℂ)+Complex.I*(s:ℂ)-x)^2/(2*(t:ℂ)) =
      (((B-x : ℝ) : ℂ)^2/(2*(t:ℂ))) +
        ((-(s^2)/(2*(t:ℝ)) : ℝ) : ℂ) +
        (-Complex.I * (((x-B)/(t:ℝ) : ℝ) : ℂ) * (s:ℂ)) := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold denseSaddleVerticalGaussian
  rw [he, Complex.exp_add, Complex.exp_add]
  simp only [gaussianPDFReal_def, sub_zero, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp]
  ring

/-- The translated vertical integral is absolutely integrable. -/
theorem integrable_verticalGaussian_polynomial
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (P : ℂ[X]) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      P.eval ((B:ℂ)+Complex.I*(s:ℂ))) volume := by
  have hi := integrable_imaginary_gaussian_tilt t ((x-B)/(t:ℝ)) P (B:ℂ)
  rw [gaussianReal_of_var_ne_zero 0 ht] at hi
  have hp := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 t)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hi
  have hp' : Integrable (fun s : ℝ => (gaussianPDFReal 0 t s : ℂ) *
      (Complex.exp (-Complex.I * (((x-B)/(t:ℝ) : ℝ):ℂ)*(s:ℂ)) *
        P.eval ((B:ℂ)+Complex.I*(s:ℂ)))) volume := by
    simpa only [toReal_gaussianPDF, Complex.real_smul] using hp
  have hn : Integrable (fun s : ℝ => (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ *
      (denseSaddleVerticalGaussian t x B s * P.eval ((B:ℂ)+Complex.I*(s:ℂ)))) volume := by
    convert hp'.const_mul (Complex.exp (((B-x : ℝ):ℂ)^2/(2*(t:ℂ)))) using 1
    funext s
    rw [← mul_assoc, denseSaddleVerticalGaussian_factorization t ht]
    ring
  have hroot : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2*Real.pi*(t:ℝ)))
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hroot)) _).mp hn

/-- A Gaussian polynomial integral on any vertical line equals the same
inverse heat transform, with its exact square-root normalization. -/
theorem integral_verticalGaussian_polynomial_normalized
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (P : ℂ[X]) :
    (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ *
      (∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
        P.eval ((B:ℂ)+Complex.I*(s:ℂ))) =
      (imaginaryGaussianPolynomialTransform t P).eval (x:ℂ) := by
  have htR : (t:ℝ) ≠ 0 := by exact_mod_cast ht
  have htC : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hden : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ *
      (∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
        P.eval ((B:ℂ)+Complex.I*(s:ℂ))) =
      Complex.exp (((B-x : ℝ):ℂ)^2/(2*(t:ℂ))) *
        ∫ s : ℝ, Complex.exp (-Complex.I * (((x-B)/(t:ℝ) : ℝ):ℂ)*(s:ℂ)) *
          P.eval ((B:ℂ)+Complex.I*(s:ℂ)) ∂gaussianReal 0 t := by
    rw [← integral_const_mul, ← integral_const_mul,
      integral_gaussianReal_eq_integral_smul ht]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun s => by
      dsimp only
      rw [← mul_assoc, denseSaddleVerticalGaussian_factorization t ht]
      simp only [Complex.real_smul]
      ring)
  rw [hden, integral_imaginary_gaussian_tilt]
  have harg (s : ℝ) : (B:ℂ) + (((x-B)/(t:ℝ) : ℝ):ℂ)*t + Complex.I*(s:ℂ) =
      (x:ℂ)+Complex.I*(s:ℂ) := by
    push_cast
    field_simp
    ring
  simp_rw [harg]
  rw [← mul_assoc, ← Complex.exp_add]
  have hcancel : (((B-x : ℝ):ℂ)^2/(2*(t:ℂ))) -
      ((((x-B)/(t:ℝ) : ℝ):ℂ)^2*t/2) = 0 := by
    push_cast
    field_simp
    ring
  rw [← sub_eq_add_neg, hcancel, Complex.exp_zero, one_mul,
    integral_polynomial_imaginary_gaussian]

/-- Entire Gaussian-polynomial vertical-line translation, with no
restriction on the new real line coordinate. -/
theorem integral_verticalGaussian_polynomial_shift
    (t : ℝ≥0) (ht : t ≠ 0) (x B C : ℝ) (P : ℂ[X]) :
    (∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
      P.eval ((B:ℂ)+Complex.I*(s:ℂ))) =
    (∫ s : ℝ, denseSaddleVerticalGaussian t x C s *
      P.eval ((C:ℂ)+Complex.I*(s:ℂ))) := by
  have hroot : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2*Real.pi*(t:ℝ)))
  exact mul_left_cancel₀ (inv_ne_zero hroot)
    ((integral_verticalGaussian_polynomial_normalized t ht x B P).trans
      (integral_verticalGaussian_polynomial_normalized t ht x C P).symm)

/-- Exact finite native heat/dual diagonal on any real vertical line.
There is no asymptotic, separation, or root-count hypothesis. -/
theorem finiteGaussianHeatDualKernel_diagonal_vertical
    {n : ℕ} (a : Fin n → ℝ) (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) :
    finiteGaussianHeatDualKernel a t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin n, Complex.exp (-(((x-a i : ℝ):ℂ)^2)/(2*(t:ℂ))) *
          ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
            finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
              ((B:ℂ)+Complex.I*(s:ℂ)) := by
  have hroot : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2*Real.pi*(t:ℝ)))
  have hsq : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ) *
      (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ) = ((2*Real.pi*(t:ℝ) : ℝ):ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  have hinv : (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ *
      (Real.sqrt (2*Real.pi*(t:ℝ)) : ℂ)⁻¹ = (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ := by
    rw [← mul_inv, hsq]
  push_cast at hinv
  simp only [finiteGaussianHeatDualKernel, lt_self_iff_false, ↓reduceIte, sub_zero,
    finiteLagrangeWeight_eq_eval_basis]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_verticalGaussian_polynomial_normalized t ht x B]
  simp only [gaussianPDFReal_def, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [← hinv]
  ring

end
end InfiniteDyson
