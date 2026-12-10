module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The noncentral Gaussian quadratic transform in APSSS,
arXiv:1509.01799v4, (6.12) and its complex continuation (6.15).
The shift is arbitrary and is retained in the exact exponential. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
namespace InfiniteDyson

/-- Positive real multiplication does not cross the principal logarithm
cut, even when the second factor is complex. -/
theorem denseGaussian_ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add]

/-- Exact noncentral quadratic factor, with the principal square-root
branch and the complete shift term. -/
def denseGaussianQuadraticFactor (z : ℂ) (b : ℝ) : ℂ :=
  ((1 - 2*z) ^ (1/2 : ℂ))⁻¹ * Complex.exp (z * (b : ℂ)^2 / (1 - 2*z))

/-- Gaussian quadratic transform before normalizing its square root.
The tilt domain `re z < 1/2` is precisely the domain needed by APSSS. -/
theorem integral_denseGaussianQuadratic_raw (z : ℂ) (b : ℝ) (hz : z.re < 1/2) :
    (∫ g : ℝ, Complex.exp (z * ((g+b : ℝ) : ℂ)^2) ∂gaussianReal 0 1) =
      (Real.sqrt (2*Real.pi) : ℂ)⁻¹ *
        (Real.pi / -(z - 1/2)) ^ (1/2 : ℂ) *
          Complex.exp (z * (b : ℂ)^2 - (2*z*(b : ℂ))^2 / (4*(z-1/2))) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [Complex.real_smul]
  calc
    _ = (Real.sqrt (2*Real.pi) : ℂ)⁻¹ *
        ∫ g : ℝ, Complex.exp ((z-1/2)*(g:ℂ)^2 + (2*z*(b:ℂ))*(g:ℂ) + z*(b:ℂ)^2) := by
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero]
      push_cast
      simp_rw [mul_assoc, integral_const_mul, ← Complex.exp_add]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with g
      congr 1
      ring
    _ = _ := by
      rw [integral_cexp_quadratic (by simpa using hz : (z - 1/2).re < 0)]
      ring

/-- The exact shifted quadratic transform (6.12), valid also at the
complex tilts used in (6.15). No centrality assumption is made. -/
theorem integral_denseGaussianQuadratic (z : ℂ) (b : ℝ) (hz : z.re < 1/2) :
    (∫ g : ℝ, Complex.exp (z * ((g+b : ℝ) : ℂ)^2) ∂gaussianReal 0 1) =
      denseGaussianQuadraticFactor z b := by
  have hDre : 0 < (1 - 2*z).re := by simp; linarith
  have hD : 1 - 2*z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hDre; exact lt_irrefl 0 hDre
  have hRat : (Real.pi : ℂ) / -(z-1/2) = ((2*Real.pi : ℝ) : ℂ) * (1-2*z)⁻¹ := by
    push_cast
    rw [show z-1/2 = -(1-2*z)/2 by ring]
    field_simp [hD]
  have hExp : z*(b:ℂ)^2 - (2*z*(b:ℂ))^2 / (4*(z-1/2)) = z*(b:ℂ)^2/(1-2*z) := by
    have hDn : 1-z*2 ≠ 0 := by simpa only [mul_comm] using hD
    rw [show z-1/2 = -(1-2*z)/2 by ring]
    field_simp [hD, hDn]
    ring
  have hNorm : (Real.sqrt (2*Real.pi) : ℂ)⁻¹ * (((2*Real.pi : ℝ) : ℂ) ^ (1/2 : ℂ)) = 1 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')]
  rw [integral_denseGaussianQuadratic_raw z b hz, hRat,
    denseGaussian_ofReal_mul_cpow (by positivity) (inv_ne_zero hD),
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl hDre))),
    ← mul_assoc, hNorm, one_mul, hExp]
  rfl

/-- The exact transform is nonzero throughout its tilted domain. -/
theorem denseGaussianQuadraticFactor_ne_zero {z : ℂ} (hz : z.re < 1/2) (b : ℝ) :
    denseGaussianQuadraticFactor z b ≠ 0 := by
  have hD : 1-2*z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact mul_ne_zero (inv_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hD))) (Complex.exp_ne_zero _)

/-- Absolute integrability, including the noncentral complex tilts. -/
theorem integrable_denseGaussianQuadratic (z : ℂ) (b : ℝ) (hz : z.re < 1/2) :
    Integrable (fun g : ℝ => Complex.exp (z * ((g+b : ℝ) : ℂ)^2)) (gaussianReal 0 1) := by
  by_contra hi
  have hh := integral_denseGaussianQuadratic z b hz
  rw [integral_undef hi] at hh
  exact denseGaussianQuadraticFactor_ne_zero hz b hh.symm

/-- The scalar characteristic-function identity (6.12), with its
original arbitrary noncentral shift. -/
theorem integral_denseGaussianQuadratic_charFun (α b : ℝ) :
    (∫ g : ℝ, Complex.exp (Complex.I * (α : ℂ) * ((g+b : ℝ) : ℂ)^2) ∂gaussianReal 0 1) =
      ((1 - 2*Complex.I*(α : ℂ)) ^ (1/2 : ℂ))⁻¹ *
        Complex.exp (Complex.I * (α : ℂ) * (b : ℂ)^2 / (1 - 2*Complex.I*(α : ℂ))) := by
  simpa only [denseGaussianQuadraticFactor, mul_assoc] using
    integral_denseGaussianQuadratic (Complex.I * (α : ℂ)) b (by simp)

/-- Exact modulus of the tilted noncentral factor. The shift-dependent
damping is retained, which is essential in the uniform APSSS estimate. -/
theorem norm_denseGaussianQuadraticFactor (z : ℂ) (b : ℝ) :
    ‖denseGaussianQuadraticFactor z b‖ =
      ‖1-2*z‖ ^ (-(1/2 : ℝ)) * Real.exp ((z * (b : ℂ)^2 / (1-2*z)).re) := by
  unfold denseGaussianQuadraticFactor
  rw [norm_mul, norm_inv, Complex.norm_exp,
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
    ← Real.rpow_neg (norm_nonneg _)]

/-- The exact real exponent in the shifted characteristic function. -/
theorem denseGaussianQuadratic_exponent_re (δ ζ b : ℝ) :
    (((δ : ℂ)+Complex.I*(ζ : ℂ)) * (b : ℂ)^2 /
      (1-2*((δ : ℂ)+Complex.I*(ζ : ℂ)))).re =
      b^2 * (δ*(1-2*δ)-2*ζ^2) / ((1-2*δ)^2+4*ζ^2) := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  norm_num
  ring

/-- Exact scalar modulus in (6.15), including the noncentral damping
term rather than merely discarding it. -/
theorem norm_denseGaussianQuadraticFactor_tilt (δ ζ b : ℝ) :
    ‖denseGaussianQuadraticFactor ((δ : ℂ)+Complex.I*(ζ : ℂ)) b‖ =
      ((1-2*δ)^2+4*ζ^2) ^ (-(1/4 : ℝ)) *
        Real.exp (b^2 * (δ*(1-2*δ)-2*ζ^2) / ((1-2*δ)^2+4*ζ^2)) := by
  rw [norm_denseGaussianQuadraticFactor, denseGaussianQuadratic_exponent_re]
  congr 1
  have hSq : ‖1-2*((δ : ℂ)+Complex.I*(ζ : ℂ))‖^2 = (1-2*δ)^2+4*ζ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  calc
    _ = ‖1-2*((δ : ℂ)+Complex.I*(ζ : ℂ))‖ ^ ((2 : ℝ)*(-(1/4 : ℝ))) := by congr 1; norm_num
    _ = (‖1-2*((δ : ℂ)+Complex.I*(ζ : ℂ))‖ ^ (2 : ℝ)) ^ (-(1/4 : ℝ)) :=
      Real.rpow_mul (norm_nonneg _) _ _
    _ = _ := by rw [Real.rpow_two, hSq]

/-- Exact characteristic-function damping in (6.12). It is uniform in
the shift, while retaining the shift in the formula. -/
theorem norm_denseGaussianQuadraticFactor_imag (α b : ℝ) :
    ‖denseGaussianQuadraticFactor (Complex.I*(α : ℂ)) b‖ =
      (1+4*α^2) ^ (-(1/4 : ℝ)) * Real.exp (-2*b^2*α^2/(1+4*α^2)) := by
  simpa only [Complex.ofReal_zero, zero_add, mul_zero, sub_zero, one_pow, zero_sub,
    zero_mul, mul_neg, neg_mul, mul_comm, mul_left_comm, mul_assoc] using
    norm_denseGaussianQuadraticFactor_tilt 0 α b

end InfiniteDyson
