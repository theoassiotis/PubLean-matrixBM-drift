module

public import InfiniteDyson.DenseWegnerResolventGaussian
public import InfiniteDyson.DenseWegnerGUEBorderLaw

/-! The exact complex column distribution in the Hermitian border split
is the independent Gaussian probe, including dimension zero. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace InfiniteDyson

private theorem entry_inner (z : ℂ) (p : ℝ × ℝ) :
    inner ℝ (Complex.measurableEquivRealProd.symm p) z = p.1 * z.re + p.2 * z.im := by
  simp [real_inner_eq_re_inner, mul_comm]

/-- Characteristic function of the literal real/imaginary variance-half entry law. -/
theorem charFun_denseGUEComplexEntryLaw (z : ℂ) :
    charFun denseGUEComplexEntryLaw z = Complex.exp (-(‖z‖ ^ 2 : ℂ) / 4) := by
  rw [charFun_apply, denseGUEComplexEntryLaw, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [entry_inner, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((x : ℂ) * z.re * Complex.I))
    (fun y : ℝ => Complex.exp ((y : ℂ) * z.im * Complex.I))]
  have hreal (q : ℝ) :
      (∫ x : ℝ, Complex.exp ((x : ℂ) * q * Complex.I) ∂gaussianReal 0 (1/2)) =
        charFun (gaussianReal 0 (1/2)) q := by
    rw [charFun_apply_real]
    congr 1
    funext x
    rw [mul_comm (x : ℂ) (q : ℂ)]
  rw [hreal, hreal]
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow ‖z‖ 2, Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

/-- The literal APSSS complex border column is exactly the Gaussian probe
in ordinary function coordinates. -/
theorem denseComplexGaussianProbe_map_ofLp (n : ℕ) :
    (denseComplexGaussianProbe n).map WithLp.ofLp = denseGUEComplexColumnLaw n := by
  unfold denseGUEComplexColumnLaw
  apply (charFun_eq_pi_iff).mp
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (WithLp.toLp 2) ∘ (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) = id := rfl
  rw [hcomp, Measure.map_id, denseComplexGaussianProbe, charFun_map_smul, charFun_stdGaussian]
  simp_rw [charFun_denseGUEComplexEntryLaw]
  rw [← Complex.exp_sum]
  congr 1
  simp_rw [← Complex.ofReal_pow]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (Real.sqrt 2)⁻¹), mul_pow,
    inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), EuclideanSpace.norm_sq_eq]
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  ring

end InfiniteDyson
