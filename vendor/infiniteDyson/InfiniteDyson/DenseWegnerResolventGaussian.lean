module

public import InfiniteDyson.DenseWegnerResolventProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Independent Gaussian probes for the GUE-only spectral-hit bridge.
The underlying real Gaussian is scaled by `1/sqrt 2`, so each complex
coordinate has real and imaginary variances `1/2`, matching APS-S-S v4. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace InfiniteDyson

section RealGaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact second norm moment of the real standard Gaussian. -/
theorem integral_norm_sq_stdGaussian :
    (∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hSqInt (j : Fin (Module.finrank ℝ E)) :
      Integrable (fun g : E => (inner ℝ (b j) g) ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (b j)) 2 (by simp)).integrable_sq
  have hSq (j : Fin (Module.finrank ℝ E)) :
      (∫ g : E, (inner ℝ (b j) g) ^ 2 ∂stdGaussian E) = 1 := by
    have hh := variance_dual_stdGaussian (innerSL ℝ (b j))
    rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at hh
    simpa only [innerSL_apply_apply, sub_zero, innerSL_apply_norm,
      b.orthonormal.1 j, one_pow] using hh
  have hfun : (fun g : E => ‖g‖ ^ 2) =
      fun g => ∑ j : Fin (Module.finrank ℝ E), (inner ℝ (b j) g) ^ 2 := by
    funext g
    simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right g).symm
  rw [hfun, integral_finsetSum]
  · simp only [hSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro j _
    exact hSqInt j

/-- The standard Gaussian first norm moment is at most the square root
of the real dimension. -/
theorem integral_norm_stdGaussian_le :
    (∫ g : E, ‖g‖ ∂stdGaussian E) ≤ Real.sqrt (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hSqInt (j : Fin (Module.finrank ℝ E)) :
      Integrable (fun g : E => (inner ℝ (b j) g) ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (b j)) 2 (by simp)).integrable_sq
  have hNormSqInt : Integrable (fun g : E => ‖g‖ ^ 2) (stdGaussian E) := by
    have hfun : (fun g : E => ‖g‖ ^ 2) =
        fun g => ∑ j : Fin (Module.finrank ℝ E), (inner ℝ (b j) g) ^ 2 := by
      funext g
      simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right g).symm
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hSqInt j)
  have hLp := (memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (fun g : E => ‖g‖)
    (stdGaussian E))).mpr hNormSqInt
  have hh := variance_nonneg (fun g : E => ‖g‖) (stdGaussian E)
  rw [variance_eq_sub hLp] at hh
  simp only [Pi.pow_apply] at hh
  rw [integral_norm_sq_stdGaussian] at hh
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ)),
    Real.sqrt_nonneg (Module.finrank ℝ E : ℝ)]

/-- A real unit projection of the standard Gaussian has the literal
one-dimensional standard normal law. -/
theorem stdGaussian_map_unit_inner {e : E} (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun g => inner ℝ e g) = gaussianReal 0 1 := by
  have hh := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ e)
  simp only [integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm, he, one_pow, Real.toNNReal_one] at hh
  convert hh using 1
  rfl

end RealGaussian

/-- One fixed, dimension-free Gaussian projection probability. -/
def denseGaussianProbeProbability : ℝ :=
  (gaussianReal 0 1).real (Ioi (Real.sqrt 2))

theorem denseGaussianProbeProbability_pos : 0 < denseGaussianProbeProbability := by
  have hne : gaussianReal 0 1 (Ioi (Real.sqrt 2)) ≠ 0 := by
    intro he
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) he
    simp at hv
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

/-- Independent standard complex Gaussian probe on `ℂ^n`. -/
def denseComplexGaussianProbe (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin n))).map
    (fun g => (Real.sqrt 2)⁻¹ • g)

instance denseComplexGaussianProbe_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (denseComplexGaussianProbe n) := by
  unfold denseComplexGaussianProbe
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable
    (fun g : EuclideanSpace ℂ (Fin n) => (Real.sqrt 2)⁻¹ • g)
      (stdGaussian (EuclideanSpace ℂ (Fin n))))).mpr
  infer_instance


/-- Absolute first norm moment of the exact complex-standard probe. -/
theorem integrable_norm_denseComplexGaussianProbe (n : ℕ) :
    Integrable (fun g : EuclideanSpace ℂ (Fin n) => ‖g‖) (denseComplexGaussianProbe n) := by
  unfold denseComplexGaussianProbe
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  have hs : 0 < (Real.sqrt 2)⁻¹ := by positivity
  let E := EuclideanSpace ℂ (Fin n)
  let b := stdOrthonormalBasis ℝ E
  have hSqInt : Integrable (fun g : E => ‖g‖ ^ 2) (stdGaussian E) := by
    have hfun : (fun g : E => ‖g‖ ^ 2) =
        fun g => ∑ j : Fin (Module.finrank ℝ E), (inner ℝ (b j) g) ^ 2 := by
      funext g
      simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right g).symm
    rw [hfun]
    apply integrable_finsetSum
    intro j _
    exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (b j)) 2 (by simp)).integrable_sq
  have hLp := (memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (fun g : E => ‖g‖)
    (stdGaussian E))).mpr hSqInt
  have hi := (hLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul ((Real.sqrt 2)⁻¹)
  change Integrable (fun g : E => ‖((Real.sqrt 2)⁻¹ : ℝ) • g‖) (stdGaussian E)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hs] using hi

/-- The complex-standard first moment costs exactly `sqrt n`, hence
preserves the source's linear dimension factor in the hit estimate. -/
theorem integral_norm_denseComplexGaussianProbe_le (n : ℕ) :
    (∫ g : EuclideanSpace ℂ (Fin n), ‖g‖ ∂denseComplexGaussianProbe n) ≤ Real.sqrt (n : ℝ) := by
  have hs : 0 < (Real.sqrt 2)⁻¹ := by positivity
  unfold denseComplexGaussianProbe
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left
    (integral_norm_stdGaussian_le (E := EuclideanSpace ℂ (Fin n))) hs.le
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
  rw [hdim] at hh
  have hnorm : (Real.sqrt 2)⁻¹ * Real.sqrt ((2 * n : ℕ) : ℝ) = Real.sqrt (n : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    field_simp
  exact hh.trans_eq hnorm

/-- Every fixed unit eigenvector receives a projection of size at least
one with one universal positive probability under the independent
complex-standard probe. -/
theorem denseComplexGaussianProbe_projection_lower (n : ℕ)
    {e : EuclideanSpace ℂ (Fin n)} (he : ‖e‖ = 1) :
    ENNReal.ofReal denseGaussianProbeProbability ≤
      denseComplexGaussianProbe n {g | 1 ≤ ‖inner ℂ e g‖} := by
  have hGauss := stdGaussian_map_unit_inner (E := EuclideanSpace ℂ (Fin n)) he
  have hTail : (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {g | Real.sqrt 2 < inner ℝ e g} = gaussianReal 0 1 (Ioi (Real.sqrt 2)) := by
    rw [← hGauss, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  rw [denseComplexGaussianProbe, Measure.map_apply (by fun_prop) (by measurability)]
  have hprob : ENNReal.ofReal denseGaussianProbeProbability = gaussianReal 0 1 (Ioi (Real.sqrt 2)) := by
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [hprob, ← hTail]
  apply measure_mono
  intro g hg
  change 1 ≤ ‖inner ℂ e ((Real.sqrt 2)⁻¹ • g)‖
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hreal : 1 < (Real.sqrt 2)⁻¹ * inner ℝ e g := by
    exact (one_lt_inv_mul₀ hsqrt).mpr hg
  have hre : inner ℝ e ((Real.sqrt 2)⁻¹ • g) = (Real.sqrt 2)⁻¹ * inner ℝ e g := by
    rw [inner_smul_right]
  rw [← hre] at hreal
  have hRealComplex (z w : EuclideanSpace ℂ (Fin n)) : inner ℝ z w = (inner ℂ z w).re := by
    simp [PiLp.inner_apply, real_inner_eq_re_inner]
  rw [hRealComplex] at hreal
  exact hreal.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

end InfiniteDyson
