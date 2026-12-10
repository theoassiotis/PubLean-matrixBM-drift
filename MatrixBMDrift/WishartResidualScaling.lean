module

public import MatrixBMDrift.CentralSpectralTranslationResidualGamma
public import MatrixBMDrift.BesqSemigroup

/-! Exact scaling of the residual Gamma law to the variance convention
of the paper. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatrixBMDrift

private theorem ae_nonneg_gammaMeasure (a r : ℝ) :
    ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [ae_iff, gammaMeasure, show {x : ℝ | ¬0 ≤ x} = Iio 0 from
    Set.ext fun x => not_le, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private theorem lintegral_exp_gammaMeasure {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-u * x)) ∂gammaMeasure a r) =
      ENNReal.ofReal ((r / (r + u)) ^ a) := by
  have hru : 0 < r + u := by linarith
  have hfac : 0 ≤ (r / (r+u))^a := Real.rpow_nonneg (div_nonneg hr.le hru.le) _
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have he (x : ℝ) : gammaPDF a r x * ENNReal.ofReal (Real.exp (-u * x)) =
      ENNReal.ofReal ((r / (r + u)) ^ a) * gammaPDF a (r+u) x := by
    rw [gammaPDF, gammaPDF, mul_comm (ENNReal.ofReal (gammaPDFReal a r x)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), exp_mul_gammaPDFReal ha hr hu,
      ENNReal.ofReal_mul hfac]
  change (∫⁻ x, gammaPDF a r x * ENNReal.ofReal (Real.exp (-u * x))) = _
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaPDF_eq_one ha hru, mul_one]

/-- Multiplication by a positive scalar divides the Gamma rate by that
scalar and preserves the shape. -/
theorem gammaMeasure_map_mul {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (fun x => c * x) = gammaMeasure a (r / c) := by
  have hr' : 0 < r / c := div_pos hr hc
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have : IsProbabilityMeasure (gammaMeasure a (r/c)) := isProbabilityMeasure_gammaMeasure ha hr'
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hpos : ∀ᵐ x ∂(gammaMeasure a r).map (fun x => c * x), 0 ≤ x :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      ((ae_nonneg_gammaMeasure a r).mono fun _ hx => mul_nonneg hc.le hx)
  apply measure_eq_of_laplace_nonneg hpos (ae_nonneg_gammaMeasure a (r/c))
  intro u hu
  have he (x : ℝ) : -u * (c * x) = -(u*c) * x := by ring
  rw [lintegral_map (by fun_prop) hm]
  simp_rw [he]
  rw [lintegral_exp_gammaMeasure ha hr (mul_nonneg hu hc.le),
    lintegral_exp_gammaMeasure ha hr' hu]
  have hEq : r / (r + u*c) = (r/c) / (r/c+u) := by
    field_simp [hc.ne', (show r + u*c ≠ 0 by positivity),
      (show r/c+u ≠ 0 by positivity)]
  rw [hEq]

/-- A projected isotropic Gaussian of real coordinate variance t has
squared residual norm with shape its complex rank and scale 2t. -/
theorem scaled_stdGaussian_projected_norm_sq_gamma
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule ℝ E) (N : ℕ)
    (e : S ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (N+1))) {t : ℝ} (ht : 0 < t) :
    ((stdGaussian E).map (fun v => Real.sqrt t • v)).map (fun v => ‖S.starProjection v‖^2) =
      gammaMeasure (N+1) ((2*t)⁻¹) := by
  have hp : Measurable (fun v : E => ‖S.starProjection v‖^2) := by fun_prop
  have hs : Measurable (fun v : E => Real.sqrt t • v) := by fun_prop
  have hR : Measurable (fun v : E => ‖S.starProjection v‖^2 / 2) := by fun_prop
  have hm : Measurable (fun x : ℝ => (2*t)*x) := by fun_prop
  have he : (fun v : E => ‖S.starProjection v‖^2) ∘ (fun v => Real.sqrt t • v) =
      (fun x : ℝ => (2*t)*x) ∘ (fun v : E => ‖S.starProjection v‖^2/2) := by
    funext v
    simp only [Function.comp_apply, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le]
    ring
  rw [Measure.map_map hp hs, he, ← Measure.map_map hm hR,
    stdGaussian_projected_norm_sq_gamma S N e, gammaMeasure_map_mul (by positivity)
      zero_lt_one (by positivity), one_div]

end MatrixBMDrift
