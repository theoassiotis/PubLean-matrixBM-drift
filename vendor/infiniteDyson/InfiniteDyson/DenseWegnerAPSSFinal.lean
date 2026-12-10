module

public import InfiniteDyson.DenseWegnerAPSSFirstTail
public import InfiniteDyson.DenseWegnerGUEColumnProbe
public import InfiniteDyson.DenseWegnerRealQuadraticDiagonal

/-! The actual unscaled GUE law is the matrix border of independent
standard real and complex Gaussian coordinates. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory CauchyMoments
open scoped ENNReal NNReal

namespace InfiniteDyson

private theorem denseWegnerCenteredBorderFactorization_of_column
    (hCol : ∀ n, (denseComplexGaussianProbe n).map (WithLp.ofLp :
      EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)) = denseGUEComplexColumnLaw n) :
    DenseWegnerCenteredBorderFactorization := by
  intro n
  let ν := denseWegnerCenteredEntryLaw n
  let μ := gaussianReal 0 1
  let γ := denseComplexGaussianProbe n
  let f : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) := WithLp.ofLp
  have hf : Measurable f := WithLp.measurable_ofLp 2 (Fin n → ℂ)
  have hPair : (μ.prod γ).map (Prod.map id f) = μ.prod (denseGUEComplexColumnLaw n) := by
    rw [← Measure.map_prod_map μ γ measurable_id hf, Measure.map_id, hCol n]
  have hAll : (ν.prod (μ.prod γ)).map (Prod.map id (Prod.map id f)) =
      ν.prod (μ.prod (denseGUEComplexColumnLaw n)) := by
    rw [← Measure.map_prod_map ν (μ.prod γ) measurable_id (measurable_id.prodMap hf),
      Measure.map_id, hPair]
  change denseGUEEntryLaw (n + 1) 0 1 = _
  rw [denseGUEEntryLaw_eq_map_hermitianBorder]
  change (ν.prod (μ.prod (denseGUEComplexColumnLaw n))).map
    (hermitianBorderMeasurableEquiv n).symm = (ν.prod (μ.prod γ)).map denseGaussianBorder
  rw [← hAll, Measure.map_map (hermitianBorderMeasurableEquiv n).symm.measurable
      (measurable_id.prodMap (measurable_id.prodMap hf))]
  rfl

theorem denseWegnerCenteredBorderFactorization_actual : DenseWegnerCenteredBorderFactorization :=
  denseWegnerCenteredBorderFactorization_of_column denseComplexGaussianProbe_map_ofLp

/-- The Gaussian quadratic-form bound proves the normalized GUE vector
estimate through the actual border law and the Schur complement. -/
theorem denseWegnerUniformVectorTail_of_complex_quadratic
    (hAPSS : DenseWegnerComplexQuadraticTail) :
    DenseWegnerUniformVectorTail denseWegnerGUEModels :=
  denseWegnerUniformVectorTail_of_centered_first
    (denseWegnerCenteredFirstTail_of_border denseWegnerCenteredBorderFactorization_actual hAPSS)



theorem theoremA_of_APSS_quadratic_tail (hAPSS : DenseWegnerRealQuadraticTail) : TheoremA :=
  theoremA_of_GUE_vectorTail (denseWegnerUniformVectorTail_of_complex_quadratic
    (denseWegnerComplexQuadraticTail_of_real hAPSS))



theorem theoremA_of_APSS_diagonal_tail (hAPSS : DenseWegnerDiagonalQuadraticTail) : TheoremA :=
  theoremA_of_APSS_quadratic_tail (denseWegnerRealQuadraticTail_of_diagonal hAPSS)

end InfiniteDyson
