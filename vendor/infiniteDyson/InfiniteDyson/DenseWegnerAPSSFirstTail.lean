module

public import InfiniteDyson.DenseWegnerAPSSBorderTail
public import InfiniteDyson.DenseWegnerAPSSNormalization

/-! The exact transfer of the fixed-coordinate Schur estimate back to the
centered Gaussian law. The factorization is the genuine first-coordinate
product of the Gaussian entry law. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory CauchyMoments Matrix
open scoped ENNReal NNReal Matrix

namespace InfiniteDyson

/-- The actual first-coordinate factorization of the unscaled entry law. -/
def DenseWegnerCenteredBorderFactorization : Prop :=
  ∀ n : ℕ, denseWegnerCenteredEntryLaw (n + 1) =
    ((denseWegnerCenteredEntryLaw n).prod
      ((gaussianReal 0 1).prod (denseComplexGaussianProbe n))).map denseGaussianBorder

/-- The fixed-coordinate estimate follows by conditioning on the actual
lower block, whose invertibility has already been checked. -/
theorem denseWegnerCenteredFirstTail_of_border (hBorder : DenseWegnerCenteredBorderFactorization)
    (hAPSS : DenseWegnerComplexQuadraticTail) : DenseWegnerCenteredFirstTail := by
  obtain ⟨C, hC, hTail⟩ := denseWegner_exists_first_coordinate_gaussian_border_tail hAPSS
  refine ⟨C, hC, ?_⟩
  intro n A r hr
  have hS : MeasurableSet {H | r ≤ denseWegnerIntrinsicProbeNorm A (EuclideanSpace.single 0 1) H} :=
    measurableSet_le measurable_const (measurable_denseWegnerIntrinsicProbeNorm A _)
  rw [hBorder n, Measure.map_apply (measurable_denseGaussianBorder n) hS]
  exact hTail n (denseWegnerCenteredEntryLaw n) A
    (denseWegner_centered_entryLaw_ae_isUnit_det_add (hermitianBorderCoordinates A).1) r hr

end InfiniteDyson
