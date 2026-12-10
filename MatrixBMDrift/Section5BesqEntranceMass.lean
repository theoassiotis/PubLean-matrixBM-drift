module

public import MatrixBMDrift.Section5BesqEntrance
public import MatrixBMDrift.Section5BesqEntranceMassStrict

/-! The exact probability normalization in Lemma 5.9 for the literal
zero-entrance BESQ measure and every distinct nonnegative drift spectrum. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Positivity of the literal zero-start density follows from the proved
pointwise confluence of its positive interior-start densities. -/
theorem driftSpectralDensity_zero_nonneg_of_strict {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) {y : Row n} (hy : y ∈ positiveChamber n) :
    0 ≤ driftSpectralDensity ν μ.val t 0 y := by
  let := positiveChamber_nhdsWithin_zero_neBot n
  apply ge_of_tendsto (tendsto_driftSpectralDensity_zero_from_positive hν μ hμ t y)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (driftSpectralDensity_positive_interior hν μ hμ t ht hx hy).le

/-- The source's Lemma 5.9 mass calculation: the actual zero-entrance
measure is a probability law. The smallest distinct drift may be zero. -/
theorem isProbabilityMeasure_wideBesqZeroEntranceMeasure {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) :
    IsProbabilityMeasure (wideBesqZeroEntranceMeasure ν μ t) where
  measure_univ := by
    rw [wideBesqZeroEntranceMeasure,densityOn,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_driftSpectralDensity_zero_of_strict hν hμ μ.property.1 t ht),
      integral_driftSpectralDensity_zero_eq_one_of_strict hν hμ μ.property.1 t ht]
    · simp
    · filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
      exact driftSpectralDensity_zero_nonneg_of_strict hν μ hμ t ht hy

end MatrixBMDrift
