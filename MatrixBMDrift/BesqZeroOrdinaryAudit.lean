module
public import MatrixBMDrift.BesqZeroOrdinaryCanonical

public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MatrixBMDrift

/-- Exact-type consumer for arbitrary real BESQ dimension at least two. -/
theorem MatrixBMDrift.besqZeroOrdinary_exact_dimension_consumer
    (δ : ℝ) (hδ : 2 ≤ δ) :
    ∃ μ : Measure RealPath, IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.val 0 = 0 ∧ (∀ t, 0 ≤ w.val t) ∧ ∀ t, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw μ (fun t w => w.val t)
        (besqMarkovSemigroup (δ/2-1) (by linarith)) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => δ) μ :=
  exists_besqZeroOrdinary_canonical_dimension hδ

#print axioms MatrixBMDrift.besqZeroOrdinary_square_equation
#print axioms MatrixBMDrift.exists_besqZeroOrdinarySDE_of_brownianFamily
#print axioms MatrixBMDrift.exists_besqZeroOrdinary_brownianFamily
#print axioms MatrixBMDrift.besqZeroOrdinary_radius_c12_ito
#print axioms MatrixBMDrift.besqZeroOrdinary_radius_backward_increment
#print axioms MatrixBMDrift.hasMarkovLaw_besqZeroOrdinary_radius
#print axioms MatrixBMDrift.BesqZeroOrdinarySDE.test_martingale
#print axioms MatrixBMDrift.exists_besqZeroOrdinary_canonical
#print axioms MatrixBMDrift.exists_besqZeroOrdinary_canonical_with_marginals
#print axioms MatrixBMDrift.exists_besqZeroOrdinary_canonical_dimension
#print axioms MatrixBMDrift.besqZeroOrdinary_exact_dimension_consumer
