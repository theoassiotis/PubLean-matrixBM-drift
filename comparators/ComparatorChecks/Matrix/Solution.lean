module

public import MatrixBMDrift.MatrixStatements
public import MatrixBMDrift.MatrixHaarTheorems

open MatrixBMDrift Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ComplexOrder Matrix

namespace MatrixBMDrift.ComparatorMatrix

public theorem theorem11 (k n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  n ≤ k → ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
    IsComplexMatrixBrownian P B →
      let X := fun t ω => ascendingEigenvalues (driftedGram B M t ω)
      let μ := ascendingEigenvalues (gram M)
      ∃ Q : MarkovSemigroup (ClosedChamber n),
        HasMarkovLaw P X Q ∧
        (∀ᵐ ω ∂P, (X 0 ω).val = 0) ∧
        (∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (X t ω).val ∈ positiveChamber n) ∧
        ∀ (t : Time), 0 < t → ∀ x : ClosedChamber n,
          HasDensityOn (Measure.map Subtype.val (Q.kernel t x)) volume (positiveChamber n)
              (driftSpectralDensity ((k - n : ℕ) : ℝ) μ.val t x.val) := by
  exact MatrixBMDrift.theorem11 k n

public theorem proposition21 (k n : ℕ) {Ω : Type*} [MeasurableSpace Ω] :
  n ≤ k → ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
    IsComplexMatrixBrownian P B →
      ∃ L Q : MarkovSemigroup (PSDMatrix n),
        (∀ (t : Time) (A : CMatrix k n),
          L.kernel t (gram A) = Measure.map (fun Z => gram (A + Z)) (matrixGaussian k n t)) ∧
        HasMarkovLaw P (driftedGram B M) Q ∧
        (∀ᵐ ω ∂P, (driftedGram B M 0 ω).val = 0) ∧
        (∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (driftedGram B M t ω).val.PosDef) ∧
        (∀ X, 0 < matrixBesselH M X) ∧
        ∀ (t : Time) (X : PSDMatrix n),
          Q.kernel t X =
            (L.kernel t X).withDensity
              (fun Y => ENNReal.ofReal
                (Real.exp (-driftEnergy M * (t : ℝ) / 2) *
                  (matrixBesselH M Y / matrixBesselH M X))) := by
  exact MatrixBMDrift.proposition21 k n

end MatrixBMDrift.ComparatorMatrix
