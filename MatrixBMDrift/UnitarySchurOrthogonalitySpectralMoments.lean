module

public import MatrixBMDrift.UnitarySchurOrthogonalityMoments
public import MatrixBMDrift.SpectralPathTilt

/-!
# Exact moment series for the existing spectral orbital weight

This adapter identifies the existing closed-state spectral weight with the
literal double-unitary integral and its convergent even trace-moment series.
It supplies no Bessel or Schur-character evaluation of the moments.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace MatrixBMDrift.CompactHaarSchur
noncomputable section

/-- The Gram weight's exact analytic series, including singular PSD states. -/
theorem gramOrbitWeight_eq_tsum_even_moments {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (X : PSDMatrix n) :
    gramOrbitWeight hkn M X =
      ∑' r : ℕ, unitaryOrbitMoment M (gramSection hkn X) (2 * r) /
        ((2 * r).factorial : ℝ) :=
  unitaryOrbitWeight_eq_tsum_even_moments M (gramSection hkn X)

/-- Any actual rectangular representative gives the same right-Haar averaged spectral weight. -/
theorem spectralOrbitWeight_eq_right_average {k n : ℕ} (hkn : n ≤ k)
    (M A : CMatrix k n) :
    spectralOrbitWeight hkn M (ascendingEigenvalues (gram A)) =
      ∫ V, unitaryOrbitWeight M (A * (V : CMatrix n n)) ∂unitaryHaar n := by
  rw [spectralOrbitWeight_ascendingEigenvalues]
  have hrep (V : Matrix.unitaryGroup (Fin n) ℂ) :
      gramOrbitWeight hkn M (spectralConjugate V (gram A)) =
        unitaryOrbitWeight M (A * ((V : CMatrix n n)ᴴ)) := by
    rw [← gram_mul_unitary_adjoint, gramOrbitWeight_gram]
  simp_rw [hrep]
  change (∫ V, unitaryOrbitWeight M (A * ((V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) :
    CMatrix n n)) ∂unitaryHaar n) = _
  exact integral_inv_eq_self (μ := unitaryHaar n)
    (fun V : Matrix.unitaryGroup (Fin n) ℂ => unitaryOrbitWeight M (A * (V : CMatrix n n)))

/-- The exact double-unitary integral is already the existing spectral orbital weight,
without a distinct-spectrum or positive-definiteness restriction. -/
theorem spectralOrbitWeight_eq_doubleUnitaryIntegral {k n : ℕ} (hkn : n ≤ k)
    (M A : CMatrix k n) :
    spectralOrbitWeight hkn M (ascendingEigenvalues (gram A)) =
      ∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) * A *
        (V : CMatrix n n))).trace).re) ∂unitaryHaar n ∂unitaryHaar k := by
  rw [spectralOrbitWeight_eq_right_average]
  have hj : Integrable (fun p => Real.exp (doubleOrbitTrace M A p))
      ((unitaryHaar k).prod (unitaryHaar n)) :=
    (continuous_doubleOrbitTrace M A).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (V : Matrix.unitaryGroup (Fin n) ℂ) :
      unitaryOrbitWeight M (A * (V : CMatrix n n)) =
        ∫ U, Real.exp (doubleOrbitTrace M A (U, V)) ∂unitaryHaar k := by
    unfold unitaryOrbitWeight unitaryOrbitExponential doubleOrbitTrace
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  exact (integral_integral_swap hj).symm

/-- The actual spectral orbital weight has an exact convergent even Haar-moment series. -/
theorem spectralOrbitWeight_eq_tsum_even_moments {k n : ℕ} (hkn : n ≤ k)
    (M A : CMatrix k n) :
    spectralOrbitWeight hkn M (ascendingEigenvalues (gram A)) =
      ∑' r : ℕ, doubleUnitaryOrbitMoment M A (2 * r) / ((2 * r).factorial : ℝ) := by
  rw [spectralOrbitWeight_eq_doubleUnitaryIntegral,
    doubleUnitaryOrbitExponential_eq_tsum_even_moments]

/-- The same exact series on every closed spectral row, using the existing canonical section. -/
theorem spectralOrbitWeight_closed_eq_tsum_even_moments {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (x : ClosedChamber n) :
    spectralOrbitWeight hkn M x =
      ∑' r : ℕ, doubleUnitaryOrbitMoment M (gramSection hkn (spectralDiagonal x)) (2 * r) /
        ((2 * r).factorial : ℝ) := by
  let A := gramSection hkn (spectralDiagonal x)
  have hx : ascendingEigenvalues (gram A) = x := by
    rw [gram_gramSection, ascendingEigenvalues_spectralDiagonal]
  have H := spectralOrbitWeight_eq_tsum_even_moments hkn M A
  rw [hx] at H
  exact H

/-- The normalized Gram orbital weight is bounded below by one at every PSD state. -/
theorem one_le_gramOrbitWeight {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (X : PSDMatrix n) :
    1 ≤ gramOrbitWeight hkn M X :=
  one_le_unitaryOrbitWeight M (gramSection hkn X)

/-- A direct normalized lower bound for the existing spectral weight. -/
theorem one_le_spectralOrbitWeight {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (x : ClosedChamber n) :
    1 ≤ spectralOrbitWeight hkn M x := by
  let A := gramSection hkn (spectralDiagonal x)
  have hx : ascendingEigenvalues (gram A) = x := by
    rw [gram_gramSection, ascendingEigenvalues_spectralDiagonal]
  rw [← hx, spectralOrbitWeight_eq_doubleUnitaryIntegral]
  exact one_le_doubleUnitaryOrbitExponential M A

end
end MatrixBMDrift.CompactHaarSchur
