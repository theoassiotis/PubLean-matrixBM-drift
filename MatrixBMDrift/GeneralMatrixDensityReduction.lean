module

public import MatrixBMDrift.CentralSpectralTranslationWeylWishart
public import MatrixBMDrift.MatrixSpectralSupport

/-! The general matrix theorems with the remaining exact Gram density
and orbital evaluations as their only analytic inputs. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixBMDrift

/-- The Gaussian Gram density and the double Haar Bessel evaluation
suffice for the general Theorem 1.1, including its all-time support. -/
theorem theorem11_of_gram_density_and_orbit
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hGram : ∀ (t : Time), 0 < t →
      (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
        (OV.MatrixModel.hermitianLebesgue n).withDensity
          (fun A => ENNReal.ofReal (complexWishartMatrixDensity k n t A)))
    (hDouble : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    theorem11Statement k n (Ω := Ω) := by
  apply theorem11_of_gram_density_orbit_and_interiority hkn hGram hDouble
  intro P B M hB
  exact hB.ae_drift_spectrum_positiveChamber_of_central_density hkn M
    (fun t ht x _ =>
      centralSpectralSemigroup_hasDensityOn_of_gram_density_and_orbit hkn t ht x
        (hGram t ht) hDouble)

/-- The same central density proves all-time positive definiteness for
Proposition 2.1. Its remaining additional input is the single Haar
Bessel evaluation on the closed Gram state space. -/
theorem proposition21_of_gram_density_and_orbits
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hGram : ∀ (t : Time), 0 < t →
      (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
        (OV.MatrixModel.hermitianLebesgue n).withDensity
          (fun A => ENNReal.ofReal (complexWishartMatrixDensity k n t A)))
    (hDouble : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y)
    (hSingle : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧
      ∀ X : PSDMatrix n, matrixBesselH M X = c * gramOrbitWeight hkn M X) :
    proposition21Statement k n (Ω := Ω) :=
  proposition21_of_orbital_evaluation_and_central_density hkn hSingle
    (fun t ht x _ =>
      centralSpectralSemigroup_hasDensityOn_of_gram_density_and_orbit hkn t ht x
        (hGram t ht) hDouble)

end MatrixBMDrift
