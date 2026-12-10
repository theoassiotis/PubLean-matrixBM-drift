module

public import MatrixBMDrift.UnitarySchurCharacterData
public import MatrixBMDrift.UnitarySchurOrbitEvaluation

/-! Exact single and double unitary orbital integrals and their application
to the two matrix-process theorems. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace MatrixBMDrift

open CompactHaarSchur

/-- The single Haar integral for the actual closed Gram-space orbital weight. -/
theorem matrixBesselH_eq_normalized_gramOrbitWeight {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (X : PSDMatrix n) :
    matrixBesselH M X = matrixBesselNormalization k * gramOrbitWeight hkn M X :=
  gramOrbitEvaluation_of_schurData hkn tensorPowerSchurCharacterData M X

/-- The double Haar integral for the actual ordered spectral orbital weight,
including repeated drift and state eigenvalues. -/
theorem doubleBessel_eq_normalized_spectralOrbitWeight {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (y : ClosedChamber n) :
    doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
      (ascendingEigenvalues (gram M)).val y.val =
        doubleBesselOrbitNormalization k n * spectralOrbitWeight hkn M y :=
  spectralOrbitEvaluation_of_schurData hkn tensorPowerSchurCharacterData M y



theorem theorem11 {Ω : Type*} [MeasurableSpace Ω] (k n : ℕ) :
    theorem11Statement k n (Ω := Ω) := by
  intro hkn
  exact theorem11_of_gram_density_and_orbit hkn
    (matrixGaussian_hermitianGram_density hkn)
    (fun M => ⟨doubleBesselOrbitNormalization k n, doubleBesselOrbitNormalization_pos k n,
      doubleBessel_eq_normalized_spectralOrbitWeight hkn M⟩) hkn

/-- Proposition 2.1 for the actual Gram process with its explicit
single-unitary Bessel transform and all-positive-time definiteness. -/
theorem proposition21 {Ω : Type*} [MeasurableSpace Ω] (k n : ℕ) :
    proposition21Statement k n (Ω := Ω) := by
  intro hkn
  exact proposition21_of_gram_density_and_orbits hkn
    (matrixGaussian_hermitianGram_density hkn)
    (fun M => ⟨doubleBesselOrbitNormalization k n, doubleBesselOrbitNormalization_pos k n,
      doubleBessel_eq_normalized_spectralOrbitWeight hkn M⟩)
    (fun M => ⟨matrixBesselNormalization k, matrixBesselNormalization_pos k,
      matrixBesselH_eq_normalized_gramOrbitWeight hkn M⟩) hkn

end MatrixBMDrift
