module

public import MatrixBMDrift.BesqVandermondeMatrix
public import MatrixBMDrift.CentralSpectralTranslationWishart
public import MatrixBMDrift.DriftGramMarkov

/-! The matrix path support follows from the identified central transition.
The reference path law is the actual Vandermonde transform of killed BESQ. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Matrix NNReal ComplexOrder

namespace MatrixBMDrift

/-- Positivity of all sorted Gram eigenvalues is positive definiteness. -/
theorem posDef_of_ascendingEigenvalues_pos {n : ℕ} (X : PSDMatrix n)
    (h : ∀ i, 0 < (ascendingEigenvalues X).val i) : X.val.PosDef := by
  apply X.property.1.posDef_iff_eigenvalues_pos.mpr
  intro j
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let i := (Fin.cast (Fintype.card_fin n) (e.symm j)).rev
  have hi := h i
  change 0 < X.property.1.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev) at hi
  change 0 < X.property.1.eigenvalues₀ (e.symm j)
  simpa only [i, Fin.rev_rev, Fin.cast_cast, Fin.cast_eq_self] using hi

/-- The two remaining evaluations for the general Theorem 1.1 are the
origin spectral law and the double-unitary Bessel formula. All-time
interiority now follows from these rather than being a separate premise. -/
theorem theorem11_of_origin_spectral_law_and_orbit
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hzero : ∀ (t : Time), 0 < t → HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t (0 : Row n)))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    theorem11Statement k n (Ω := Ω) := by
  apply theorem11_of_origin_spectral_law_orbit_and_interiority hkn hzero horbit
  intro P B M hB
  exact hB.ae_drift_spectrum_positiveChamber_of_central_density hkn M
    (fun t ht x _ => centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit_evaluations
      hkn t ht x (hzero t ht) horbit)

/-- The central spectral identification gives the simultaneous positivity
clause of Proposition 2.1. Its remaining orbital premise is the literal
single-unitary Bessel evaluation. -/
theorem proposition21_of_orbital_evaluation_and_central_density
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧
      ∀ X : PSDMatrix n, matrixBesselH M X = c * gramOrbitWeight hkn M X)
    (hDensity : ∀ (t : Time), 0 < t → ∀ x : ClosedChamber n, x.val ∈ positiveChamber n →
      HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
        volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val)) :
    proposition21Statement k n (Ω := Ω) := by
  apply proposition21_of_orbital_evaluation_and_positive_times hkn horbit
  intro P B M hB
  filter_upwards [hB.ae_drift_spectrum_positiveChamber_of_central_density hkn M hDensity] with ω hw t ht
  exact posDef_of_ascendingEigenvalues_pos (driftedGram B M t ω) (hw t ht).1

end MatrixBMDrift
