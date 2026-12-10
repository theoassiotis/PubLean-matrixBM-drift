module

public import MatrixBMDrift.BesqVandermondeSupport
public import MatrixBMDrift.MatrixPathSupport
public import MatrixBMDrift.MatrixSpectralSimplicity
public import MatrixBMDrift.SpectralOrbitSemigroup

/-! The matrix-process receiving adapter: the actual centered and drifted
spectra avoid collisions and zero simultaneously once the interior central
transition is identified with the literal BESQ determinant formula. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

/-- A concrete interior row, used only as the measurable readout fallback. -/
def positiveIntegerRow (n : ℕ) : Chamber n :=
  ⟨fun i => (i.val : ℝ) + 1, by
    constructor
    · intro i
      change (0 : ℝ) < (i.val : ℝ) + 1
      positivity
    · intro i j hij
      have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      change (i.val : ℝ) + 1 < (j.val : ℝ) + 1
      linarith⟩

/-- The actual central matrix spectrum stays in the positive chamber at
every positive time on one event. The sole spectral identification input is
the central kernel's equation (1) density from interior starting spectra. -/
theorem IsComplexMatrixBrownian.ae_central_spectrum_positiveChamber_of_density
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (hkn : n ≤ k)
    (hDensity : ∀ t : Time, 0 < t → ∀ x : ClosedChamber n, x.val ∈ positiveChamber n →
      HasDensityOn (((centralSpectralSemigroup hkn).kernel t x).map Subtype.val)
        volume (positiveChamber n) (centralSpectralDensity ((k-n : ℕ) : ℝ) t x.val)) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t →
      (ascendingEigenvalues (gram (B t ω))).val ∈ positiveChamber n := by
  refine ae_positive_time_chamber_of_central_observable (by positivity)
    (positiveIntegerRow n) (Subtype.val : ClosedChamber n → Row n) measurable_subtype_coe
    (h.hasMarkovLaw_centralSpectrum hkn) ?_ hDensity ?_
  · intro t ht
    simpa only [driftedGram, smul_zero, add_zero] using
      h.driftedGram_positiveChamber_ae hkn (0 : CMatrix k n) t ht
  · have hc : Continuous (fun A : CMatrix k n => (ascendingEigenvalues (gram A)).val) :=
      continuous_subtype_val.comp ((continuous_ascendingEigenvalues n).comp continuous_gram)
    exact h.ae_continuous.mono fun ω hw => hc.comp hw

/-- Finite-horizon Gaussian likelihood transfers simultaneous collision and
zero avoidance to the actual matrix Brownian motion with arbitrary drift. -/
theorem IsComplexMatrixBrownian.ae_drift_spectrum_positiveChamber_of_central_density
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n)
    (hDensity : ∀ t : Time, 0 < t → ∀ x : ClosedChamber n, x.val ∈ positiveChamber n →
      HasDensityOn (((centralSpectralSemigroup hkn).kernel t x).map Subtype.val)
        volume (positiveChamber n) (centralSpectralDensity ((k-n : ℕ) : ℝ) t x.val)) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t →
      (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n :=
  h.ae_drift_spectrum_positiveChamber_of_centered M
    (h.ae_central_spectrum_positiveChamber_of_density hkn hDensity)

end MatrixBMDrift
