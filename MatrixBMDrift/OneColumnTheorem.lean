module

public import MatrixBMDrift.OneColumnSpectralDensity
public import MatrixBMDrift.MatrixPathSupport
public import MatrixBMDrift.BesqPotentialMartingale

@[expose] public section

open Filter MeasureTheory
open scoped NNReal

namespace MatrixBMDrift

theorem IsComplexMatrixBrownian.ae_centralSpectrum_one_positive
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {P : Measure Ω} {B : Time → Ω → CMatrix k 1}
    (h : IsComplexMatrixBrownian P B) (hkn : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ t > 0, (ascendingEigenvalues (gram (B t ω))).val ∈ positiveChamber 1 := by
  have hStart : ∀ᵐ ω ∂P, driftEnergy (B 0 ω) = 0 := by
    filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
    simp [hω, driftEnergy]
  have hCont : ∀ᵐ ω ∂P, Continuous (fun t => driftEnergy (B t ω)) := by
    filter_upwards [h.ae_continuous] with ω hω
    exact (continuous_driftEnergy k 1).comp hω
  have hNonneg (t : Time) (ω : Ω) : 0 ≤ driftEnergy (B t ω) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hPos := (h.hasMarkovLaw_centralBesq_one hkn).ae_besq_pos_at_all_positive_times
    (by positivity) (show 0 ≤ (0 : ℝ) from le_rfl) hNonneg hStart hCont
  filter_upwards [hPos] with ω hω t ht
  have he : driftEnergy (B t ω) = (ascendingEigenvalues (gram (B t ω))).val 0 := by
    rw [driftEnergy_eq_sum_ascendingEigenvalues, Fin.sum_univ_one]
  refine ⟨fun i => ?_, fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact he ▸ hω t ht



theorem theorem11_one {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) :
    theorem11Statement k 1 (Ω := Ω) := by
  intro hkn P B M h
  exact ⟨driftSpectralOrbitSemigroup hkn M, h.hasMarkovLaw_driftedSpectrum hkn M,
    h.driftedSpectrum_zero_ae M,
    h.ae_drift_spectrum_positiveChamber_of_centered M (h.ae_centralSpectrum_one_positive hkn),
    h.driftedSpectrum_one_hasDensityOn hkn M⟩

end MatrixBMDrift
