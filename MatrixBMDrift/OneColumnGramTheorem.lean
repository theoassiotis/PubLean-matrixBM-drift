module

public import MatrixBMDrift.DriftGramMarkov
public import MatrixBMDrift.OneColumnTheorem
public import MatrixBMDrift.RankOneBessel

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ENNReal NNReal

namespace MatrixBMDrift

private theorem ascendingEigenvalues_one_injective :
    Function.Injective (@ascendingEigenvalues 1) := by
  intro X Y h
  apply Subtype.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [← ofReal_ascendingEigenvalues_one X, ← ofReal_ascendingEigenvalues_one Y, h]

theorem spectralConjugate_one (U : Matrix.unitaryGroup (Fin 1) ℂ) (X : PSDMatrix 1) :
    spectralConjugate U X = X :=
  ascendingEigenvalues_one_injective (ascendingEigenvalues_spectralConjugate U X)

theorem spectralOrbitWeight_ascendingEigenvalues_one {k : ℕ} (hkn : 1 ≤ k)
    (M : CMatrix k 1) (X : PSDMatrix 1) :
    spectralOrbitWeight hkn M (ascendingEigenvalues X) = gramOrbitWeight hkn M X := by
  rw [spectralOrbitWeight_ascendingEigenvalues]
  simp_rw [spectralConjugate_one]
  simp

theorem posDef_of_ascendingEigenvalues_one_pos (X : PSDMatrix 1)
    (h : 0 < (ascendingEigenvalues X).val 0) : X.val.PosDef := by
  apply X.property.1.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hs := sum_ascendingEigenvalues X (fun r : ℝ => r)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hs
  rw [show i = 0 from Subsingleton.elim _ _, hs]
  exact h



theorem IsComplexMatrixBrownian.matrixBesselH_eq_gramOrbitWeight_one
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix (m + 1) 1} (h : IsComplexMatrixBrownian P B)
    (hkn : 1 ≤ m + 1) (M : CMatrix (m + 1) 1) (X : PSDMatrix 1) :
    matrixBesselH M X = matrixBesselNormalization (m + 1) * gramOrbitWeight hkn M X := by
  rw [← spectralOrbitWeight_ascendingEigenvalues_one hkn M X,
    h.spectralOrbitWeight_one hkn M (ascendingEigenvalues X), matrixBesselH_one]
  simp

theorem IsComplexMatrixBrownian.ae_driftedGram_one_posDef
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k 1} (h : IsComplexMatrixBrownian P B)
    (hkn : 1 ≤ k) (M : CMatrix k 1) :
    ∀ᵐ ω ∂P, ∀ t : Time, 0 < t → (driftedGram B M t ω).val.PosDef := by
  filter_upwards [h.ae_drift_spectrum_positiveChamber_of_centered M
    (h.ae_centralSpectrum_one_positive hkn)] with ω hω
  intro t ht
  exact posDef_of_ascendingEigenvalues_one_pos _ ((hω t ht).1 0)



theorem proposition21_one {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) :
    proposition21Statement k 1 (Ω := Ω) := by
  cases k with
  | zero =>
    intro hkn
    omega
  | succ m =>
    intro hkn P B M hB
    have hWeight := hB.matrixBesselH_eq_gramOrbitWeight_one hkn M
    have hc := matrixBesselNormalization_pos (m + 1)
    refine ⟨centralGramSemigroup hkn, driftGramOrbitSemigroup hkn M,
      centralGramKernel_apply hkn, hB.hasMarkovLaw_driftedGramOrbit hkn M,
      hB.driftedGram_zero_ae M, hB.ae_driftedGram_one_posDef hkn M, ?_, ?_⟩
    · intro X
      rw [hWeight X]
      exact mul_pos hc (gramOrbitWeight_pos hkn M X)
    · intro t X
      rw [driftGramOrbitSemigroup_kernel]
      congr 1
      funext Y
      rw [hWeight Y, hWeight X, mul_div_mul_left _ _ hc.ne']

end MatrixBMDrift
