module

public import MatrixBMDrift.UnitaryBesselConfluenceOrbits

/-!
# Single Haar evaluation and Proposition 2.1 from strict square spectra

A rectangular single orbital weight is exactly the square single orbital
weight of `M * Aᴴ`. This literal trace identity lets the already checked
single-alternant confluence handle the forced rectangular zero eigenvalues.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology Matrix ComplexOrder
open Filter Matrix MeasureTheory

namespace MatrixBMDrift.CompactHaarSchur

/-- The actual single-Haar weight is continuous in its first matrix argument. -/
theorem continuous_unitaryOrbitWeight_first {k n : ℕ} (A : CMatrix k n) :
    Continuous (fun M : CMatrix k n => unitaryOrbitWeight M A) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_unitaryOrbitWeight_pair k n).comp (continuous_id.prodMk continuous_const)

/-- An evaluation of the square single-Haar integral on positive strict Gram spectra
extends to every square matrix, retaining exactly the prescribed constant. -/
theorem squareSingleOrbitEvaluation_of_strict {k : ℕ} (c : ℝ)
    (heq : ∀ B : CMatrix k k,
      StrictMono (ascendingEigenvalues (gram B)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram B)).val i) →
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram B)).val = c * unitaryOrbitWeight B 1)
    (B : CMatrix k k) :
    singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
      (ascendingEigenvalues (gram B)).val = c * unitaryOrbitWeight B 1 := by
  obtain ⟨L, hL, hspec⟩ := exists_matrix_strictRowApproximation (le_refl k) B
  have hb := tendsto_singleAlternant_strictRowApproximation
    (ascendingEigenvalues (gram B)).val (ascendingEigenvalues (gram B)).property.2
    (fun j : Fin k => matrixBesselColumn j.val) (by
      intro i j
      exact ((contDiff_id.pow j.val).mul (contDiff_besselSeries (Nat.cast_nonneg j.val))).contDiffAt.of_le
        (by exact_mod_cast le_top))
  have hf := ((continuous_unitaryOrbitWeight_first (1 : CMatrix k k)).const_mul c).tendsto B |>.comp hL
  have hh : (fun ε => singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
      (strictRowApproximation (ascendingEigenvalues (gram B)).val ε))
      =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun ε => c * unitaryOrbitWeight (L ε) 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hspec ε hε]
    apply heq
    · rw [hspec ε hε]
      exact strictRowApproximation_strictMono _ (ascendingEigenvalues (gram B)).property.2 hε
    · rw [hspec ε hε]
      exact strictRowApproximation_pos _ (ascendingEigenvalues (gram B)).property.1 hε
  exact tendsto_nhds_unique (hb.congr' hh) hf

/-- The rectangular and square single Haar integrands agree by the literal cyclic trace identity. -/
theorem unitaryOrbitWeight_eq_square_product {k n : ℕ} (M A : CMatrix k n) :
    unitaryOrbitWeight M A = unitaryOrbitWeight (M * Aᴴ) (1 : CMatrix k k) := by
  unfold unitaryOrbitWeight
  apply integral_congr_ae
  filter_upwards [] with U
  unfold unitaryOrbitExponential
  rw [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle Mᴴ (U : CMatrix k k) A]

/-- The literal matrix-Bessel spectrum is the square product Gram spectrum. -/
theorem matrixBesselH_eq_square_product {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (X : PSDMatrix n) :
    matrixBesselH M X =
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram (M * (gramSection hkn X)ᴴ))).val := by
  let A := gramSection hkn X
  let B := M * Aᴴ
  have hA : Aᴴ * A = X.val := congrArg Subtype.val (gram_gramSection hkn X)
  have hY : M * X.val * Mᴴ = B * Bᴴ := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hA]
    simp only [Matrix.mul_assoc]
  have hs : ascendingEigenvalues
      (⟨M * X.val * Mᴴ, X.property.mul_mul_conjTranspose_same M⟩ : PSDMatrix k) =
      ascendingEigenvalues (gram B) := by
    apply ascendingEigenvalues_eq_of_charpoly_eq
    change (M * X.val * Mᴴ).charpoly = (Bᴴ * B).charpoly
    rw [hY, Matrix.charpoly_mul_comm]
  exact congrArg (fun z : ClosedChamber k =>
    singleAlternant (fun j : Fin k => matrixBesselColumn j.val) z.val) hs

/-- Strict square single-Haar evaluation supplies the exact all-PSD rectangular
single-orbit hypothesis consumed by Proposition 2.1, including every forced zero. -/
theorem singleOrbitEvaluation_of_strict_square {k n : ℕ} (hkn : n ≤ k) (c : ℝ)
    (heq : ∀ B : CMatrix k k,
      StrictMono (ascendingEigenvalues (gram B)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram B)).val i) →
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram B)).val = c * unitaryOrbitWeight B 1)
    (M : CMatrix k n) (X : PSDMatrix n) :
    matrixBesselH M X = c * gramOrbitWeight hkn M X := by
  rw [matrixBesselH_eq_square_product hkn,
    squareSingleOrbitEvaluation_of_strict c heq]
  rw [gramOrbitWeight, unitaryOrbitWeight_eq_square_product M (gramSection hkn X)]

/-- Proposition 2.1 follows from positive strict double-Haar evaluation and
positive strict square single-Haar evaluation, with both exact constants preserved. -/
theorem proposition21_of_strict_orbits {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (hkn : n ≤ k) {cDouble cSingle : ℝ} (hcDouble : 0 < cDouble) (hcSingle : 0 < cSingle)
    (hDouble : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val = cDouble * spectralOrbitWeight hkn M y)
    (hSingle : ∀ B : CMatrix k k,
      StrictMono (ascendingEigenvalues (gram B)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram B)).val i) →
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram B)).val = cSingle * unitaryOrbitWeight B 1) :
    proposition21Statement k n (Ω := Ω) := by
  apply proposition21_of_orbits hkn
  · intro M
    exact ⟨cDouble, hcDouble, doubleOrbitEvaluation_of_strict hkn cDouble hDouble M⟩
  · intro M
    exact ⟨cSingle, hcSingle, singleOrbitEvaluation_of_strict_square hkn cSingle hSingle M⟩

/-- A strict square single-orbit evaluation necessarily has the established matrix-Bessel constant. -/
theorem singleOrbitNormalization_eq_of_strict {k : ℕ} (c : ℝ)
    (heq : ∀ B : CMatrix k k,
      StrictMono (ascendingEigenvalues (gram B)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram B)).val i) →
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram B)).val = c * unitaryOrbitWeight B 1) :
    c = matrixBesselNormalization k := by
  have h := squareSingleOrbitEvaluation_of_strict c heq (0 : CMatrix k k)
  have hz : gram (0 : CMatrix k k) = (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix k) := by
    apply Subtype.ext
    simp [gram]
  rw [hz, ascendingEigenvalues_zero_for_normalization,
    singleAlternant_matrixBesselColumn_zero] at h
  have hw : unitaryOrbitWeight (0 : CMatrix k k) (1 : CMatrix k k) = 1 := by
    simp [unitaryOrbitWeight, unitaryOrbitExponential]
  rw [hw, mul_one] at h
  exact h.symm

/-- Literal strict single and double normalized Haar integrals suffice for Proposition 2.1.
Both positive normalization constants pass unchanged to the all-closed consumer. -/
theorem proposition21_of_strict_Haar {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    (hkn : n ≤ k) {cDouble cSingle : ℝ} (hcDouble : 0 < cDouble) (hcSingle : 0 < cSingle)
    (hDouble : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      StrictMono (ascendingEigenvalues (gram M)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram M)).val i) →
      StrictMono y.val → (∀ i, 0 < y.val i) →
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val y.val =
          cDouble * ∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) *
            gramSection hkn (spectralDiagonal y) * (V : CMatrix n n))).trace).re)
              ∂unitaryHaar n ∂unitaryHaar k)
    (hSingle : ∀ B : CMatrix k k,
      StrictMono (ascendingEigenvalues (gram B)).val →
      (∀ i, 0 < (ascendingEigenvalues (gram B)).val i) →
      singleAlternant (fun j : Fin k => matrixBesselColumn j.val)
        (ascendingEigenvalues (gram B)).val =
          cSingle * ∫ U, Real.exp (((Bᴴ * (U : CMatrix k k)).trace).re) ∂unitaryHaar k) :
    proposition21Statement k n (Ω := Ω) := by
  apply proposition21_of_strict_orbits hkn hcDouble hcSingle
  · intro M y hM hM0 hy hy0
    rw [spectralOrbitWeight_eq_HaarSection]
    exact hDouble M y hM hM0 hy hy0
  · intro B hB hB0
    simpa only [unitaryOrbitWeight, unitaryOrbitExponential, Matrix.mul_one] using
      hSingle B hB hB0

end MatrixBMDrift.CompactHaarSchur
