module

public import MatrixBMDrift.UnitarySchurOrbitEvaluationDouble
public import MatrixBMDrift.GeneralMatrixDensityReduction
public import MatrixBMDrift.WishartMatrixDensity




@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexOrder
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- Fubini, rank stability and the two Schur integrations give the finite
degree-r expansion at every rectangular pair of Gram spectra. -/
theorem doubleUnitaryOrbitMoment_eq_schurSum {m n r : ℕ} (M A : CMatrix (m+n) n)
    (Hlarge : TensorPowerSchurCharacterData (m+n) r) (Hsmall : TensorPowerSchurCharacterData n r) :
    ((doubleUnitaryOrbitMoment M A (2*r) / ((2*r).factorial : ℝ) : ℝ) : ℂ) =
      ∑ ell : increasingExponentsOfDegree n r,
        innerSchurCoefficient (prependExponentDegreeEmbedding m n r ell) *
          ((singleAlternant (fun j z => z ^ ell.val.val j) (ascendingEigenvalues (gram A)).val : ℂ) *
            (singleAlternant (fun j z => z ^ ell.val.val j) (ascendingEigenvalues (gram M)).val : ℂ) /
              (schurDimension ell.val : ℂ)) := by
  have hinner (V : Matrix.unitaryGroup (Fin n) ℂ) :
      (∫ U : Matrix.unitaryGroup (Fin (m+n)) ℂ, (A * V.val * Mᴴ * U.val).trace ^ r *
        star ((A * V.val * Mᴴ * U.val).trace ^ r) ∂unitaryHaar (m+n)) /
          ((2 : ℂ)^(2*r) * (r.factorial : ℂ)^2) =
        ∑ ell : increasingExponentsOfDegree n r,
          innerSchurCoefficient (prependExponentDegreeEmbedding m n r ell) *
            (singleAlternant (fun j z => z ^ ell.val.val j)
              (ascendingEigenvalues (rectangularHaarInnerGram M A V)).val : ℂ) := by
    rw [Hlarge.inner_balanced_eq_schurSum (A * V.val * Mᴴ), ascendingEigenvalues_double_balanced]
    exact schurSum_prependZero _
  rw [doubleUnitaryOrbitMoment_balanced, ← integral_div]
  simp_rw [hinner]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, Hsmall.integral_rectangularHaarInnerGram_schur_eq]
  · intro ell _
    exact (Hsmall.integrable_rectangularHaarInnerGram_schur M A ell).const_mul _

/-- The product of the two dimension factors and the squared multiplicity
is exactly the Bessel weight after dividing by its value at the zero row. -/
theorem doubleUnitaryOrbitMoment_eq_besselSchurSum {m n r : ℕ} (M A : CMatrix (m+n) n)
    (Hlarge : TensorPowerSchurCharacterData (m+n) r) (Hsmall : TensorPowerSchurCharacterData n r)
    (hx : StrictMono (ascendingEigenvalues (gram M)).val)
    (hy : StrictMono (ascendingEigenvalues (gram A)).val) :
    doubleUnitaryOrbitMoment M A (2*r) / ((2*r).factorial : ℝ) =
      ∑ ell ∈ increasingExponentsOfDegree n r,
        besselSchurTerm (m : ℝ) (ascendingEigenvalues (gram M)).val
          (ascendingEigenvalues (gram A)).val ell / doubleBesselOrbitNormalization (m+n) n := by
  apply Complex.ofReal_injective
  rw [doubleUnitaryOrbitMoment_eq_schurSum M A Hlarge Hsmall]
  simp only [Complex.ofReal_sum, ← Finset.sum_attach (increasingExponentsOfDegree n r)]
  apply Finset.sum_congr rfl
  intro ell _
  let epad := prependExponentDegreeEmbedding m n r ell
  let x := (ascendingEigenvalues (gram M)).val
  let y := (ascendingEigenvalues (gram A)).val
  have hw := besselSchurTerm_normalized (k := m+n) (n := n) x y ell.val
  simp only [Nat.add_sub_cancel_right] at hw
  have hd := (mem_increasingExponentsOfDegree ell.val).mp ell.property
  rw [← monomialSchurQuotient_eq_singleAlternant _ _ hx.injective,
    ← monomialSchurQuotient_eq_singleAlternant _ _ hy.injective, hw, hd, innerSchurCoefficient]
  rw [← factorialAlternantRatio_prependExponentDegreeEmbedding (m := m) ell,
    ← schurExponentialCoefficient_div_dimension, ← schurExponentialCoefficient_div_dimension,
    schurExponentialCoefficient_prependExponentDegreeEmbedding]
  push_cast
  field_simp
  ring

/-- Compare the proven real Taylor expansion and the absolutely summable
Bessel determinant resummation at every strict rectangular pair. -/
theorem doubleHaarEvaluation_of_schurData {k n : ℕ} (hkn : n ≤ k)
    (H : ∀ d r, TensorPowerSchurCharacterData d r) (M A : CMatrix k n)
    (hx : StrictMono (ascendingEigenvalues (gram M)).val)
    (hy : StrictMono (ascendingEigenvalues (gram A)).val) :
    doubleAlternant (fun a z => besselSeries ((k-n : ℕ) : ℝ) (a * z))
      (ascendingEigenvalues (gram M)).val (ascendingEigenvalues (gram A)).val =
        doubleBesselOrbitNormalization k n *
          (∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) * A *
            (V : CMatrix n n))).trace).re) ∂unitaryHaar n ∂unitaryHaar k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  let x := ascendingEigenvalues (gram M)
  let y := ascendingEigenvalues (gram A)
  have hv := (doubleBesselOrbitNormalization_pos (m+n) n).ne'
  have hs := (hasSum_besselSchurTerm (Nat.cast_nonneg m) x.val y.val hx hy
    x.property.1 y.property.1).div_const (doubleBesselOrbitNormalization (m+n) n)
  have hsum := (HasSum.by_exponentDegree hs).tsum_eq
  rw [doubleUnitaryOrbitExponential_eq_tsum_even_moments]
  simp_rw [fun r => doubleUnitaryOrbitMoment_eq_besselSchurSum M A (H (m+n) r) (H n r) hx hy]
  rw [hsum]
  simp only [Nat.add_sub_cancel_right]
  field_simp
  rfl

/-- The strict double-Haar evaluation discards the canonical section by
its exact Gram law, then extends by the already checked confluence limit. -/
theorem spectralOrbitEvaluation_of_schurData {k n : ℕ} (hkn : n ≤ k)
    (H : ∀ d r, TensorPowerSchurCharacterData d r) (M : CMatrix k n) (y : ClosedChamber n) :
    doubleAlternant (fun a z => besselSeries ((k-n : ℕ) : ℝ) (a * z))
      (ascendingEigenvalues (gram M)).val y.val =
        doubleBesselOrbitNormalization k n * spectralOrbitWeight hkn M y := by
  apply doubleOrbitEvaluation_of_strict hkn
  intro M y hM _ hy _
  rw [spectralOrbitWeight_eq_HaarSection]
  let A := gramSection hkn (spectralDiagonal y)
  have hA : ascendingEigenvalues (gram A) = y := by
    rw [gram_gramSection, ascendingEigenvalues_spectralDiagonal]
  have hh := doubleHaarEvaluation_of_schurData hkn H M A hM (hA ▸ hy)
  rw [hA] at hh
  exact hh

/-- The strict square single-Haar formula gives the full rectangular Gram
evaluation with singular and repeated spectra included. -/
theorem gramOrbitEvaluation_of_schurData {k n : ℕ} (hkn : n ≤ k)
    (H : ∀ d r, TensorPowerSchurCharacterData d r) (M : CMatrix k n) (X : PSDMatrix n) :
    matrixBesselH M X = matrixBesselNormalization k * gramOrbitWeight hkn M X := by
  apply singleOrbitEvaluation_of_strict_square hkn
  intro B hB _
  exact squareSingleHaarEvaluation_of_schurData (H k) B hB

end MatrixBMDrift.CompactHaarSchur
