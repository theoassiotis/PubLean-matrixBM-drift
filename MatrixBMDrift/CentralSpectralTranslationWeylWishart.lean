module

public import MatrixBMDrift.CentralSpectralTranslationWeylConsumer
public import Mathlib.Analysis.Matrix.PosDef
import MatrixBMDrift.ConditionedLimit

/-!
# The literal Wishart coefficient after the proved Weyl formula

The remaining matrix-density premise is stated as an equality for the actual
Gaussian Gram law. The Weyl formula, its normalization, and the passage to
arbitrary spectral starts are proved rather than supplied as premises.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

def complexWishartMatrixCoefficient (m n : ℕ) (t : Time) : ℝ :=
  ((2*(t : ℝ))^(n*(m+n)) * Real.pi^(n*(n-1)/2) *
    ∏ j : Fin n, ((m+j.val).factorial : ℝ))⁻¹

/-- The spectral expression of the matrix determinant/trace weight, before
Weyl supplies its Vandermonde. Its indicator is the positive-definite cone. -/
def complexWishartMatrixSpectralBody (m n : ℕ) (t : Time) (y : Row n) : ℝ :=
  if ∀ i, 0 < y i then complexWishartMatrixCoefficient m n t *
    Real.exp (-(∑ i, y i)/(2*(t : ℝ))) * ∏ i, y i^m else 0

theorem measurable_complexWishartMatrixSpectralBody (m n : ℕ) (t : Time) :
    Measurable (complexWishartMatrixSpectralBody m n t) := by
  unfold complexWishartMatrixSpectralBody
  apply Measurable.ite
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · fun_prop
  · exact measurable_const

private theorem measurableSet_positiveRow (n : ℕ) :
    MeasurableSet {y : Row n | ∀ i, 0 < y i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem weylConstant_eq_fin (n : ℕ) :
    OV.MatrixModel.weylConstant n = ENNReal.ofReal
      (Real.pi^(n*(n-1)/2) / ∏ j : Fin n, (j.val.factorial : ℝ)) := by
  rw [OV.MatrixModel.weylConstant_eq,
    Fin.prod_univ_eq_prod_range (fun j : ℕ => (j.factorial : ℝ))]

private theorem matrix_weyl_coefficient (m n : ℕ) (t : Time) (ht : 0 < t) :
    (Real.pi^(n*(n-1)/2) / ∏ j : Fin n, (j.val.factorial : ℝ)) *
      complexWishartMatrixCoefficient m n t =
        ((2*(t : ℝ))^(n*(m+n)) *
          ∏ j : Fin n, (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ))⁻¹ := by
  have hJ : (∏ j : Fin n, (j.val.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast Nat.factorial_ne_zero j.val)
  have hM : (∏ j : Fin n, ((m+j.val).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast Nat.factorial_ne_zero (m+j.val))
  unfold complexWishartMatrixCoefficient
  rw [Finset.prod_mul_distrib]
  field_simp [hJ, hM, ne_of_gt Real.pi_pos, ne_of_gt (show (0 : ℝ) < 2*(t : ℝ) by positivity)]

private def wishartPolynomialDensity (m n : ℕ) (t : Time) (y : Row n) : ℝ :=
  Real.exp (-(∑ i, y i)/(2*(t : ℝ))) * (∏ i, y i^m) *
    (Matrix.vandermonde y).det^2 /
      ((2*(t : ℝ))^(n*(m+n)) *
        ∏ j : Fin n, (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ))

private theorem measurable_wishartPolynomialDensity (m n : ℕ) (t : Time) :
    Measurable (wishartPolynomialDensity m n t) := by
  have hV : Continuous (fun y : Row n => Matrix.vandermonde y) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).pow j.val
  have hD : Measurable (fun y : Row n => (Matrix.vandermonde y).det) := hV.matrix_det.measurable
  unfold wishartPolynomialDensity
  exact ((((by fun_prop : Measurable (fun y : Row n =>
    Real.exp (-(∑ i, y i)/(2*(t : ℝ))))).mul (by fun_prop)).mul (hD.pow_const 2)).div_const _)

private theorem det_vandermonde_eq_crossBlock_strict {n : ℕ} {y : Row n}
    (hy : StrictMono y) : (Matrix.vandermonde y).det = crossBlockVandermonde y := by
  classical
  rw [Matrix.det_vandermonde, crossBlockVandermonde]
  apply Finset.prod_congr rfl
  intro i _
  have he : Finset.Ioi i = Finset.univ.filter (fun j => i < j ∧ y i ≠ y j) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, (hy h).ne⟩, And.left⟩
  rw [he, Finset.prod_filter]

theorem matrixGaussian_origin_hasDensityOn_of_matrixWishartDensity
    {k n : ℕ} (_hkn : n ≤ k) (t : Time) (ht : 0 < t)
    (hmatrix : (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (OV.MatrixModel.hermitianLebesgue n).withDensity (fun A => ENNReal.ofReal
        (complexWishartMatrixSpectralBody (k-n) n t (ascendingHermitianSpectrum A)))) :
    HasDensityOn ((matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val))
      volume (positiveChamber n) (centralWishartSpectralDensity (k-n) n t) := by
  let m := k-n
  let P : Set (Row n) := {y | ∀ i, 0 < y i}
  let f := wishartPolynomialDensity m n t
  have he (y : Row n) :
      OV.MatrixModel.weylConstant n *
        (ENNReal.ofReal ((Matrix.vandermonde y).det^2) *
          ENNReal.ofReal (complexWishartMatrixSpectralBody m n t y)) =
        P.indicator (fun y => ENNReal.ofReal (f y)) y := by
    by_cases hy : y ∈ P
    · have hy' : ∀ i, 0 < y i := hy
      rw [Set.indicator_of_mem hy, complexWishartMatrixSpectralBody, ite_eq_left hy',
        weylConstant_eq_fin]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcoef := matrix_weyl_coefficient m n t ht
      dsimp only [f, wishartPolynomialDensity]
      simp only [div_eq_mul_inv] at hcoef ⊢
      rw [← hcoef]
      ring
    · have hy' : ¬ ∀ i, 0 < y i := hy
      rw [Set.indicator_of_notMem hy, complexWishartMatrixSpectralBody, ite_eq_right hy',
        ENNReal.ofReal_zero, mul_zero, mul_zero]
  have hμ := matrixGaussian_spectrum_eq_of_gram_matrix_density t
    (fun y => ENNReal.ofReal (complexWishartMatrixSpectralBody m n t y))
    (measurable_complexWishartMatrixSpectralBody m n t).ennreal_ofReal hmatrix
  rw [← withDensity_smul' _ _ (OV.MatrixModel.weylConstant_ne_top n)] at hμ
  change (matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val) =
    ((volume : Measure (Row n)).restrict {x | StrictMono x}).withDensity
      (fun y => OV.MatrixModel.weylConstant n *
        (ENNReal.ofReal ((Matrix.vandermonde y).det^2) *
          ENNReal.ofReal (complexWishartMatrixSpectralBody m n t y))) at hμ
  rw [show (fun y : Row n => OV.MatrixModel.weylConstant n *
    (ENNReal.ofReal ((Matrix.vandermonde y).det^2) *
      ENNReal.ofReal (complexWishartMatrixSpectralBody m n t y))) =
        P.indicator (fun y => ENNReal.ofReal (f y)) from funext he] at hμ
  rw [withDensity_indicator (measurableSet_positiveRow n),
    Measure.restrict_restrict (measurableSet_positiveRow n)] at hμ
  change (matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val) =
    densityOn volume (positiveChamber n) f at hμ
  have hf0 : ∀ᵐ y ∂volume.restrict (positiveChamber n), 0 ≤ f y := by
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    dsimp only [f, wishartPolynomialDensity]
    have hp : 0 ≤ ∏ i, y i^m := Finset.prod_nonneg (fun i _ => pow_nonneg (hy.1 i).le _)
    positivity
  have hd : HasDensityOn _ volume (positiveChamber n) f :=
    ⟨(measurable_wishartPolynomialDensity m n t).aemeasurable, hf0, hμ⟩
  apply hd.congr_ae
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  dsimp only [f, wishartPolynomialDensity, centralWishartSpectralDensity]
  rw [det_vandermonde_eq_crossBlock_strict hy.2]

theorem det_re_eq_prod_ascendingHermitianSpectrum {n : ℕ} (A : OV.MatrixModel.Hermitian n) :
    A.val.det.re = ∏ i, ascendingHermitianSpectrum A i := by
  have hd : A.val.det.re = ∏ i, (OV.MatrixModel.eigenvalues A).x i := by
    rw [A.property.det_eq_prod_eigenvalues]
    exact (congrArg Complex.re (OV.MatrixModel.prod_eigenvalues A (fun x : ℝ => (x : ℂ)))).trans
      (by rw [← Complex.ofReal_prod, Complex.ofReal_re])
  exact hd.trans (Equiv.prod_comp Fin.revPerm (fun i : Fin n => (OV.MatrixModel.eigenvalues A).x i)).symm

theorem trace_re_eq_sum_ascendingHermitianSpectrum {n : ℕ} (A : OV.MatrixModel.Hermitian n) :
    A.val.trace.re = ∑ i, ascendingHermitianSpectrum A i := by
  have hs : A.val.trace.re = ∑ i, A.property.eigenvalues i := by
    have h := congrArg Complex.re A.property.trace_eq_sum_eigenvalues
    simpa using h
  have he : (∑ i, A.property.eigenvalues i) = ∑ i, (OV.MatrixModel.eigenvalues A).x i := by
    have h := OV.MatrixModel.prod_eigenvalues A (fun x : ℝ => Multiplicative.ofAdd x)
    simpa using congrArg Multiplicative.toAdd h
  exact hs.trans (he.trans
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (OV.MatrixModel.eigenvalues A).x i)).symm)

theorem ascendingHermitianSpectrum_pos_iff_posDef {n : ℕ} (A : OV.MatrixModel.Hermitian n) :
    (∀ i, 0 < ascendingHermitianSpectrum A i) ↔ A.val.PosDef := by
  rw [A.property.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let j : Fin n := (Fin.cast (Fintype.card_fin n) (e.symm i)).rev
    have hj := h j
    change 0 < A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j.rev) at hj
    change 0 < A.property.eigenvalues₀ (e.symm i)
    simpa only [j, Fin.rev_rev, Fin.cast_cast, Fin.cast_refl, id_eq] using hj
  · intro h i
    obtain ⟨j, hj⟩ := OV.MatrixModel.exists_library_eigenvalue A i.rev
    change 0 < (OV.MatrixModel.eigenvalues A).x i.rev
    rw [hj]
    exact h j

/-- The concrete matrix determinant/trace density in real diagonal and planar
complex strict-upper entry Lebesgue coordinates. -/
def complexWishartMatrixDensity (k n : ℕ) (t : Time) (A : OV.MatrixModel.Hermitian n) : ℝ := by
  classical
  exact if A.val.PosDef then
    ((2*(t : ℝ))^(k*n) * Real.pi^(n*(n-1)/2) *
      ∏ j : Fin n, Real.Gamma (((k-n+j.val : ℕ) : ℝ)+1))⁻¹ *
        A.val.det.re^(k-n) * Real.exp (-A.val.trace.re/(2*(t : ℝ))) else 0

theorem complexWishartMatrixDensity_eq_spectralBody {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (A : OV.MatrixModel.Hermitian n) :
    complexWishartMatrixDensity k n t A =
      complexWishartMatrixSpectralBody (k-n) n t (ascendingHermitianSpectrum A) := by
  classical
  unfold complexWishartMatrixDensity complexWishartMatrixSpectralBody
  rw [← ascendingHermitianSpectrum_pos_iff_posDef A]
  split_ifs
  · rw [det_re_eq_prod_ascendingHermitianSpectrum, trace_re_eq_sum_ascendingHermitianSpectrum,
      Finset.prod_pow]
    simp only [complexWishartMatrixCoefficient, Nat.sub_add_cancel hkn,
      Real.Gamma_nat_eq_factorial, Nat.mul_comm n k]
    ring
  · rfl

/-- The actual origin spectral law follows from the sole literal Gaussian
Gram determinant/trace matrix-density identity. The ordered Weyl theorem and
all constants have already been proved. -/
theorem matrixGaussian_origin_hasDensityOn_of_gram_determinant_trace_density
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t)
    (hmatrix : (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (OV.MatrixModel.hermitianLebesgue n).withDensity
        (fun A => ENNReal.ofReal (complexWishartMatrixDensity k n t A))) :
    HasDensityOn ((matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val))
      volume (positiveChamber n) (centralWishartSpectralDensity (k-n) n t) := by
  apply matrixGaussian_origin_hasDensityOn_of_matrixWishartDensity hkn t ht
  simpa only [complexWishartMatrixDensity_eq_spectralBody hkn t] using hmatrix

/-- Arbitrary closed starting spectra, including repeated-start jets, from
the literal origin matrix density and the actual double-unitary evaluation. -/
theorem centralSpectralSemigroup_hasDensityOn_of_gram_density_and_orbit
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hmatrix : (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (OV.MatrixModel.hermitianLebesgue n).withDensity
        (fun A => ENNReal.ofReal (complexWishartMatrixDensity k n t A)))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) :=
  centralSpectralSemigroup_hasDensityOn_of_wishart_and_orbit hkn t ht x
    (matrixGaussian_origin_hasDensityOn_of_gram_determinant_trace_density hkn t ht hmatrix) horbit

/-- Theorem 1.1 along the central-transition route, with the remaining Gram
matrix-density, orbital-integral, and path-interiority inputs displayed. -/
theorem theorem11_of_gram_density_orbit_and_interiority
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hmatrix : ∀ (t : Time), 0 < t →
      (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
        (OV.MatrixModel.hermitianLebesgue n).withDensity
          (fun A => ENNReal.ofReal (complexWishartMatrixDensity k n t A)))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y)
    (hinterior : ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
      IsComplexMatrixBrownian P B → ∀ᵐ ω ∂P, ∀ t : Time, 0 < t →
        (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n) :
    theorem11Statement k n (Ω := Ω) :=
  theorem11_of_spectral_evaluations_and_interiority hkn
    (fun t ht x => centralSpectralSemigroup_hasDensityOn_of_gram_density_and_orbit
      hkn t ht x (hmatrix t ht) horbit) horbit hinterior

end
end MatrixBMDrift
