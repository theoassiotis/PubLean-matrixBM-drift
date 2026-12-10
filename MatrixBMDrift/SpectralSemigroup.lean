module

public import MatrixBMDrift.GramSemigroup
public import MatrixBMDrift.ProjectedSemigroup
public import MatrixBMDrift.SpectralOrbit
public import MatrixBMDrift.UnitaryHaar

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace MatrixBMDrift

/-- Right multiplication by the adjoint of a unitary induces conjugation on
the Gram matrix. -/
theorem gram_mul_unitary_adjoint {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : CMatrix k n) : gram (A * (U.val)ᴴ) = spectralConjugate U (gram A) := by
  apply Subtype.ext
  simp only [gram, spectralConjugate, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem measurable_spectralConjugate_fixed {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Measurable (spectralConjugate U) := by
  have hc : Continuous (spectralConjugate U) := by
    apply Continuous.subtype_mk
    exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  exact hc.measurable

/-- Central Gram transitions commute with every fixed unitary conjugation. -/
theorem centralGramKernel_map_conjugate {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (U : Matrix.unitaryGroup (Fin n) ℂ) (X : PSDMatrix n) :
    (centralGramKernel hkn t X).map (spectralConjugate U) =
      centralGramKernel hkn t (spectralConjugate U X) := by
  obtain ⟨A, rfl⟩ : ∃ A : CMatrix k n, gram A = X :=
    ⟨gramSection hkn X, gram_gramSection hkn X⟩
  rw [← gram_mul_unitary_adjoint]
  let V := U⁻¹
  have hV : V.val = (U.val)ᴴ := rfl
  have hmap : (matrixGaussian k n t).map (fun Z => Z * V.val) = matrixGaussian k n t := by
    simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mul] using
      matrixGaussian_map_unitary t (1 : Matrix.unitaryGroup (Fin k) ℂ) V
  have hm (B : CMatrix k n) : Measurable (fun Z => gram (B + Z)) :=
    measurable_gram.comp (measurable_const.add measurable_id)
  have hZ : Measurable (fun Z : CMatrix k n => Z * V.val) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [centralGramKernel_apply, centralGramKernel_apply,
    Measure.map_map (measurable_spectralConjugate_fixed U) (hm A)]
  let f (Z : CMatrix k n) := gram (A * (U.val)ᴴ + Z)
  have hf : Measurable f := hm _
  calc
    _ = (matrixGaussian k n t).map (f ∘ fun Z => Z * V.val) := by
      congr 1
      funext Z
      change spectralConjugate U (gram (A + Z)) = gram (A * (U.val)ᴴ + Z * V.val)
      rw [hV, ← Matrix.add_mul, gram_mul_unitary_adjoint]
    _ = ((matrixGaussian k n t).map (fun Z => Z * V.val)).map f :=
      (Measure.map_map hf hZ).symm
    _ = _ := by rw [hmap]

/-- The projected central Gram transition depends only on the ordered
spectrum of the starting point. -/
theorem map_centralGramKernel_eq_of_spectrum_eq {k n : ℕ} (hkn : n ≤ k)
    (t : Time) {X Y : PSDMatrix n} (h : ascendingEigenvalues X = ascendingEigenvalues Y) :
    (centralGramKernel hkn t X).map ascendingEigenvalues =
      (centralGramKernel hkn t Y).map ascendingEigenvalues := by
  obtain ⟨U, hU⟩ := (ascendingEigenvalues_eq_iff_unitary_conjugate X Y).mp h
  rw [← hU, ← centralGramKernel_map_conjugate hkn t U X,
    Measure.map_map (measurable_ascendingEigenvalues n) (measurable_spectralConjugate_fixed U)]
  congr 1
  funext x
  exact (ascendingEigenvalues_spectralConjugate U x).symm

/-- The central spectral Markov semigroup on the full closed chamber,
including repeated eigenvalues and the zero spectrum. -/
noncomputable def centralSpectralSemigroup {k n : ℕ} (hkn : n ≤ k) :
    MarkovSemigroup (ClosedChamber n) :=
  (centralGramSemigroup hkn).project ascendingEigenvalues (measurable_ascendingEigenvalues n)
    spectralDiagonal (continuous_spectralDiagonal n).measurable
    ascendingEigenvalues_spectralDiagonal (fun t X =>
      map_centralGramKernel_eq_of_spectrum_eq hkn t
        (ascendingEigenvalues_spectralDiagonal (ascendingEigenvalues X)))

theorem centralSpectralSemigroup_kernel {k n : ℕ} (hkn : n ≤ k) (t : Time)
    (X : PSDMatrix n) :
    (centralSpectralSemigroup hkn).kernel t (ascendingEigenvalues X) =
      (centralGramKernel hkn t X).map ascendingEigenvalues := by
  exact MarkovSemigroup.project_kernel_apply _ _ _ _ _ _ _ _ _

end MatrixBMDrift
