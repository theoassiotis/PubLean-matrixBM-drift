module

public import MatrixBMDrift.CentralSpectralTranslationWeylIntegration
public import MatrixBMDrift.CentralSpectralTranslationWishart

/-!
# The receiving ascending-spectrum Weyl consumer

The extracted entry-normalized Hermitian Weyl theorem is transported to the
paper's increasing row convention. This file does not assume a Weyl formula.
The Gaussian Gram-density identification remains a separate input.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

def reverseSpectralRow {n : ℕ} (x : Row n) : Row n := fun i => x i.rev

@[simp] theorem reverseSpectralRow_reverse {n : ℕ} (x : Row n) :
    reverseSpectralRow (reverseSpectralRow x) = x := by
  funext i
  simp [reverseSpectralRow]

@[fun_prop] theorem measurable_reverseSpectralRow (n : ℕ) :
    Measurable (@reverseSpectralRow n) := by unfold reverseSpectralRow; fun_prop

def reverseSpectralRowEquiv (n : ℕ) : Row n ≃ᵐ Row n :=
  { toEquiv := ⟨reverseSpectralRow, reverseSpectralRow,
      reverseSpectralRow_reverse, reverseSpectralRow_reverse⟩
    measurable_toFun := measurable_reverseSpectralRow n
    measurable_invFun := measurable_reverseSpectralRow n }

@[simp] theorem reverseSpectralRowEquiv_apply {n : ℕ} (x : Row n) :
    reverseSpectralRowEquiv n x = reverseSpectralRow x := rfl

theorem measurePreserving_reverseSpectralRow (n : ℕ) :
    MeasurePreserving (@reverseSpectralRow n) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm using 1
  funext x i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ)
    Fin.revPerm x i.rev
  simpa only [Fin.revPerm_apply, Fin.rev_rev, reverseSpectralRow] using h.symm

theorem strictAnti_iff_strictMono_reverse {n : ℕ} (x : Row n) :
    StrictAnti x ↔ StrictMono (reverseSpectralRow x) := by
  constructor
  · intro hx i j hij
    exact hx (Fin.rev_lt_rev.mpr hij)
  · intro hx i j hij
    simpa only [reverseSpectralRow, Fin.rev_rev] using hx (Fin.rev_lt_rev.mpr hij)

theorem abs_det_vandermonde_reverse {n : ℕ} (x : Row n) :
    |(Matrix.vandermonde (reverseSpectralRow x)).det| = |(Matrix.vandermonde x).det| := by
  change |((Matrix.vandermonde x).submatrix Fin.revPerm (Equiv.refl (Fin n))).det| = _
  exact Matrix.abs_det_submatrix_equiv_equiv _ _ _



def ascendingHermitianSpectrum {n : ℕ} (A : OV.MatrixModel.Hermitian n) : Row n :=
  reverseSpectralRow (OV.MatrixModel.eigenvalues A).x

@[fun_prop] theorem measurable_ascendingHermitianSpectrum (n : ℕ) :
    Measurable (@ascendingHermitianSpectrum n) :=
  (measurable_reverseSpectralRow n).comp
    (OV.Tuple.measurable_x.comp (OV.MatrixModel.measurable_eigenvalues n))

def psdToHermitian {n : ℕ} (X : PSDMatrix n) : OV.MatrixModel.Hermitian n :=
  ⟨X.val, X.property.1⟩

@[fun_prop] theorem measurable_psdToHermitian (n : ℕ) :
    Measurable (@psdToHermitian n) := by
  exact measurable_subtype_coe.subtype_mk

@[simp] theorem ascendingHermitianSpectrum_psd {n : ℕ} (X : PSDMatrix n) :
    ascendingHermitianSpectrum (psdToHermitian X) = (ascendingEigenvalues X).val := rfl

private theorem measurableSet_strictMono_row (n : ℕ) :
    MeasurableSet {x : Row n | StrictMono x} := by
  change MeasurableSet {x : Row n | ∀ i j, i < j → x i < x j}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem measurable_vandermondeSquared_row (n : ℕ) :
    Measurable (fun x : Row n => ENNReal.ofReal ((Matrix.vandermonde x).det ^ 2)) := by
  convert (OV.Orbital.measurable_vandermondeNN n).pow_const 2 using 1
  funext x
  simp only [OV.Orbital.vandermondeNN, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The exact Weyl pushforward in the receiving increasing convention and the
existing real-coordinate row Lebesgue measure. -/
theorem hermitianLebesgue_map_ascendingHermitianSpectrum (n : ℕ) :
    (OV.MatrixModel.hermitianLebesgue n).map ascendingHermitianSpectrum =
      OV.MatrixModel.weylConstant n •
        ((volume : Measure (Row n)).restrict {x | StrictMono x}).withDensity
          (fun x => ENNReal.ofReal ((Matrix.vandermonde x).det ^ 2)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let w : Row n → ℝ≥0∞ := fun x => ENNReal.ofReal |(Matrix.vandermonde x).det| ^ 2
  have hwm : Measurable w :=
    (OV.Orbital.measurable_vandermondeNN n).pow_const 2
  have hrev (x : Row n) : w (reverseSpectralRow x) = w x := by
    dsimp only [w]
    rw [abs_det_vandermonde_reverse]
  have hI : (∫⁻ x in {x : Row n | StrictAnti x}, w x * f (reverseSpectralRow x)) =
      ∫⁻ y in {y : Row n | StrictMono y}, w y * f y := by
    rw [← lintegral_indicator (OV.Orbital.measurableSet_strictAnti n),
      ← lintegral_indicator (measurableSet_strictMono_row n)]
    have he (x : Row n) :
        ({x : Row n | StrictAnti x}).indicator
          (fun x => w x * f (reverseSpectralRow x)) x =
        ({y : Row n | StrictMono y}).indicator (fun y => w y * f y) (reverseSpectralRow x) := by
      by_cases hx : StrictAnti x
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
          ((strictAnti_iff_strictMono_reverse x).mp hx), hrev]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
          (mt (strictAnti_iff_strictMono_reverse x).mpr hx)]
    simp_rw [he]
    exact (measurePreserving_reverseSpectralRow n).lintegral_comp_emb
      (reverseSpectralRowEquiv n).measurableEmbedding _
  rw [lintegral_map hf (measurable_ascendingHermitianSpectrum n)]
  change (∫⁻ A, (fun x : Row n => f (reverseSpectralRow x))
    (OV.MatrixModel.eigenvalues A).x ∂OV.MatrixModel.hermitianLebesgue n) = _
  have hfR : Measurable (fun x : Row n => f (reverseSpectralRow x)) :=
    hf.comp (measurable_reverseSpectralRow n)
  rw [OV.MatrixModel.lintegral_hermitianLebesgue_spectrum n _ hfR]
  change OV.MatrixModel.weylConstant n *
    (∫⁻ x in {x : Row n | StrictAnti x}, w x * f (reverseSpectralRow x)) = _
  rw [hI, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_vandermondeSquared_row n) hf]
  congr 1
  apply setLIntegral_congr_fun (measurableSet_strictMono_row n)
  intro x _
  simp only [w, Pi.mul_apply, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The weighted spectral-Lebesgue consumer used after the Gaussian Gram
matrix density has been calculated. All reference measures and the Weyl
constant are the actual entry and row Lebesgue measures. -/
theorem weighted_hermitianLebesgue_map_ascendingHermitianSpectrum {n : ℕ}
    (w : Row n → ℝ≥0∞) (hw : Measurable w) :
    ((OV.MatrixModel.hermitianLebesgue n).withDensity
      (fun A => w (ascendingHermitianSpectrum A))).map ascendingHermitianSpectrum =
      OV.MatrixModel.weylConstant n •
        ((volume : Measure (Row n)).restrict {x | StrictMono x}).withDensity
          (fun x => ENNReal.ofReal ((Matrix.vandermonde x).det ^ 2) * w x) := by
  rw [map_withDensity_comp _ _ (measurable_ascendingHermitianSpectrum n) w hw,
    hermitianLebesgue_map_ascendingHermitianSpectrum, withDensity_smul_measure,
    ← withDensity_mul _ (measurable_vandermondeSquared_row n) hw]
  rfl

/-- A literal density for the Gaussian Gram matrix passes through the proved
Weyl formula to its actual increasing spectral law. The matrix-density
premise is explicit; no spectral-density or Weyl premise is hidden in it. -/
theorem matrixGaussian_spectrum_eq_of_gram_matrix_density {k n : ℕ}
    (t : Time) (w : Row n → ℝ≥0∞) (hw : Measurable w)
    (hmatrix : (matrixGaussian k n t).map (fun Z => psdToHermitian (gram Z)) =
      (OV.MatrixModel.hermitianLebesgue n).withDensity
        (fun A => w (ascendingHermitianSpectrum A))) :
    (matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val) =
      OV.MatrixModel.weylConstant n •
        ((volume : Measure (Row n)).restrict {x | StrictMono x}).withDensity
          (fun x => ENNReal.ofReal ((Matrix.vandermonde x).det ^ 2) * w x) := by
  have h := congrArg (fun μ : Measure (OV.MatrixModel.Hermitian n) =>
    μ.map ascendingHermitianSpectrum) hmatrix
  have hm : Measurable (fun Z : CMatrix k n => psdToHermitian (gram Z)) :=
    (measurable_psdToHermitian n).comp measurable_gram
  rw [Measure.map_map (measurable_ascendingHermitianSpectrum n) hm,
    weighted_hermitianLebesgue_map_ascendingHermitianSpectrum w hw] at h
  simpa only [Function.comp_def, ascendingHermitianSpectrum_psd] using h

end
end MatrixBMDrift
