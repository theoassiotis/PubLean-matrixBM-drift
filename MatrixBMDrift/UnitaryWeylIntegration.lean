module
public import MatrixBMDrift.UnitaryWeylDensity
public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorDensity

/-! # Unitary Weyl integration by checked Cayley transport -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators ENNReal
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

instance scalarCayleyMeasure_isProbabilityMeasure : IsProbabilityMeasure scalarCayleyMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurePreserving_scalarCayley.measurable.aemeasurable).mp
    (measurePreserving_scalarCayley.map_eq.symm ▸ inferInstance)

lemma measurePreserving_torusCayley (n : ℕ) :
    MeasurePreserving (fun x : Fin n → ℝ => fun i => scalarCayleyUnitary (x i))
      (Measure.pi (fun _ => scalarCayleyMeasure)) (torusHaar n) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_scalarCayley)

lemma continuous_diagonalUnitary (n : ℕ) : Continuous (diagonalUnitaryHom n) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j => by
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact continuous_subtype_val.comp (continuous_apply i)
    · simpa [diagonalUnitaryHom, Matrix.diagonal_apply, hij] using
        (continuous_const : Continuous (fun _ : Fin n → unitary ℂ => (0 : ℂ)))

lemma continuous_torusVandermondeSq (n : ℕ) : Continuous (@torusVandermondeSq n) := by
  unfold torusVandermondeSq
  exact Complex.continuous_normSq.comp (Continuous.matrix_det
    (continuous_matrix fun i j => (continuous_subtype_val.comp (continuous_apply i)).pow _))

lemma lintegral_torusHaar_cayley (n : ℕ)
    (F : (Fin n → unitary ℂ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂torusHaar n) =
      ∫⁻ x : Fin n → ℝ, (∏ i, ENNReal.ofReal (scalarCayleyDensity (x i))) *
        F (fun i => scalarCayleyUnitary (x i)) := by
  rw [← (measurePreserving_torusCayley n).map_eq,
    lintegral_map hF (measurePreserving_torusCayley n).measurable]
  change (∫⁻ x, F (fun i => scalarCayleyUnitary (x i))
    ∂Measure.pi (fun _ : Fin n => volume.withDensity
      (fun x => ENNReal.ofReal (scalarCayleyDensity x)))) = _
  rw [InterlacingDiffusions.pi_withDensity_scalar volume _
    (fun _ => continuous_scalarCayleyDensity.measurable.ennreal_ofReal)]
  simpa only [Function.comp_def, Pi.mul_apply, MeasureTheory.volume_pi] using
    (lintegral_withDensity_eq_lintegral_mul _
    (Finset.measurable_prod _ (fun i _ =>
      continuous_scalarCayleyDensity.measurable.ennreal_ofReal.comp (measurable_pi_apply i)))
    (hF.comp (measurePreserving_torusCayley n).measurable))

lemma diagonalUnitary_cayley {n : ℕ} (x : Fin n → ℝ) :
    diagonalUnitaryHom n (fun i => scalarCayleyUnitary (x i)) =
      hermitianCayley (hermitianDiagonal x) := by
  apply Subtype.ext
  exact (hermitianCayleyMatrix_diagonal x).symm

/-- Unitary Weyl integration with a positive explicit scalar factor. The
normalization to reciprocal factorial follows from torus monomial orthogonality. -/
theorem lintegral_eq_torus_unnormalized (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ≥0∞) (hf : Measurable f)
    (hclass : IsClassFunction f) :
    (∫⁻ U, f U ∂unitaryHaar n) =
      ENNReal.ofReal (cauchyWeylAngularConstant n * cayleyWeylFactor n) *
        ∫⁻ z, ENNReal.ofReal (torusVandermondeSq z) * f (diagonalUnitaryHom n z)
          ∂torusHaar n := by
  rw [lintegral_torusHaar_cayley n
    (fun z => ENNReal.ofReal (torusVandermondeSq z) * f (diagonalUnitaryHom n z))
    ((continuous_torusVandermondeSq n).measurable.ennreal_ofReal.mul
      (hf.comp (continuous_diagonalUnitary n).measurable)),
    lintegral_eq_cayley_spectral n f hf hclass]
  rw [ENNReal.ofReal_mul (cauchyWeylAngularConstant_pos n).le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  rw [diagonalUnitary_cayley]
  have hD := cayley_spectralDensity_factorization x
  have hsc (i : Fin n) : 0 ≤ scalarCayleyDensity (x i) :=
    (hermitianCauchyBaseDensity_pos _ _).le
  have hp : (∏ i, ENNReal.ofReal (scalarCayleyDensity (x i))) =
      ENNReal.ofReal (∏ i, scalarCayleyDensity (x i)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun i _ => hsc i)).symm
  rw [hp]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (eigenvalueVandermonde x))]
  have hV : 0 ≤ torusVandermondeSq (fun i => scalarCayleyUnitary (x i)) :=
    Complex.normSq_nonneg _
  rw [hD, ENNReal.ofReal_mul
    (mul_nonneg (cayleyWeylFactor_pos n).le hV),
    ENNReal.ofReal_mul (cayleyWeylFactor_pos n).le]
  ac_rfl

end MatrixBMDrift.UnitaryWeyl
