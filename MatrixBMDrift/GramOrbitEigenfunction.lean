module

public import MatrixBMDrift.GramOrbitWeight
public import MatrixBMDrift.UnitaryGaussian
public import MatrixBMDrift.GramSemigroup

/-!
# Gaussian eigenrelation of the actual orbital weight

The proof uses the normalized finite Gaussian tilt, Tonelli's theorem, and
unitary invariance of the centered matrix Gaussian. It includes zero time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped BigOperators NNReal ENNReal Matrix

namespace MatrixBMDrift
noncomputable section

private theorem measurable_exp_trace {k n : ℕ} (M : CMatrix k n) :
    Measurable (fun Z : CMatrix k n => ENNReal.ofReal (Real.exp ((Mᴴ * Z).trace).re)) := by
  have hp : Measurable (fun Z : CMatrix k n =>
      ∑ i, realCoordinate M i * realCoordinate Z i) := by fun_prop
  simpa only [sum_realCoordinate_mul] using hp.exp.ennreal_ofReal

/-- The unnormalized finite Gaussian exponential moment, obtained from the
normalized coordinatewise likelihood rather than an integrability premise. -/
theorem lintegral_finiteGaussian_exp_sum {ι : Type*} [Fintype ι]
    (t : ℝ≥0) (c : ι → ℝ) :
    (∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i, c i * y i))
      ∂Measure.pi (fun _ : ι => gaussianReal 0 t)) =
      ENNReal.ofReal (Real.exp ((∑ i, c i ^ 2) * (t : ℝ) / 2)) := by
  let E : ℝ := (∑ i, c i ^ 2) * (t : ℝ) / 2
  have hn := congrArg (fun μ : Measure (ι → ℝ) => μ Set.univ)
    (finite_gaussian_coordinate_drift_withDensity (fun _ => t) c)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at hn
  have he (y : ι → ℝ) :
      (∏ i, Real.exp (c i * y i - c i ^ 2 * t / 2)) =
        Real.exp ((∑ i, c i * y i) - E) := by
    rw [finite_gaussian_coordinate_drift_product]
    congr 1
    simp only [Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_div, ← Finset.sum_mul]
    rfl
  simp_rw [he] at hn
  have hf (y : ι → ℝ) : Real.exp (∑ i, c i * y i) =
      Real.exp E * Real.exp ((∑ i, c i * y i) - E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hf, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), hn, mul_one]

/-- The matrix-Gaussian exponential moment in the paper's trace pairing and
Brownian normalization. The degenerate Gaussian at time zero is included. -/
theorem lintegral_matrixGaussian_exp_trace {k n : ℕ} (M : CMatrix k n) (t : Time) :
    (∫⁻ Z, ENNReal.ofReal (Real.exp ((Mᴴ * Z).trace).re)
      ∂matrixGaussian k n t) =
      ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2)) := by
  rw [matrixGaussian, lintegral_map (measurable_exp_trace M) measurable_complexCoordinates]
  have hp (y : ((Fin k × Fin n) × Bool) → ℝ) :
      ((Mᴴ * complexCoordinates y).trace).re =
        ∑ i, realCoordinate M i * y i := by
    rw [← sum_realCoordinate_mul]
    simp only [realCoordinate_complexCoordinates]
  simp_rw [hp]
  simpa only [sum_realCoordinate_sq] using lintegral_finiteGaussian_exp_sum t (realCoordinate M)

/-- Unitary invariance transports the Gaussian exponential moment without
altering its drift energy. -/
theorem lintegral_matrixGaussian_exp_trace_unitary {k n : ℕ}
    (M : CMatrix k n) (t : Time) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    (∫⁻ Z, ENNReal.ofReal (Real.exp ((Mᴴ * (U.val * Z)).trace).re)
      ∂matrixGaussian k n t) =
      ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2)) := by
  have hU : Measurable (fun Z : CMatrix k n => U.val * Z) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hf := measurable_exp_trace M
  have hmap : (matrixGaussian k n t).map (fun Z => U.val * Z) = matrixGaussian k n t := by
    simpa using matrixGaussian_map_unitary t U (1 : Matrix.unitaryGroup (Fin n) ℂ)
  rw [← lintegral_map hf hU, hmap, lintegral_matrixGaussian_exp_trace]

/-- The actual Haar orbit weight is an exponential eigenfunction of
independent centered matrix-Gaussian translation followed by the Gram map. -/
theorem lintegral_matrixGaussian_gramOrbitWeight {k n : ℕ}
    (hkn : n ≤ k) (M A : CMatrix k n) (t : Time) :
    (∫⁻ Z, ENNReal.ofReal (gramOrbitWeight hkn M (gram (A + Z)))
      ∂matrixGaussian k n t) =
      ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2) *
        gramOrbitWeight hkn M (gram A)) := by
  let f : CMatrix k n → Matrix.unitaryGroup (Fin k) ℂ → ℝ≥0∞ := fun Z U =>
    ENNReal.ofReal (unitaryOrbitExponential M (A + Z) U)
  have hfm : Measurable (Function.uncurry f) := by
    have hc : Continuous (fun p : CMatrix k n × Matrix.unitaryGroup (Fin k) ℂ =>
        p.2.val * (A + p.1)) :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul (continuous_const.add continuous_fst)
    exact (measurable_exp_trace M).comp hc.measurable
  have hf (U : Matrix.unitaryGroup (Fin k) ℂ) (Z : CMatrix k n) :
      f Z U = ENNReal.ofReal (unitaryOrbitExponential M A U) *
        ENNReal.ofReal (Real.exp ((Mᴴ * (U.val * Z)).trace).re) := by
    unfold f unitaryOrbitExponential
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    _ = ∫⁻ Z, ∫⁻ U, f Z U ∂unitaryHaar k ∂matrixGaussian k n t := by
      simp only [gramOrbitWeight_gram, ofReal_unitaryOrbitWeight]
      rfl
    _ = ∫⁻ U, ∫⁻ Z, f Z U ∂matrixGaussian k n t ∂unitaryHaar k :=
      lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ U, ENNReal.ofReal (unitaryOrbitExponential M A U) *
        ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2)) ∂unitaryHaar k := by
      apply lintegral_congr
      intro U
      simp_rw [hf]
      have hz : Measurable (fun Z : CMatrix k n =>
          ENNReal.ofReal (Real.exp ((Mᴴ * (U.val * Z)).trace).re)) :=
        (measurable_exp_trace M).comp
          (continuous_const.matrix_mul continuous_id).measurable
      rw [lintegral_const_mul _ hz,
        lintegral_matrixGaussian_exp_trace_unitary]
    _ = ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2)) *
        ENNReal.ofReal (unitaryOrbitWeight M A) := by
      have hu : Measurable (fun U : Matrix.unitaryGroup (Fin k) ℂ =>
          ENNReal.ofReal (unitaryOrbitExponential M A U)) :=
        (ENNReal.continuous_ofReal.comp (continuous_unitaryOrbitExponential M A)).measurable
      rw [lintegral_mul_const _ hu,
        ← ofReal_unitaryOrbitWeight, mul_comm]
    _ = _ := by
      rw [gramOrbitWeight_gram, ENNReal.ofReal_mul (Real.exp_nonneg _)]


/-- The actual orbital weight is a positive exponential eigenfunction of
the constructed central Gram transition kernel. -/
theorem lintegral_centralGramKernel_gramOrbitWeight {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (X : PSDMatrix n) :
    (∫⁻ Y, ENNReal.ofReal (gramOrbitWeight hkn M Y)
      ∂centralGramKernel hkn t X) =
      ENNReal.ofReal (Real.exp (driftEnergy M * (t : ℝ) / 2) * gramOrbitWeight hkn M X) := by
  have hK : centralGramKernel hkn t X =
      (matrixGaussian k n t).map (fun Z => gram (gramSection hkn X + Z)) := by
    calc
      _ = centralGramKernel hkn t (gram (gramSection hkn X)) := by rw [gram_gramSection]
      _ = _ := centralGramKernel_apply hkn t (gramSection hkn X)
  have hg : Measurable (fun Z : CMatrix k n => gram (gramSection hkn X + Z)) :=
    measurable_gram.comp (continuous_const.add continuous_id).measurable
  have hw : Measurable (fun Y : PSDMatrix n => ENNReal.ofReal (gramOrbitWeight hkn M Y)) :=
    (measurable_gramOrbitWeight hkn M).ennreal_ofReal
  rw [hK, lintegral_map hw hg,
    lintegral_matrixGaussian_gramOrbitWeight, gram_gramSection]

end
end MatrixBMDrift
