module

public import MatrixBMDrift.MatrixStatements
public import MatrixBMDrift.GaussianTilt
import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace MatrixBMDrift

instance matrix_measurableAdd₂ (k n : ℕ) : MeasurableAdd₂ (CMatrix k n) :=
  ⟨Measurable.of_eval_matrix _ fun _i _j =>
    (Matrix.measurable_apply.comp measurable_fst).add
      (Matrix.measurable_apply.comp measurable_snd)⟩

instance matrix_measurableSub₂ (k n : ℕ) : MeasurableSub₂ (CMatrix k n) :=
  ⟨Measurable.of_eval_matrix _ fun _i _j =>
    (Matrix.measurable_apply.comp measurable_fst).sub
      (Matrix.measurable_apply.comp measurable_snd)⟩

@[simp] theorem complexCoordinates_realCoordinate {k n : ℕ} (A : CMatrix k n) :
    complexCoordinates (realCoordinate A) = A := by
  ext i j
  simp [complexCoordinates, realCoordinate]

@[simp] theorem realCoordinate_complexCoordinates {k n : ℕ}
    (x : (Fin k × Fin n) × Bool → ℝ) (a : (Fin k × Fin n) × Bool) :
    realCoordinate (complexCoordinates x) a = x a := by
  obtain ⟨⟨i, j⟩, b⟩ := a
  cases b <;> rfl

@[simp] theorem complexCoordinates_add {k n : ℕ}
    (x y : (Fin k × Fin n) × Bool → ℝ) :
    complexCoordinates (x + y) = complexCoordinates x + complexCoordinates y := by
  apply Matrix.ext
  intro i j
  exact Complex.ext rfl rfl

@[simp] theorem complexCoordinates_sub {k n : ℕ}
    (x y : (Fin k × Fin n) × Bool → ℝ) :
    complexCoordinates (x - y) = complexCoordinates x - complexCoordinates y := by
  apply Matrix.ext
  intro i j
  exact Complex.ext rfl rfl

@[simp] theorem complexCoordinates_zero {k n : ℕ} :
    (@complexCoordinates k n) 0 = 0 := by
  apply Matrix.ext
  intro i j
  exact Complex.ext rfl rfl

@[fun_prop] theorem measurable_complexCoordinates {k n : ℕ} :
    Measurable (@complexCoordinates k n) := by
  unfold complexCoordinates
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hRe : Measurable (fun x : (Fin k × Fin n) × Bool → ℝ => x ((i, j), false)) :=
    measurable_pi_apply ((i, j), false)
  have hIm : Measurable (fun x : (Fin k × Fin n) × Bool → ℝ => x ((i, j), true)) :=
    measurable_pi_apply ((i, j), true)
  have hre := Complex.continuous_ofReal.measurable.comp hRe
  have him := Complex.continuous_ofReal.measurable.comp hIm
  convert hre.add (him.mul_const Complex.I) using 1
  funext x
  exact (Complex.re_add_im ⟨x ((i, j), false), x ((i, j), true)⟩).symm

@[fun_prop] theorem measurable_realCoordinate {k n : ℕ} (a : (Fin k × Fin n) × Bool) :
    Measurable (fun A : CMatrix k n => realCoordinate A a) := by
  obtain ⟨⟨i, j⟩, b⟩ := a
  cases b <;> unfold realCoordinate <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Complex.continuous_re.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))
  · exact Complex.continuous_im.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))

instance matrixGaussian_isProbabilityMeasure (k n : ℕ) (t : Time) :
    IsProbabilityMeasure (matrixGaussian k n t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_complexCoordinates.aemeasurable).mpr
    inferInstance

@[simp] theorem matrixGaussian_zero (k n : ℕ) : matrixGaussian k n 0 = Measure.dirac 0 := by
  have hπ : (Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 0)) =
      Measure.dirac 0 := by
    rw [← Measure.infinitePi_eq_pi, gaussianReal_zero_var]
    exact Measure.infinitePi_dirac (fun _ : (Fin k × Fin n) × Bool => (0 : ℝ))
  rw [matrixGaussian, hπ, Measure.map_dirac' measurable_complexCoordinates,
    complexCoordinates_zero]

theorem sum_realCoordinate_mul {k n : ℕ} (M A : CMatrix k n) :
    (∑ i, realCoordinate M i * realCoordinate A i) = ((Mᴴ * A).trace).re := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, realCoordinate,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem sum_realCoordinate_sq {k n : ℕ} (M : CMatrix k n) :
    (∑ i, realCoordinate M i ^ 2) = driftEnergy M := by
  simp only [sq, sum_realCoordinate_mul, ← ofReal_driftEnergy, Complex.ofReal_re]

private theorem complexCoordinates_shift {k n : ℕ} (A M : CMatrix k n) (t : ℝ) :
    complexCoordinates (fun i => realCoordinate A i + realCoordinate M i * t) = A + t • M := by
  refine Matrix.ext fun i j => Complex.ext ?_ ?_
  · simp only [complexCoordinates, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.add_re, Complex.smul_re, realCoordinate, Bool.false_eq_true, ↓reduceIte]
    exact congrArg ((A i j).re + ·) (mul_comm _ _)
  · simp only [complexCoordinates, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.add_im, Complex.smul_im, realCoordinate, ↓reduceIte]
    exact congrArg ((A i j).im + ·) (mul_comm _ _)

/-- Every matrix coordinate has the variance convention of the paper. -/
theorem IsComplexMatrixBrownian.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {P : Measure Ω} {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (t : Time) : HasLaw (B t) (matrixGaussian k n t) P := by
  have hind := h.2.2.2.comp (fun _ (path : Time → ℝ) => path t)
    (fun _ => measurable_pi_apply t)
  have hlaw := hind.hasLaw_pi fun i => (h.2.2.1 i).toIsPreBrownianReal.hasLaw_eval t
  have hg : HasLaw (@complexCoordinates k n) (matrixGaussian k n t)
      (Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t)) :=
    ⟨measurable_complexCoordinates.aemeasurable, rfl⟩
  have hc := hg.comp hlaw
  change HasLaw (fun ω => complexCoordinates (realCoordinate (B t ω))) _ _ at hc
  simpa only [complexCoordinates_realCoordinate] using hc

/-- The actual Brownian matrix starts at zero almost surely. -/
theorem IsComplexMatrixBrownian.eval_zero_ae_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have h0 : ∀ᵐ ω ∂P, ∀ i, realCoordinate (B 0 ω) i = 0 := by
    rw [ae_all_iff]
    exact fun i => (h.2.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with ω hω
  rw [← complexCoordinates_realCoordinate (B 0 ω), show realCoordinate (B 0 ω) = 0 from funext hω]
  ext i j
  rfl

/-- The drift leaves the Gram initial state equal to the zero matrix. -/
theorem IsComplexMatrixBrownian.driftedGram_zero_ae
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (M : CMatrix k n) :
    ∀ᵐ ω ∂P, (driftedGram B M 0 ω).val = 0 := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
  simp [driftedGram, gram, hω]

/-- The constant matrix-drift likelihood on the whole restriction to [0,T].
The exponent uses the real trace pairing and the complex Frobenius energy. -/
theorem IsComplexMatrixBrownian.map_path_drift
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (M : CMatrix k n) (T : Time) :
    (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (((Mᴴ * B T ω).trace).re - driftEnergy M * (T : ℝ) / 2)))).map
      (fun ω (s : Set.Iic T) => B s ω) =
        P.map (fun ω (s : Set.Iic T) => B s ω + (s.val : ℝ) • M) := by
  have hreal := map_independentBrownian_path_drift_fintype
    (fun i t ω => realCoordinate (B t ω) i)
    (fun i => (h.2.2.1 i).toIsPreBrownianReal)
    (fun i t => (measurable_realCoordinate i).comp (h.2.1 t)) h.2.2.2 T
    (realCoordinate M)
  simp only [sum_realCoordinate_mul, sum_realCoordinate_sq] at hreal
  let toMatrix : (Set.Iic T → ((Fin k × Fin n) × Bool) → ℝ) →
      Set.Iic T → CMatrix k n := fun w s => complexCoordinates (w s)
  have hmatrix : Measurable toMatrix := Measurable.of_eval fun s =>
    measurable_complexCoordinates.comp (measurable_pi_apply s)
  have hc : Measurable (fun ω (s : Set.Iic T) i => realCoordinate (B s ω) i) :=
    Measurable.of_eval fun s => Measurable.of_eval fun i =>
      (measurable_realCoordinate i).comp (h.2.1 s)
  have hshifted : Measurable (fun ω (s : Set.Iic T) i =>
      realCoordinate (B s ω) i + realCoordinate M i * (s.val : ℝ)) :=
    Measurable.of_eval fun s => Measurable.of_eval fun i =>
      ((measurable_realCoordinate i).comp (h.2.1 s)).add_const _
  have hmap := congrArg (fun μ => μ.map toMatrix) hreal
  rw [Measure.map_map hmatrix hc, Measure.map_map hmatrix hshifted] at hmap
  simpa only [Function.comp_def, toMatrix, complexCoordinates_realCoordinate,
    complexCoordinates_shift] using hmap

end MatrixBMDrift
