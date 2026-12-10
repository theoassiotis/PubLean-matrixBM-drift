module

public import InfiniteDyson.DenseWegnerResolventGaussian
public import InfiniteDyson.DenseWegnerResolventScalarShift
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

/-! A literal product-Gaussian construction of normalized complex GUE.
Diagonal coordinates have variance `1/n`; each real/imaginary upper
coordinate has variance `1/(2*n)`. The unused lower-coordinate samples
are harmless independent factors. No Dyson eigenvalue law or inverse
tail estimate is inferred from this construction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal Matrix ComplexConjugate
namespace InfiniteDyson

abbrev DenseGUEOffCoordinates (n : ℕ) := (Fin n × Fin n) × Bool
abbrev DenseGUESample (n : ℕ) := (Fin n → ℝ) × (DenseGUEOffCoordinates n → ℝ)

def denseGUECoordinateLaw (n : ℕ) : Measure (DenseGUESample n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
    (Measure.pi fun _ : DenseGUEOffCoordinates n => gaussianReal 0 1)

instance denseGUECoordinateLaw_probability (n : ℕ) : IsProbabilityMeasure (denseGUECoordinateLaw n) := by
  unfold denseGUECoordinateLaw
  infer_instance

def denseGUEUpperEntry (n : ℕ) (q : DenseGUEOffCoordinates n → ℝ) (i j : Fin n) : ℂ :=
  ((q ((i,j),false) : ℂ) + Complex.I * (q ((i,j),true) : ℂ)) / (Real.sqrt (2 * (n : ℝ)) : ℂ)

def denseGUEMatrix (n : ℕ) (ω : DenseGUESample n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then ((ω.1 i / Real.sqrt (n : ℝ) : ℝ) : ℂ)
    else if i < j then denseGUEUpperEntry n ω.2 i j
    else star (denseGUEUpperEntry n ω.2 j i)

theorem denseGUEMatrix_hermitian (n : ℕ) (ω : DenseGUESample n) : (denseGUEMatrix n ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [denseGUEMatrix]
  · by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt_of_ge hlt.le
      simp [denseGUEMatrix, hij, Ne.symm hij, hlt, hnot]
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      simp [denseGUEMatrix, hij, Ne.symm hij, hlt, hgt]

theorem measurable_denseGUEMatrix (n : ℕ) : Measurable (denseGUEMatrix n) := by
  apply Measurable.of_eval_matrix
  intro i j
  unfold denseGUEMatrix denseGUEUpperEntry
  split_ifs <;> fun_prop

/-- Actual normalized complex-GUE matrix law as a measurable pushforward
of the displayed independent real standard Gaussian coordinates. -/
def denseGUELaw (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (denseGUECoordinateLaw n).map (denseGUEMatrix n)

instance denseGUELaw_probability (n : ℕ) : IsProbabilityMeasure (denseGUELaw n) := by
  unfold denseGUELaw
  apply (Measure.isProbabilityMeasure_map_iff (measurable_denseGUEMatrix n).aemeasurable).mpr
  infer_instance

theorem denseGUECoordinateLaw_map_diagonal (n : ℕ) (i : Fin n) :
    (denseGUECoordinateLaw n).map (fun ω => ω.1 i) = gaussianReal 0 1 := by
  exact ((measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).comp
    (measurePreserving_fst (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (ν := Measure.pi fun _ : DenseGUEOffCoordinates n => gaussianReal 0 1))).map_eq

theorem denseGUECoordinateLaw_map_off (n : ℕ) (i j : Fin n) (b : Bool) :
    (denseGUECoordinateLaw n).map (fun ω => ω.2 ((i,j),b)) = gaussianReal 0 1 := by
  exact ((measurePreserving_eval (fun _ : DenseGUEOffCoordinates n => gaussianReal 0 1) ((i,j),b)).comp
    (measurePreserving_snd (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (ν := Measure.pi fun _ : DenseGUEOffCoordinates n => gaussianReal 0 1))).map_eq

/-- Marginal variance parameter under division by a square root. -/
theorem gaussianReal_map_div_sqrt (x : ℝ) (hx : 0 ≤ x) :
    (gaussianReal 0 1).map (fun r => r / Real.sqrt x) = gaussianReal 0 (Real.toNNReal x)⁻¹ := by
  rw [gaussianReal_map_div_const]
  congr 1
  · simp
  · apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, NNReal.coe_inv, Real.coe_toNNReal _ hx]
    rw [Real.sq_sqrt hx, one_div]

/-- Exact diagonal normal law, hence real diagonal variance `1/n`. -/
theorem denseGUELaw_map_diagonal_re (n : ℕ) (i : Fin n) :
    (denseGUELaw n).map (fun A => (A i i).re) = gaussianReal 0 (n : ℝ≥0)⁻¹ := by
  rw [denseGUELaw, Measure.map_map (by fun_prop) (measurable_denseGUEMatrix n)]
  have hf : (fun A : Matrix (Fin n) (Fin n) ℂ => (A i i).re) ∘ denseGUEMatrix n =
      (fun r : ℝ => r / Real.sqrt (n : ℝ)) ∘ (fun ω : DenseGUESample n => ω.1 i) := by
    funext ω
    simp [denseGUEMatrix]
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), denseGUECoordinateLaw_map_diagonal]
  simpa using gaussianReal_map_div_sqrt (n : ℝ) (by positivity)


/-- Exact upper real normal law, with variance `1/(2*n)`. -/
theorem denseGUELaw_map_upper_re (n : ℕ) (i j : Fin n) (hij : i < j) :
    (denseGUELaw n).map (fun A => (A i j).re) = gaussianReal 0 (2 * (n : ℝ≥0))⁻¹ := by
  rw [denseGUELaw, Measure.map_map (by fun_prop) (measurable_denseGUEMatrix n)]
  have hf : (fun A : Matrix (Fin n) (Fin n) ℂ => (A i j).re) ∘ denseGUEMatrix n =
      (fun r : ℝ => r / Real.sqrt (2 * (n : ℝ))) ∘
        (fun ω : DenseGUESample n => ω.2 ((i,j),false)) := by
    funext ω
    simp only [Function.comp_apply, denseGUEMatrix, ite_eq_right (ne_of_lt hij), ite_eq_left hij, denseGUEUpperEntry]
    rw [Complex.div_ofReal_re]
    simp
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), denseGUECoordinateLaw_map_off]
  simpa [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
    gaussianReal_map_div_sqrt (2 * (n : ℝ)) (by positivity)

/-- Exact upper imaginary normal law, with variance `1/(2*n)`. -/
theorem denseGUELaw_map_upper_im (n : ℕ) (i j : Fin n) (hij : i < j) :
    (denseGUELaw n).map (fun A => (A i j).im) = gaussianReal 0 (2 * (n : ℝ≥0))⁻¹ := by
  rw [denseGUELaw, Measure.map_map (by fun_prop) (measurable_denseGUEMatrix n)]
  have hf : (fun A : Matrix (Fin n) (Fin n) ℂ => (A i j).im) ∘ denseGUEMatrix n =
      (fun r : ℝ => r / Real.sqrt (2 * (n : ℝ))) ∘
        (fun ω : DenseGUESample n => ω.2 ((i,j),true)) := by
    funext ω
    simp only [Function.comp_apply, denseGUEMatrix, ite_eq_right (ne_of_lt hij), ite_eq_left hij, denseGUEUpperEntry]
    rw [Complex.div_ofReal_im]
    simp
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), denseGUECoordinateLaw_map_off]
  simpa [Real.toNNReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
    gaussianReal_map_div_sqrt (2 * (n : ℝ)) (by positivity)

/-- All sampled matrices, and hence the pushforward law, are Hermitian. -/
theorem denseGUELaw_ae_hermitian (n : ℕ) : ∀ᵐ A ∂denseGUELaw n, A.IsHermitian := by
  apply ae_map_iff (measurable_denseGUEMatrix n).aemeasurable ?_ |>.mpr
  · exact Eventually.of_forall (denseGUEMatrix_hermitian n)
  · exact (isClosed_eq (by fun_prop : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => Aᴴ))
      continuous_id).measurableSet

end InfiniteDyson
