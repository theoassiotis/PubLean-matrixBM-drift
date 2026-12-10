module

public import MatrixBMDrift.MatrixGaussian
public import MatrixBMDrift.GramSection
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Positive rank at a fixed positive time

A real scalar perturbation of the leading square minor has only finitely
many singular values, by the nonzero characteristic polynomial. Tonelli
and equivalence of positive-variance Gaussian translations then give the
almost-sure full-column-rank assertion.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Matrix Set
open scoped NNReal ENNReal Matrix BigOperators ComplexOrder

namespace MatrixBMDrift
noncomputable section

private theorem finiteGaussian_add_equivalent {ι : Type*} [Fintype ι]
    (t : Time) (ht : t ≠ 0) (d : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 t)).map (fun x i => d i + x i) ≪
        Measure.pi (fun _ : ι => gaussianReal 0 t) ∧
      (Measure.pi (fun _ : ι => gaussianReal 0 t)) ≪
        (Measure.pi (fun _ : ι => gaussianReal 0 t)).map (fun x i => d i + x i) := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 t)
  let c : ι → ℝ := fun i => d i / (t : ℝ)
  let w : (ι → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (∏ i, Real.exp (c i * x i - c i ^ 2 * t / 2))
  have hid : HasLaw (id : (ι → ℝ) → ι → ℝ) μ μ :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have htr : μ.withDensity w = μ.map (fun x i => d i + x i) := by
    have h := map_gaussian_coordinate_drift_of_hasLaw (fun _ : ι => t) c
      (id : (ι → ℝ) → ι → ℝ) measurable_id
      hid id measurable_id
    have hc (i : ι) : c i * (t : ℝ) = d i :=
      div_mul_cancel₀ _ (by exact_mod_cast ht)
    simpa only [id_eq, Measure.map_id', hc, w] using h
  rw [← htr]
  refine ⟨withDensity_absolutelyContinuous μ w, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact (show Measurable w by unfold w; fun_prop).aemeasurable
  · exact Eventually.of_forall fun x =>
      (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i hi => Real.exp_pos _)).ne'

/-- At positive variance, deterministic translations of the matrix Gaussian
have exactly the same null sets. -/
theorem matrixGaussian_add_equivalent {k n : ℕ}
    (t : Time) (ht : t ≠ 0) (D : CMatrix k n) :
    (matrixGaussian k n t).map (fun Z => D + Z) ≪ matrixGaussian k n t ∧
      matrixGaussian k n t ≪ (matrixGaussian k n t).map (fun Z => D + Z) := by
  let μ := Measure.pi (fun _ : (Fin k × Fin n) × Bool => gaussianReal 0 t)
  let S : (((Fin k × Fin n) × Bool) → ℝ) → ((Fin k × Fin n) × Bool) → ℝ :=
    fun x i => realCoordinate D i + x i
  have hS : Measurable S := by unfold S; fun_prop
  have hadd : Measurable (fun Z : CMatrix k n => D + Z) :=
    (continuous_const.add continuous_id).measurable
  have hcoord : (μ.map S).map complexCoordinates =
      (matrixGaussian k n t).map (fun Z => D + Z) := by
    rw [Measure.map_map measurable_complexCoordinates hS,
      matrixGaussian, Measure.map_map hadd
        measurable_complexCoordinates]
    congr 1
  have h := finiteGaussian_add_equivalent t ht (realCoordinate D)
  constructor
  · have hh := h.1.map (@measurable_complexCoordinates k n)
    rw [hcoord] at hh
    exact hh
  · have hh := h.2.map (@measurable_complexCoordinates k n)
    rw [hcoord] at hh
    exact hh

/-- The leading square minor, with no choice of row permutations. -/
def leadingMinor {k n : ℕ} (hkn : n ≤ k) (A : CMatrix k n) : CMatrix n n :=
  A.submatrix (Fin.castLE hkn) id

/-- Along the identity direction, a square matrix has only finitely many
real scalar shifts with zero determinant. -/
theorem finite_real_singular_shifts {n : ℕ} (A : CMatrix n n) :
    Set.Finite {z : ℝ | (A + (z : ℂ) • (1 : CMatrix n n)).det = 0} := by
  have hp : (-A).charpoly ≠ 0 := (-A).charpoly_monic.ne_zero
  have hfin := (Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn
  convert hfin using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Polynomial.IsRoot, Matrix.eval_charpoly]
  simp only [sub_neg_eq_add, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply, add_comm]

@[fun_prop]
theorem continuous_leadingMinor {k n : ℕ} (hkn : n ≤ k) :
    Continuous (leadingMinor hkn) := by
  unfold leadingMinor
  fun_prop

theorem leadingMinor_add_rowInclusion {k n : ℕ} (hkn : n ≤ k)
    (A : CMatrix k n) (z : ℂ) :
    leadingMinor hkn (A + z • rowInclusion hkn) =
      leadingMinor hkn A + z • (1 : CMatrix n n) := by
  ext i j
  simp [leadingMinor, rowInclusion, Matrix.submatrix_apply, Matrix.one_apply]

/-- A nonsingular leading square minor forces strict positivity of the Gram
matrix, even though the rectangular matrix need not be square. -/
theorem posDef_gram_of_leadingMinor_det_ne_zero {k n : ℕ}
    (hkn : n ≤ k) {A : CMatrix k n} (hA : (leadingMinor hkn A).det ≠ 0) :
    (gram A).val.PosDef := by
  have hminor : Function.Injective (leadingMinor hkn A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    apply hminor
    ext i
    simpa only [leadingMinor, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq] using congrFun hxy (Fin.castLE hkn i)
  apply (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_mulVec_injective.mpr
  intro x y hxy
  apply hinj
  have hzero : (Aᴴ * A) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hAzero := (Matrix.conjTranspose_mul_self_mulVec_eq_zero A (x - y)).mp hzero
  rw [Matrix.mulVec_sub] at hAzero
  exact sub_eq_zero.mp hAzero

/-- A positive-variance matrix Gaussian has a nonsingular leading square
minor almost surely. The proof averages over one scalar identity shift. -/
theorem matrixGaussian_ae_leadingMinor_det_ne_zero {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) :
    ∀ᵐ A ∂matrixGaussian k n t, (leadingMinor hkn A).det ≠ 0 := by
  let η : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass η := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hall : ∀ᵐ A ∂matrixGaussian k n t,
      ∀ᵐ (z : ℝ) ∂η, (leadingMinor hkn (A + (z : ℂ) • rowInclusion hkn)).det ≠ 0 := by
    apply Eventually.of_forall
    intro A
    have hz := (finite_real_singular_shifts (leadingMinor hkn A)).countable.ae_notMem η
    simpa only [leadingMinor_add_rowInclusion, Set.mem_ofPred_eq] using hz
  have hmeas : MeasurableSet {p : CMatrix k n × ℝ |
      (leadingMinor hkn (p.1 + (p.2 : ℂ) • rowInclusion hkn)).det ≠ 0} := by
    apply isOpen_ne.preimage ?_ |>.measurableSet
    exact ((continuous_leadingMinor hkn).comp
      (continuous_fst.add ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const))).matrix_det
  obtain ⟨z, hz⟩ := ((ae_ae_comm hmeas).mp hall).exists
  let D : CMatrix k n := (z : ℂ) • rowInclusion hkn
  have hp : MeasurableSet {A : CMatrix k n | (leadingMinor hkn A).det ≠ 0} :=
    ((continuous_leadingMinor hkn).matrix_det.isOpen_preimage _ isOpen_ne).measurableSet
  have hm : Measurable (fun A : CMatrix k n => D + A) :=
    (continuous_const.add continuous_id).measurable
  have hgood : ∀ᵐ A ∂(matrixGaussian k n t).map (fun A => D + A),
      (leadingMinor hkn A).det ≠ 0 := by
    apply (ae_map_iff hm.aemeasurable hp).mpr
    simpa only [D, add_comm] using hz
  exact (matrixGaussian_add_equivalent t ht.ne' D).2.ae_le hgood

/-- The centered Gaussian Gram matrix is strictly positive definite at each
fixed positive time, whenever the number of rows is at least the columns. -/
theorem matrixGaussian_ae_gram_posDef {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) :
    ∀ᵐ A ∂matrixGaussian k n t, (gram A).val.PosDef := by
  filter_upwards [matrixGaussian_ae_leadingMinor_det_ne_zero hkn t ht] with A hA
  exact posDef_gram_of_leadingMinor_det_ne_zero hkn hA


/-- Strict Gram positivity is unchanged by an arbitrary fixed deterministic
translation of a positive-variance Gaussian matrix. -/
theorem matrixGaussian_ae_gram_add_posDef {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) (D : CMatrix k n) :
    ∀ᵐ A ∂matrixGaussian k n t, (gram (A + D)).val.PosDef := by
  have hgood := (matrixGaussian_add_equivalent t ht.ne' D).1.ae_le
    (matrixGaussian_ae_gram_posDef hkn t ht)
  have hm : Measurable (fun A : CMatrix k n => D + A) :=
    (continuous_const.add continuous_id).measurable
  have h := ae_of_ae_map hm.aemeasurable hgood
  simpa only [add_comm] using h



theorem IsComplexMatrixBrownian.driftedGram_posDef_ae
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (driftedGram B M t ω).val.PosDef := by
  change ∀ᵐ ω ∂P, (gram (B t ω + (t : ℝ) • M)).val.PosDef
  have hLaw := h.hasLaw_eval t
  apply ae_of_ae_map (p := fun A : CMatrix k n =>
    (gram (A + (t : ℝ) • M)).val.PosDef) hLaw.aemeasurable
  rw [hLaw.map_eq]
  exact matrixGaussian_ae_gram_add_posDef hkn t ht ((t : ℝ) • M)


end
end MatrixBMDrift
