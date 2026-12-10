module

public import InfiniteDyson.DenseWegnerGUE
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthogonal rotation of the diagonal Gaussian coordinates, placing
the scalar trace direction first. The exact law preservation is proved
from Mathlib's basis-independent standard Gaussian measure. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal Matrix ComplexConjugate
namespace InfiniteDyson

def denseGUETraceUnit (k : ℕ) : EuclideanSpace ℝ (Fin (k+1)) :=
  WithLp.toLp 2 (fun _ => (Real.sqrt ((k+1 : ℕ) : ℝ))⁻¹)

theorem norm_denseGUETraceUnit (k : ℕ) : ‖denseGUETraceUnit k‖ = 1 := by
  have hs : 0 < Real.sqrt ((k+1 : ℕ) : ℝ) := by positivity
  have hn : (0 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by positivity
  have hsq : ‖denseGUETraceUnit k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [denseGUETraceUnit, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [inv_pow, Real.sq_sqrt hn]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (denseGUETraceUnit k)]

def denseGUETraceRotation (k : ℕ) :
    EuclideanSpace ℝ (Fin (k+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k+1)) :=
  (ℝ ∙ ((EuclideanSpace.basisFun (Fin (k+1)) ℝ) 0 - denseGUETraceUnit k))ᗮ.reflection

theorem denseGUETraceRotation_zero_basis (k : ℕ) :
    denseGUETraceRotation k ((EuclideanSpace.basisFun (Fin (k+1)) ℝ) 0) = denseGUETraceUnit k := by
  apply Submodule.reflection_sub
  simp only [(EuclideanSpace.basisFun (Fin (k+1)) ℝ).orthonormal.1 0, norm_denseGUETraceUnit]

def denseGUETraceRotateCoordinates (k : ℕ) (d : Fin (k+1) → ℝ) : Fin (k+1) → ℝ :=
  WithLp.ofLp (denseGUETraceRotation k (WithLp.toLp 2 d))

theorem measurable_denseGUETraceRotateCoordinates (k : ℕ) :
    Measurable (denseGUETraceRotateCoordinates k) := by
  unfold denseGUETraceRotateCoordinates
  fun_prop

theorem stdGaussian_map_ofLp_real (ι : Type*) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map WithLp.ofLp =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map id (Measure.pi fun _ : ι => gaussianReal 0 1) = _
  exact Measure.map_id

/-- Rotating diagonal coordinates preserves their full independent
standard normal joint law, not just their individual variances. -/
theorem denseGUETraceRotateCoordinates_preserves_law (k : ℕ) :
    (Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1).map (denseGUETraceRotateCoordinates k) =
      Measure.pi (fun _ : Fin (k+1) => gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1
  calc
    _ = (((μ.map (WithLp.toLp 2)).map (denseGUETraceRotation k)).map WithLp.ofLp) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin (k+1)))).map WithLp.ofLp) := by
      rw [map_pi_eq_stdGaussian, stdGaussian_map]
    _ = _ := stdGaussian_map_ofLp_real _


/-- Splitting off the first unrotated Gaussian coordinate adds exactly
`r/sqrt(n)` to every rotated diagonal coordinate. -/
theorem denseGUETraceRotateCoordinates_cases (k : ℕ) (d : Fin k → ℝ) (r : ℝ) (i : Fin (k+1)) :
    denseGUETraceRotateCoordinates k (Fin.cases r d) i =
      denseGUETraceRotateCoordinates k (Fin.cases 0 d) i +
        r / Real.sqrt ((k+1 : ℕ) : ℝ) := by
  have hv : (WithLp.toLp 2 (Fin.cases r d) : EuclideanSpace ℝ (Fin (k+1))) =
      WithLp.toLp 2 (Fin.cases 0 d) + r • (EuclideanSpace.basisFun (Fin (k+1)) ℝ) 0 := by
    apply PiLp.ext
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply]
  have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (k+1)) => v i)
    (show denseGUETraceRotation k (WithLp.toLp 2 (Fin.cases r d)) =
      denseGUETraceRotation k (WithLp.toLp 2 (Fin.cases 0 d)) + r • denseGUETraceUnit k by
        rw [hv, map_add, map_smul, denseGUETraceRotation_zero_basis])
  simpa only [denseGUETraceRotateCoordinates, denseGUETraceUnit, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv] using hh

abbrev DenseGUETraceBaseSample (k : ℕ) := (Fin k → ℝ) × (DenseGUEOffCoordinates (k+1) → ℝ)

def denseGUETraceBaseLaw (k : ℕ) : Measure (DenseGUETraceBaseSample k) :=
  (Measure.pi fun _ : Fin k => gaussianReal 0 1).prod
    (Measure.pi fun _ : DenseGUEOffCoordinates (k+1) => gaussianReal 0 1)

instance denseGUETraceBaseLaw_probability (k : ℕ) : IsProbabilityMeasure (denseGUETraceBaseLaw k) := by
  unfold denseGUETraceBaseLaw
  infer_instance

def denseGUETraceBaseMatrix (k : ℕ) (ω : DenseGUETraceBaseSample k) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  denseGUEMatrix (k+1) (denseGUETraceRotateCoordinates k (Fin.cases 0 ω.1), ω.2)

def denseGUETraceMatrix (k : ℕ) (p : DenseGUETraceBaseSample k × ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  denseGUEMatrix (k+1) (denseGUETraceRotateCoordinates k (Fin.cases p.2 p.1.1), p.1.2)

theorem measurable_denseGUETraceBaseMatrix (k : ℕ) : Measurable (denseGUETraceBaseMatrix k) := by
  apply (measurable_denseGUEMatrix (k+1)).comp
  apply Measurable.prodMk ?_ measurable_snd
  apply (measurable_denseGUETraceRotateCoordinates k).comp
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · exact measurable_fst.eval

theorem denseGUETraceBaseMatrix_hermitian (k : ℕ) (ω : DenseGUETraceBaseSample k) :
    (denseGUETraceBaseMatrix k ω).IsHermitian := denseGUEMatrix_hermitian _ _

/-- The independent first Gaussian coordinate becomes the scalar trace
component `r/n` times the identity in normalized complex GUE. -/
theorem denseGUETraceMatrix_eq_base_add_scalar (k : ℕ) (p : DenseGUETraceBaseSample k × ℝ) :
    denseGUETraceMatrix k p = denseGUETraceBaseMatrix k p.1 +
      ((p.2 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [denseGUETraceMatrix, denseGUETraceBaseMatrix, denseGUEMatrix, ite_eq_left,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [denseGUETraceRotateCoordinates_cases]
    push_cast
    have hn : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hs : Real.sqrt ((k+1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
    norm_cast
    field_simp
    nlinarith only [congrArg (fun x : ℝ => p.2 * x) (Real.sq_sqrt hn.le)]
  · simp only [denseGUETraceMatrix, denseGUETraceBaseMatrix, denseGUEMatrix,
      ite_eq_right hij, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
      smul_eq_mul, mul_zero, add_zero]


/-- Reassembling the first independent coordinate gives the exact
product diagonal Gaussian law. -/
theorem measurePreserving_gaussian_fin_cases (k : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin k → ℝ) => Fin.cases p.1 p.2)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin k => gaussianReal 0 1))
      (Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1) := by
  have h := MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => gaussianReal 0 1) 0)
  change MeasurePreserving (fun p : ℝ × (Fin k → ℝ) => @Fin.insertNth k (fun _ : Fin (k+1) => ℝ) 0 p.1 p.2) _ _ at h
  convert h using 1
  funext p i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The explicit independent trace decomposition has precisely the
original normalized complex-GUE matrix law. -/
theorem denseGUETraceMatrix_map_eq (k : ℕ) :
    ((denseGUETraceBaseLaw k).prod (gaussianReal 0 1)).map (denseGUETraceMatrix k) =
      denseGUELaw (k+1) := by
  let μd := Measure.pi fun _ : Fin k => gaussianReal 0 1
  let μq := Measure.pi fun _ : DenseGUEOffCoordinates (k+1) => gaussianReal 0 1
  let μn := Measure.pi fun _ : Fin (k+1) => gaussianReal 0 1
  have hSwap : MeasurePreserving Prod.swap ((μd.prod μq).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (μd.prod μq)) := Measure.measurePreserving_swap
  have hAssoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (gaussianReal 0 1) μd μq)
  have hRot : MeasurePreserving (denseGUETraceRotateCoordinates k) μn μn :=
    ⟨measurable_denseGUETraceRotateCoordinates k, denseGUETraceRotateCoordinates_preserves_law k⟩
  have hCoords := ((hRot.comp (measurePreserving_gaussian_fin_cases k)).prod
    (MeasurePreserving.id μq)).comp (hAssoc.comp hSwap)
  have hLaw : ((denseGUETraceBaseLaw k).prod (gaussianReal 0 1)).map
      (fun p : DenseGUETraceBaseSample k × ℝ =>
        (denseGUETraceRotateCoordinates k (Fin.cases p.2 p.1.1), p.1.2)) = denseGUECoordinateLaw (k+1) := by
    convert hCoords.map_eq using 1 <;> rfl
  have hMeas : Measurable (fun p : DenseGUETraceBaseSample k × ℝ =>
      (denseGUETraceRotateCoordinates k (Fin.cases p.2 p.1.1), p.1.2)) := hCoords.measurable
  calc
    _ = (((denseGUETraceBaseLaw k).prod (gaussianReal 0 1)).map
        (fun p : DenseGUETraceBaseSample k × ℝ =>
          (denseGUETraceRotateCoordinates k (Fin.cases p.2 p.1.1), p.1.2))).map (denseGUEMatrix (k+1)) := by
      rw [Measure.map_map (measurable_denseGUEMatrix (k+1)) hMeas]
      rfl
    _ = _ := by rw [hLaw]; rfl


/-- The base component in the independent scalar decomposition is
literally traceless. -/
theorem denseGUETraceBaseMatrix_trace_eq_zero (k : ℕ) (ω : DenseGUETraceBaseSample k) :
    Matrix.trace (denseGUETraceBaseMatrix k ω) = 0 := by
  have hInner : inner ℝ (denseGUETraceUnit k)
      (denseGUETraceRotation k (WithLp.toLp 2 (Fin.cases 0 ω.1))) = 0 := by
    rw [← denseGUETraceRotation_zero_basis, (denseGUETraceRotation k).inner_map_map]
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  have hSum : (∑ i : Fin (k+1), denseGUETraceRotateCoordinates k (Fin.cases 0 ω.1) i) *
      (Real.sqrt ((k+1 : ℕ) : ℝ))⁻¹ = 0 := by
    simpa only [PiLp.inner_apply, denseGUETraceUnit, denseGUETraceRotateCoordinates,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul] using hInner
  have hs : (Real.sqrt ((k+1 : ℕ) : ℝ))⁻¹ ≠ 0 := by positivity
  have hZero : (∑ i : Fin (k+1), denseGUETraceRotateCoordinates k (Fin.cases 0 ω.1) i) = 0 :=
    (mul_eq_zero.mp hSum).resolve_right hs
  simp only [Matrix.trace, Matrix.diag, denseGUETraceBaseMatrix, denseGUEMatrix, ite_eq_left]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, hZero, zero_div, Complex.ofReal_zero]


/-- Literal independence of the trace-free base and the scalar Gaussian
coordinate in the proved trace decomposition. -/
theorem denseGUETraceBase_indep_scalar (k : ℕ) :
    IndepFun (fun p : DenseGUETraceBaseSample k × ℝ => denseGUETraceBaseMatrix k p.1)
      (fun p => p.2) ((denseGUETraceBaseLaw k).prod (gaussianReal 0 1)) :=
  indepFun_prod (measurable_denseGUETraceBaseMatrix k) measurable_id

/-- The independent real Gaussian coordinate is exactly the matrix trace. -/
theorem denseGUETraceMatrix_trace (k : ℕ) (p : DenseGUETraceBaseSample k × ℝ) :
    Matrix.trace (denseGUETraceMatrix k p) = (p.2 : ℂ) := by
  rw [denseGUETraceMatrix_eq_base_add_scalar, Matrix.trace_add,
    denseGUETraceBaseMatrix_trace_eq_zero, zero_add, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

end InfiniteDyson
