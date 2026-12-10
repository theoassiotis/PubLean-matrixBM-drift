module

public import InfiniteDyson.DenseWegnerResolventSpectrum
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! A scalar-conditioning lemma for the still-explicit invertibility
input. It applies once an actual matrix law has been represented using
an independent atomless real scalar diagonal shift. This module asserts
no such Gaussian decomposition or matrix-to-Dyson representation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix NNReal
namespace InfiniteDyson

/-- A fixed Hermitian matrix plus an atomless real scalar diagonal
shift is invertible almost surely, at every fixed real energy. -/
theorem ae_isUnit_det_hermitian_scalar_shift
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (ν : Measure ℝ) [NullSingletonClass ν] (E : ℝ) :
    ∀ᵐ r ∂ν, IsUnit (A + ((r - E : ℝ) : ℂ) • 1).det := by
  have hbad : ν (Set.range (fun j : n => E - hA.eigenvalues j)) = 0 :=
    (Set.finite_range _).measure_zero ν
  have hae : ∀ᵐ r ∂ν, r ∉ Set.range (fun j : n => E - hA.eigenvalues j) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hbad
  filter_upwards [hae] with r hr
  rw [isUnit_iff_ne_zero]
  intro hzero
  have hmat : ((E - r : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A =
      -(A + ((r - E : ℝ) : ℂ) • 1) := by
    simp only [Complex.ofReal_sub, sub_smul]
    abel
  have hzero' : ((((E - r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) - A).det = 0 := by
    rw [hmat, Matrix.det_neg, hzero, mul_zero]
  have hSpec : E - r ∈ spectrum ℝ A := by
    rw [← spectrum.preimage_algebraMap ℂ]
    change ((E - r : ℝ) : ℂ) ∈ spectrum ℂ A
    simpa [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
      Algebra.algebraMap_eq_smul_one] using hzero'
  rw [hA.spectrum_real_eq_range_eigenvalues] at hSpec
  obtain ⟨j, hj⟩ := hSpec
  apply hr
  exact ⟨j, by linarith⟩


/-- Independent atomless scalar conditioning discharges determinant
invertibility for a measurable Hermitian base matrix. A concrete GUE
representation must separately establish this product-law decomposition. -/
theorem ae_isUnit_det_random_hermitian_scalar_shift
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) (ν : Measure ℝ) [SFinite μ] [SFinite ν] [NullSingletonClass ν]
    (B : Ω → Matrix n n ℂ) (hB : Measurable B)
    (hHerm : ∀ᵐ ω ∂μ, (B ω).IsHermitian) (E : ℝ) :
    ∀ᵐ p ∂μ.prod ν, IsUnit (B p.1 + ((p.2 - E : ℝ) : ℂ) • 1).det := by
  have hMat : Measurable (fun p : Ω × ℝ => B p.1 + ((p.2 - E : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by
    apply Measurable.of_eval_matrix
    intro i j
    change Measurable (fun p : Ω × ℝ => B p.1 i j + ((p.2 - E : ℝ) : ℂ) * (1 : Matrix n n ℂ) i j)
    exact ((hB.comp measurable_fst).eval_matrix).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_snd.sub measurable_const)).mul measurable_const)
  have hDet := continuous_id.matrix_det.measurable.comp hMat
  have hEvent : MeasurableSet {p : Ω × ℝ | IsUnit (B p.1 + ((p.2 - E : ℝ) : ℂ) • 1).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun hDet measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae hEvent).mpr
  filter_upwards [hHerm] with ω hω
  exact ae_isUnit_det_hermitian_scalar_shift (B ω) hω ν E


/-- In particular an independent nondegenerate real Gaussian scalar
shift gives the required almost-sure invertibility at every fixed energy. -/
theorem ae_isUnit_det_random_hermitian_gaussian_scalar_shift
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) [SFinite μ]
    (B : Ω → Matrix n n ℂ) (hB : Measurable B)
    (hHerm : ∀ᵐ ω ∂μ, (B ω).IsHermitian)
    (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (E : ℝ) :
    ∀ᵐ p ∂μ.prod (gaussianReal m v),
      IsUnit (B p.1 + ((p.2 - E : ℝ) : ℂ) • 1).det := by
  let : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  exact ae_isUnit_det_random_hermitian_scalar_shift μ (gaussianReal m v) B hB hHerm E

end InfiniteDyson
