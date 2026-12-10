module

public import InfiniteDyson.DenseWegnerResolvent
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Maps.Proper.Basic

/-! Spectral-hit measurability without any measurable eigenvector or
ordered-eigenvalue selection, using a compact real spectral parameter. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Matrix
namespace InfiniteDyson

/-- The actual matrix has spectrum in the closed interval of radius δ
about zero, expressed by its determinant rather than a chosen labeling. -/
def denseMatrixSpectralHit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (δ : ℝ) : Prop :=
  ∃ ell : ℝ, |ell| ≤ δ ∧ (((ell : ℂ) • (1 : Matrix n n ℂ)) - A).det = 0

theorem isClosed_denseMatrixSpectralHit {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ) :
    IsClosed {A : Matrix n n ℂ | denseMatrixSpectralHit A δ} := by
  let : CompactSpace (Icc (-δ) δ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (Matrix n n ℂ × Icc (-δ) δ) :=
    {z | (((z.2.1 : ℂ) • (1 : Matrix n n ℂ)) - z.1).det = 0}
  have hCont : Continuous (fun z : Matrix n n ℂ × Icc (-δ) δ =>
      (((z.2.1 : ℂ) • (1 : Matrix n n ℂ)) - z.1).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hS : IsClosed S := isClosed_eq hCont continuous_const
  have hProj := isClosedMap_fst_of_compactSpace S hS
  have heq : Prod.fst '' S = {A : Matrix n n ℂ | denseMatrixSpectralHit A δ} := by
    ext A
    constructor
    · rintro ⟨⟨B, ell⟩, hB, rfl⟩
      exact ⟨ell.1, abs_le.mpr ell.2, hB⟩
    · rintro ⟨ell, hell, hdet⟩
      exact ⟨(A, ⟨ell, abs_le.mp hell⟩), hdet, rfl⟩
  rwa [heq] at hProj

theorem measurableSet_denseMatrixSpectralHit {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ) :
    MeasurableSet {A : Matrix n n ℂ | denseMatrixSpectralHit A δ} :=
  (isClosed_denseMatrixSpectralHit δ).measurableSet

/-- A Hermitian matrix's determinant hit is exactly a hit by one of
the eigenvalues in the checked spectral theorem. -/
theorem denseMatrixSpectralHit_iff_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (δ : ℝ) :
    denseMatrixSpectralHit A δ ↔ ∃ j : n, |hA.eigenvalues j| ≤ δ := by
  have hSpec (ell : ℝ) :
      ((((ell : ℂ) • (1 : Matrix n n ℂ)) - A).det = 0) ↔ ell ∈ spectrum ℝ A := by
    rw [← spectrum.preimage_algebraMap ℂ]
    change _ ↔ (ell : ℂ) ∈ spectrum ℂ A
    simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
  unfold denseMatrixSpectralHit
  simp_rw [hSpec, hA.spectrum_real_eq_range_eigenvalues, mem_range]
  constructor
  · rintro ⟨ell, hell, j, rfl⟩
    exact ⟨j, hell⟩
  · rintro ⟨j, hj⟩
    exact ⟨hA.eigenvalues j, hj, j, rfl⟩

/-- The total finite matrix inverse is Borel measurable, including its
zero value on the singular determinant set. -/
theorem measurable_matrix_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun A : Matrix n n ℂ => A⁻¹) := by
  have heq (A : Matrix n n ℂ) : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp_rw [heq]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable


/-- Matrix action on Euclidean vectors is jointly continuous. -/
theorem continuous_matrix_euclidean_action {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun p : Matrix n n ℂ × EuclideanSpace ℂ n => p.1.toEuclideanLin p.2) := by
  change Continuous (fun p : Matrix n n ℂ × EuclideanSpace ℂ n =>
    WithLp.toLp 2 (p.1 *ᵥ WithLp.ofLp p.2))
  fun_prop

/-- The actual inverse action is jointly measurable. -/
theorem measurable_matrix_inverse_euclidean_action {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun p : Matrix n n ℂ × EuclideanSpace ℂ n => (p.1⁻¹).toEuclideanLin p.2) := by
  change Measurable (fun p : Matrix n n ℂ × EuclideanSpace ℂ n =>
    WithLp.toLp 2 ((p.1⁻¹) *ᵥ WithLp.ofLp p.2))
  apply (WithLp.measurable_toLp 2 (n → ℂ)).comp
  apply Measurable.of_eval
  intro i
  simp only [Matrix.mulVec_apply_eq_sum]
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_matrix_nonsing_inv.comp measurable_fst).eval_matrix (i := i) (j := j)).mul
    (((WithLp.measurable_ofLp 2 (n → ℂ)).comp measurable_snd).eval)

end InfiniteDyson
