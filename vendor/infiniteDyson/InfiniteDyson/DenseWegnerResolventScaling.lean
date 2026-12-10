module

public import InfiniteDyson.DenseWegnerResolventBridge

/-! Exact scalar normalization of the spectral-hit event. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix
namespace InfiniteDyson

/-- Scaling an actual matrix scales its spectral-hit radius by precisely
the same factor. This identity does not presuppose Hermitian symmetry. -/
theorem denseMatrixSpectralHit_pos_smul_iff
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    {r δ : ℝ} (hr : 0 < r) :
    denseMatrixSpectralHit ((r : ℂ) • A) δ ↔ denseMatrixSpectralHit A (δ / r) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmat (ell : ℝ) :
      ((ell : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • A) =
        (r : ℂ) • (((ell / r : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A) := by
    rw [smul_sub, smul_smul]
    congr 2
    push_cast
    field_simp
  have hdet (ell : ℝ) :
      (((ell : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • A).det = 0) ↔
        ((((ell / r : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A).det = 0) := by
    rw [hmat, Matrix.det_smul]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hrC))
  constructor
  · rintro ⟨ell, hell, he⟩
    refine ⟨ell / r, ?_, (hdet ell).mp he⟩
    rw [abs_div, abs_of_pos hr]
    exact (div_le_div_iff_of_pos_right hr).mpr hell
  · rintro ⟨ell, hell, he⟩
    refine ⟨r * ell, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hr]
      simpa only [mul_comm] using (le_div_iff₀ hr).mp hell
    · apply (hdet (r * ell)).mpr
      simpa only [mul_div_cancel_left₀ ell hr.ne'] using he


/-- The physical Brownian normalization `sqrt(n*t)` changes the source
`n*δ` estimate to exactly `sqrt(n/t)*δ`. The probabilistic input is still
the displayed one-vector estimate for the normalized matrix `H`. -/
theorem denseMatrixSpectralHit_brownian_probability_le_of_source_vector_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (H : Ω → Matrix (Fin n) (Fin n) ℂ) (hH : Measurable H)
    (hHerm : ∀ᵐ ω ∂μ, (H ω).IsHermitian)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (H ω).det)
    {C t δ : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (hδ : 0 < δ)
    (hSource : ∀ g : EuclideanSpace ℂ (Fin n), g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
      μ {ω | τ * Real.sqrt (n : ℝ) * ‖g‖ ≤ ‖((H ω)⁻¹).toEuclideanLin g‖} ≤
        ENNReal.ofReal (C / τ)) :
    μ.real {ω | denseMatrixSpectralHit ((Real.sqrt ((n : ℝ) * t) : ℂ) • H ω) δ} ≤
      C * Real.sqrt ((n : ℝ) / t) * δ / denseGaussianProbeProbability := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt ((n : ℝ) * t) := Real.sqrt_pos.mpr (mul_pos hnR ht)
  have hEvent : {ω | denseMatrixSpectralHit ((Real.sqrt ((n : ℝ) * t) : ℂ) • H ω) δ} =
      {ω | denseMatrixSpectralHit (H ω) (δ / Real.sqrt ((n : ℝ) * t))} := by
    ext ω
    exact denseMatrixSpectralHit_pos_smul_iff (H ω) hs
  rw [hEvent]
  have hBound := denseMatrixSpectralHit_probability_le_of_source_vector_tail n hn H hH
    hHerm hDet hC (div_pos hδ hs) hSource
  have hfactor : (n : ℝ) / Real.sqrt ((n : ℝ) * t) = Real.sqrt ((n : ℝ) / t) := by
    rw [Real.sqrt_mul hnR.le, Real.sqrt_div hnR.le]
    have hns : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnR)
    have hts : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    field_simp
    exact (Real.sq_sqrt hnR.le).symm
  calc
    _ ≤ C * (n : ℝ) * (δ / Real.sqrt ((n : ℝ) * t)) / denseGaussianProbeProbability := hBound
    _ = C * ((n : ℝ) / Real.sqrt ((n : ℝ) * t)) * δ / denseGaussianProbeProbability := by ring
    _ = _ := by rw [hfactor]


/-- The same Brownian-normalized bound as an actual event measure, in
the form directly used by interval-hit-to-count estimates. -/
theorem denseMatrixSpectralHit_brownian_measure_le_of_source_vector_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (H : Ω → Matrix (Fin n) (Fin n) ℂ) (hH : Measurable H)
    (hHerm : ∀ᵐ ω ∂μ, (H ω).IsHermitian)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (H ω).det)
    {C t δ : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (hδ : 0 < δ)
    (hSource : ∀ g : EuclideanSpace ℂ (Fin n), g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
      μ {ω | τ * Real.sqrt (n : ℝ) * ‖g‖ ≤ ‖((H ω)⁻¹).toEuclideanLin g‖} ≤
        ENNReal.ofReal (C / τ)) :
    μ {ω | denseMatrixSpectralHit ((Real.sqrt ((n : ℝ) * t) : ℂ) • H ω) δ} ≤
      ENNReal.ofReal (C * Real.sqrt ((n : ℝ) / t) * δ / denseGaussianProbeProbability) := by
  calc
    _ = ENNReal.ofReal (μ.real {ω | denseMatrixSpectralHit
        ((Real.sqrt ((n : ℝ) * t) : ℂ) • H ω) δ}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (denseMatrixSpectralHit_brownian_probability_le_of_source_vector_tail
        n hn H hH hHerm hDet hC ht hδ hSource)


/-- Literal closed-interval hit by the actual characteristic polynomial. -/
def denseMatrixIntervalHit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a b : ℝ) : Prop :=
  ∃ ell : ℝ, ell ∈ Icc a b ∧ (((ell : ℂ) • (1 : Matrix n n ℂ)) - A).det = 0

/-- Translation of a closed spectral interval is exact, including both
endpoints. No eigenvalue labeling is involved. -/
theorem denseMatrixIntervalHit_center_iff
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (E δ : ℝ) :
    denseMatrixIntervalHit A (E - δ) (E + δ) ↔
      denseMatrixSpectralHit (A - (E : ℂ) • (1 : Matrix n n ℂ)) δ := by
  have hmat (ell : ℝ) :
      (((ell - E : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        (A - (E : ℂ) • (1 : Matrix n n ℂ))) =
        (ell : ℂ) • (1 : Matrix n n ℂ) - A := by
    simp only [Complex.ofReal_sub, sub_smul]
    abel
  constructor
  · rintro ⟨ell, hell, he⟩
    refine ⟨ell - E, abs_le.mpr ⟨by linarith [hell.1], by linarith [hell.2]⟩, ?_⟩
    rwa [hmat]
  · rintro ⟨ell, hell, he⟩
    refine ⟨ell + E, ⟨by linarith [(abs_le.mp hell).1], by linarith [(abs_le.mp hell).2]⟩, ?_⟩
    have hm := hmat (ell + E)
    simp only [add_sub_cancel_right] at hm
    rwa [← hm]

end InfiniteDyson
