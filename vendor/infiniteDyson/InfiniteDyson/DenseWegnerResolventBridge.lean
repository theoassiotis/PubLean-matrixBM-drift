module

public import InfiniteDyson.DenseWegnerResolventGaussian
public import InfiniteDyson.DenseWegnerResolventSpectrum

/-! The finite Hermitian spectral-hit bridge needed for Lemma 5.13.
The input is precisely an inverse one-vector tail, as in APS-S-S v4
Theorem 1. Neither a Gaussian matrix theorem nor a Dyson-law identity
is hidden in this deterministic/probabilistic implication. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix
namespace InfiniteDyson

/-- A spectral hit is detected with one universal positive probability
by an independent complex Gaussian probe. Eigenvectors are chosen only
pointwise, so no measurable eigenvector selection enters the proof. -/
theorem denseMatrixSpectralHit_probe_lower (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hDet : IsUnit A.det) {δ : ℝ} (hδ : 0 < δ)
    (hHit : denseMatrixSpectralHit A δ) :
    ENNReal.ofReal denseGaussianProbeProbability ≤
      denseComplexGaussianProbe n {g | δ⁻¹ ≤ ‖(A⁻¹).toEuclideanLin g‖} := by
  obtain ⟨j, hj⟩ := (denseMatrixSpectralHit_iff_eigenvalue A hA δ).mp hHit
  apply (denseComplexGaussianProbe_projection_lower n (hA.eigenvectorBasis.orthonormal.1 j)).trans
  apply measure_mono
  intro g hg
  exact hermitian_eigenvalue_inverse_probe A hA hDet j hδ hj hg

/-- The actual matrix spectral-hit estimate with exact linear dimension
normalization. The resolvent tail and almost sure invertibility are
explicit hypotheses. This theorem applies to deformed GUE once its
source Theorem 1 and determinant-null statement have been supplied. -/
theorem denseMatrixSpectralHit_probability_le_of_vector_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) (H : Ω → Matrix (Fin n) (Fin n) ℂ) (hH : Measurable H)
    (hHerm : ∀ᵐ ω ∂μ, (H ω).IsHermitian)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (H ω).det)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hTail : ∀ g : EuclideanSpace ℂ (Fin n),
      μ {ω | δ⁻¹ ≤ ‖((H ω)⁻¹).toEuclideanLin g‖} ≤
        ENNReal.ofReal (C * Real.sqrt (n : ℝ) * δ * ‖g‖)) :
    μ.real {ω | denseMatrixSpectralHit (H ω) δ} ≤
      C * (n : ℝ) * δ / denseGaussianProbeProbability := by
  have hPair : Measurable (fun p : Ω × EuclideanSpace ℂ (Fin n) => (H p.1, p.2)) :=
    (hH.comp measurable_fst).prodMk measurable_snd
  have hComp := (measurable_matrix_inverse_euclidean_action (n := Fin n)).comp hPair
  have hR : Measurable (fun p : Ω × EuclideanSpace ℂ (Fin n) =>
      ((H p.1)⁻¹).toEuclideanLin p.2) := by
    simpa only [Function.comp_def] using hComp
  apply spectral_hit_probability_of_probe_and_vector_tail
    ((measurableSet_denseMatrixSpectralHit δ).preimage hH)
    (R := fun ω g => ((H ω)⁻¹).toEuclideanLin g) hR
    denseGaussianProbeProbability_pos hC (by positivity) hδ
    (γ := denseComplexGaussianProbe n)
  · filter_upwards [hHerm, hDet] with ω hω hD
    exact denseMatrixSpectralHit_probe_lower n (H ω) hω hD hδ
  · exact hTail
  · exact integrable_norm_denseComplexGaussianProbe n
  · exact integral_norm_denseComplexGaussianProbe_le n


/-- Source-threshold formulation: the one-vector estimate is required
only for nonzero vectors and `τ ≥ 1`, exactly the nondegenerate content
of APS-S-S v4 Theorem 1. -/
theorem denseMatrixSpectralHit_probability_le_of_source_vector_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (H : Ω → Matrix (Fin n) (Fin n) ℂ) (hH : Measurable H)
    (hHerm : ∀ᵐ ω ∂μ, (H ω).IsHermitian)
    (hDet : ∀ᵐ ω ∂μ, IsUnit (H ω).det)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ)
    (hSource : ∀ g : EuclideanSpace ℂ (Fin n), g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
      μ {ω | τ * Real.sqrt (n : ℝ) * ‖g‖ ≤ ‖((H ω)⁻¹).toEuclideanLin g‖} ≤
        ENNReal.ofReal (C / τ)) :
    μ.real {ω | denseMatrixSpectralHit (H ω) δ} ≤
      C * (n : ℝ) * δ / denseGaussianProbeProbability := by
  apply denseMatrixSpectralHit_probability_le_of_vector_tail n H hH hHerm hDet
    (by linarith) hδ
  exact inverse_tail_all_thresholds_of_source
    (fun ω g => ((H ω)⁻¹).toEuclideanLin g) (by intro ω; simp)
    hC (by exact_mod_cast hn) hδ hSource

end InfiniteDyson
