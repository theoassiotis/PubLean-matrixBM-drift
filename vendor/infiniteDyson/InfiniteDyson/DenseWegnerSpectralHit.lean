module

public import InfiniteDyson.DenseWegnerSpectralMeasConfiguration
public import InfiniteDyson.DenseWegnerResolventScaling

/-! Exact native spectral interval-hit events for arbitrary Hermitian
matrices, including dimension zero and intervals with either sign of radius. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace InfiniteDyson
noncomputable section

/-- A nonzero native spectral count is exactly an eigenvalue in the
specified measurable set, with no simplicity or nonempty-size assumption. -/
theorem denseWegnerSpectralConfiguration_mass_ne_zero_iff
    {N : ℕ} (H : CauchyMoments.HermitianMatrix N) {A : Set ℝ} (hA : MeasurableSet A) :
    (denseWegnerSpectralConfiguration H).mass A ≠ 0 ↔
      ∃ i : Fin N, H.isHermitian.eigenvalues i ∈ A := by
  classical
  rw [denseWegnerSpectralConfiguration_mass,Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ hA,Set.indicator_apply,Finset.sum_eq_zero_iff]

/-- The unshifted determinant interval predicate is the exact finite
Hermitian eigenvalue interval predicate. -/
theorem denseMatrixIntervalHit_iff_eigenvalue
    {N : ℕ} (H : CauchyMoments.HermitianMatrix N) (a b : ℝ) :
    denseMatrixIntervalHit (H : Matrix (Fin N) (Fin N) ℂ) a b ↔
      ∃ i : Fin N, H.isHermitian.eigenvalues i ∈ Icc a b := by
  have hSpec (ell : ℝ) :
      ((((ell : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) - H).det = 0) ↔
        ell ∈ spectrum ℝ (H : Matrix (Fin N) (Fin N) ℂ) := by
    rw [← spectrum.preimage_algebraMap ℂ]
    change _ ↔ (ell : ℂ) ∈ spectrum ℂ (H : Matrix (Fin N) (Fin N) ℂ)
    simp [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Algebra.algebraMap_eq_smul_one]
  unfold denseMatrixIntervalHit
  simp_rw [hSpec,H.isHermitian.spectrum_real_eq_range_eigenvalues,mem_range]
  constructor
  · rintro ⟨ell,hell,i,rfl⟩
    exact ⟨i,hell⟩
  · rintro ⟨i,hi⟩
    exact ⟨H.isHermitian.eigenvalues i,hi,i,rfl⟩

/-- Exact centered hit equivalence on the actual native finite spectral
configuration. Both closed endpoints and the size-zero case are retained. -/
theorem denseWegnerSpectralConfiguration_interval_hit_iff
    {N : ℕ} (H : CauchyMoments.HermitianMatrix N) (E δ : ℝ) :
    (denseWegnerSpectralConfiguration H).mass (Icc (E-δ) (E+δ)) ≠ 0 ↔
      denseMatrixSpectralHit ((H : Matrix (Fin N) (Fin N) ℂ)-(E:ℂ) • 1) δ := by
  rw [denseWegnerSpectralConfiguration_mass_ne_zero_iff H measurableSet_Icc,
    ← denseMatrixIntervalHit_iff_eigenvalue H]
  exact denseMatrixIntervalHit_center_iff _ E δ

/-- The spectral image law transports the literal closed-interval hit
set to the exact shifted determinant hit event in the matrix space. -/
theorem denseWegnerSpectralImage_interval_hit
    {N : ℕ} (μ : Measure (CauchyMoments.HermitianMatrix N)) (E δ : ℝ) :
    denseWegnerSpectralImage μ {ξ | ξ.mass (Icc (E-δ) (E+δ)) ≠ 0}=
      μ {H | denseMatrixSpectralHit ((H : Matrix (Fin N) (Fin N) ℂ)-(E:ℂ) • 1) δ} := by
  have hSet : MeasurableSet {ξ : Configuration | ξ.mass (Icc (E-δ) (E+δ)) ≠ 0} :=
    (measurableSet_eq_fun (measurable_configuration_mass_apply measurableSet_Icc) measurable_const).compl
  rw [denseWegnerSpectralImage,Measure.map_apply (measurable_denseWegnerSpectralConfiguration N) hSet]
  congr 1
  ext H
  exact denseWegnerSpectralConfiguration_interval_hit_iff H E δ

end
end InfiniteDyson
