module

public import MatrixBMDrift.CentralSpectralTranslationWishart
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The independent projection and residual in the origin Wishart induction

The new Gaussian column splits into independent orthogonal projections.
This is the Gaussian input to the column-by-column Gram-density argument;
the residual Gamma density and the matrix change of coordinates are separate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace MatrixBMDrift
noncomputable section

/-- Orthogonal adjoint ranges make two linear images of an isotropic Gaussian
independent. This directly uses the covariance of the actual Gaussian law. -/
theorem stdGaussian_indepFun_linear_of_orthogonal_adjoint
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    (p : E →L[ℝ] F) (q : E →L[ℝ] G)
    (hpq : ∀ x y, ⟪p.adjoint x, q.adjoint y⟫ = 0) :
    IndepFun p q (stdGaussian E) := by
  have hG : HasGaussianLaw (id : E → E) (stdGaussian E) := IsGaussian.hasGaussianLaw_id
  have hpair := hG.map (p.prod q)
  apply hpair.indepFun_of_covariance_inner
  intro x y
  change cov[fun v => ⟪x, p v⟫, fun v => ⟪y, q v⟫; stdGaussian E] = 0
  simp_rw [← p.adjoint_inner_left, ← q.adjoint_inner_left]
  rw [← covarianceBilin_apply_eq_cov hG.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact hpq x y

/-- The projection onto a fixed subspace and the orthogonal residual of an
isotropic Gaussian vector are independent, including zero-dimensional parts. -/
theorem stdGaussian_indepFun_orthogonalProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule ℝ E) :
    IndepFun S.starProjection Sᗮ.starProjection (stdGaussian E) := by
  apply stdGaussian_indepFun_linear_of_orthogonal_adjoint
  intro x y
  rw [S.starProjection_isSymmetric.clm_adjoint_eq,
    Sᗮ.starProjection_isSymmetric.clm_adjoint_eq]
  exact (S.mem_orthogonal _).mp (Sᗮ.starProjection_apply_mem y) _
    (S.starProjection_apply_mem x)

/-- The joint projection/residual law is literally the product of its two
Gaussian marginals. This is the measure-level consumer of independence used
in the column induction. -/
theorem stdGaussian_map_pair_orthogonalProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Submodule ℝ E) :
    (stdGaussian E).map (fun v => (S.starProjection v, v - S.starProjection v)) =
      ((stdGaussian E).map S.starProjection).prod ((stdGaussian E).map Sᗮ.starProjection) := by
  have h := (stdGaussian_indepFun_orthogonalProjections S).map_prod_eq_prod_map_map
    S.starProjection.continuous.measurable.aemeasurable
    Sᗮ.starProjection.continuous.measurable.aemeasurable
  simpa only [S.starProjection_orthogonal_val] using h

/-- For a fixed column-span map, the Gaussian off-diagonal block is independent
of the orthogonal residual. No nonsingularity assumption is needed here. -/
theorem stdGaussian_indepFun_adjoint_residual
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : F →L[ℝ] E) :
    IndepFun L.adjoint (LinearMap.range L.toLinearMap)ᗮ.starProjection (stdGaussian E) := by
  apply stdGaussian_indepFun_linear_of_orthogonal_adjoint
  intro x y
  rw [ContinuousLinearMap.adjoint_adjoint,
    (LinearMap.range L.toLinearMap)ᗮ.starProjection_isSymmetric.clm_adjoint_eq]
  exact ((LinearMap.range L.toLinearMap).mem_orthogonal _).mp
    ((LinearMap.range L.toLinearMap)ᗮ.starProjection_apply_mem y) _ ⟨x, rfl⟩

/-- Exact joint law of the Gaussian off-diagonal block and residual squared
norm: it is the product of its marginals. The latter radial marginal is the
remaining Gamma-law obligation in the origin Wishart induction. -/
theorem stdGaussian_map_adjoint_residual_norm_sq
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : F →L[ℝ] E) :
    (stdGaussian E).map (fun v =>
      (L.adjoint v, ‖(LinearMap.range L.toLinearMap)ᗮ.starProjection v‖^2)) =
      ((stdGaussian E).map L.adjoint).prod
        ((stdGaussian E).map (fun v => ‖(LinearMap.range L.toLinearMap)ᗮ.starProjection v‖^2)) := by
  have h := (stdGaussian_indepFun_adjoint_residual L).comp measurable_id
    (show Measurable (fun v : E => ‖v‖^2) from measurable_norm.pow_const 2)
  exact h.map_prod_eq_prod_map_map L.adjoint.continuous.measurable.aemeasurable
    ((measurable_norm.comp (LinearMap.range L.toLinearMap)ᗮ.starProjection.continuous.measurable).pow_const 2).aemeasurable

end
end MatrixBMDrift
