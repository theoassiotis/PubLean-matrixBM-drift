module

public import InfiniteDyson.DenseWegnerSpectralGaussianRadial
public import InfiniteDyson.DenseWegnerResolventSpectrum
public import CauchyMoments.HermitianMeasureInvariance
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The unitary reduction to the first coordinate for the fixed-vector
resolvent estimate. The matrix action uses the native Euclidean norm. -/

@[expose] public section

open MeasureTheory CauchyMoments Matrix
open scoped ComplexOrder ENNReal InnerProductSpace

namespace InfiniteDyson

private theorem dense_toEuclideanLin_mul_apply {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (g : EuclideanSpace ℂ (Fin n)) :
    (A * B).toEuclideanLin g = A.toEuclideanLin (B.toEuclideanLin g) := by
  apply PiLp.ext
  intro i
  exact congrFun (Matrix.mulVec_mulVec (WithLp.ofLp g) A B) i |>.symm

theorem denseWegner_unitary_norm_toEuclideanLin {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (g : EuclideanSpace ℂ (Fin n)) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin g‖ = ‖g‖ := by
  let A : Matrix (Fin n) (Fin n) ℂ := U
  have h : Aᴴ * A = 1 := Unitary.coe_star_mul_self U
  have hg : (Aᴴ).toEuclideanLin (A.toEuclideanLin g) = g := by
    rw [← dense_toEuclideanLin_mul_apply, h, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp
  have hInner := LinearMap.adjoint_inner_right A.toEuclideanLin g (A.toEuclideanLin g)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hg] at hInner
  have hSq : ‖A.toEuclideanLin g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg RCLike.re hInner.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- There is a unitary change of coordinates that sends the first basis
vector to the normalized original vector. -/
theorem denseWegner_exists_unitary_first_column {n : ℕ}
    (g : EuclideanSpace ℂ (Fin (n + 1))) (hg : g ≠ 0) :
    ∃ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).toEuclideanLin
        (EuclideanSpace.single 0 1) = ((‖g‖⁻¹ : ℝ) : ℂ) • g := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let v : E := ((‖g‖⁻¹ : ℝ) : ℂ) • g
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  let w : Fin (n + 1) → E := fun _ => v
  have hw : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [w, hv]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin (n + 1)))
  let a := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  let U : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    ⟨a.toBasis.toMatrix b.toBasis, a.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, ?_⟩
  rw [← EuclideanSpace.basisFun_apply]
  trans b 0
  · apply PiLp.ext
    intro i
    change ((a.toBasis.toMatrix b.toBasis) *ᵥ WithLp.ofLp (a 0)) i = WithLp.ofLp (b 0) i
    rw [EuclideanSpace.basisFun_apply]
    simp [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, a]
  · exact hb 0 (Set.mem_singleton _)

/-- A probability law with an invariant radial density in Hermitian entries
is invariant under the actual unitary conjugation. -/
theorem denseWegner_map_radial_density_conjugate {n : ℕ} (t : ℝ) (c : ℝ≥0∞)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ((hermitianEntryMeasure n).withDensity (fun H => c * denseWegnerGaussianRadial t H)).map
        (hermitianConjugate U) =
      (hermitianEntryMeasure n).withDensity (fun H => c * denseWegnerGaussianRadial t H) := by
  apply map_hermitianEntryMeasure_withDensity_conjugate
  · exact measurable_const.mul (measurable_denseWegnerGaussianRadial _)
  · intro K H
    change c * denseWegnerGaussianRadial t (hermitianConjugate K H) =
      c * denseWegnerGaussianRadial t H
    rw [denseWegnerGaussianRadial_classFunction t K H]

/-- The total matrix inverse obeys unitary conjugation, including at
singular matrices. This keeps the actual inverse event measurable everywhere. -/
theorem denseWegner_inverse_unitary_conjugate {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) :
    (((U : Matrix (Fin n) (Fin n) ℂ) * H) * star (U : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (U : Matrix (Fin n) (Fin n) ℂ) * H⁻¹ * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  let A : Matrix (Fin n) (Fin n) ℂ := U
  have hA : A * star A = 1 := Unitary.coe_mul_star_self U
  have hA' : star A * A = 1 := Unitary.coe_star_mul_self U
  have hUnitA : IsUnit A := IsUnit.of_mul_eq_one _ hA
  have hUnitA' : IsUnit (star A) := IsUnit.of_mul_eq_one _ hA'
  have hInv : A⁻¹ = star A := Matrix.inv_eq_left_inv hA'
  have hInv' : (star A)⁻¹ = A := Matrix.inv_eq_left_inv hA
  change ((A * H) * star A)⁻¹ = A * H⁻¹ * star A
  rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_mul (Or.inr hUnitA'),
    Ring.inverse_mul (Or.inl hUnitA), ← Matrix.nonsing_inv_eq_ringInverse,
    ← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse, hInv, hInv',
    mul_assoc]

/-- The deterministic normalized fixed-vector resolvent equals the first
coordinate resolvent in the adapted orthonormal basis. -/
theorem denseWegner_first_coordinate_inverse_norm {n : ℕ}
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (g : EuclideanSpace ℂ (Fin (n + 1))) (hg : g ≠ 0)
    (hU : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).toEuclideanLin
      (EuclideanSpace.single 0 1) = ((‖g‖⁻¹ : ℝ) : ℂ) • g)
    (H : HermitianMatrix (n + 1)) :
    ‖((hermitianConjugate (star U) H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin
        (EuclideanSpace.single 0 1)‖ =
      ‖((H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹).toEuclideanLin g‖ / ‖g‖ := by
  rw [hermitianConjugate_coe, denseWegner_inverse_unitary_conjugate,
    ← Unitary.coe_star, star_star, dense_toEuclideanLin_mul_apply, dense_toEuclideanLin_mul_apply,
    denseWegner_unitary_norm_toEuclideanLin (star U), hU,
    map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_eq_inv_mul _ _).symm

/-- The inverse action norm after adding a fixed Hermitian source. -/
noncomputable def denseWegnerIntrinsicProbeNorm {n : ℕ}
    (A : HermitianMatrix n) (g : EuclideanSpace ℂ (Fin n)) (H : HermitianMatrix n) : ℝ :=
  ‖(((A + H : HermitianMatrix n) : Matrix (Fin n) (Fin n) ℂ)⁻¹).toEuclideanLin g‖

theorem measurable_denseWegnerIntrinsicProbeNorm {n : ℕ}
    (A : HermitianMatrix n) (g : EuclideanSpace ℂ (Fin n)) :
    Measurable (denseWegnerIntrinsicProbeNorm A g) := by
  have hA : Measurable (fun H : HermitianMatrix n =>
      (A : Matrix (Fin n) (Fin n) ℂ) + (H : Matrix (Fin n) (Fin n) ℂ)) := by
    apply Measurable.of_eval_matrix
    intro i j
    have h : Measurable ((↑) : HermitianMatrix n → Matrix (Fin n) (Fin n) ℂ) :=
      measurable_subtype_coe
    exact measurable_const.add (h.eval_matrix (i := i) (j := j))
  exact (measurable_matrix_inverse_euclidean_action.comp (hA.prodMk
    (measurable_const (a := g)))).norm

private theorem denseWegner_hermitianConjugate_add {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (A H : HermitianMatrix n) :
    hermitianConjugate U (A + H) = hermitianConjugate U A + hermitianConjugate U H := by
  apply Subtype.ext
  exact map_add (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
    (A : Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)

/-- A first-coordinate estimate uniform over deterministic shifts gives
the estimate for every nonzero vector in the same conjugation-invariant
matrix law. -/
theorem denseWegner_fixed_vector_tail_of_first_coordinate {n : ℕ}
    (μ : Measure (HermitianMatrix (n + 1)))
    (hμ : ∀ U : Matrix.unitaryGroup (Fin (n + 1)) ℂ, μ.map (hermitianConjugate U) = μ)
    (r : ℝ) (p : ℝ≥0∞)
    (hFirst : ∀ A : HermitianMatrix (n + 1),
      μ {H | r ≤ denseWegnerIntrinsicProbeNorm A (EuclideanSpace.single 0 1) H} ≤ p)
    (A : HermitianMatrix (n + 1)) (g : EuclideanSpace ℂ (Fin (n + 1))) (hg : g ≠ 0) :
    μ {H | r * ‖g‖ ≤ denseWegnerIntrinsicProbeNorm A g H} ≤ p := by
  obtain ⟨U, hU⟩ := denseWegner_exists_unitary_first_column g hg
  let K := hermitianConjugate (star U) A
  let S : Set (HermitianMatrix (n + 1)) :=
    {H | r ≤ denseWegnerIntrinsicProbeNorm K (EuclideanSpace.single 0 1) H}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (measurable_denseWegnerIntrinsicProbeNorm K _)
  have hSet : {H | r * ‖g‖ ≤ denseWegnerIntrinsicProbeNorm A g H} =
      (hermitianConjugate (star U)) ⁻¹' S := by
    ext H
    change (r * ‖g‖ ≤ denseWegnerIntrinsicProbeNorm A g H) ↔
      r ≤ denseWegnerIntrinsicProbeNorm K (EuclideanSpace.single 0 1) (hermitianConjugate (star U) H)
    unfold denseWegnerIntrinsicProbeNorm
    have hAdd : K + hermitianConjugate (star U) H = hermitianConjugate (star U) (A + H) :=
      (denseWegner_hermitianConjugate_add (star U) A H).symm
    rw [hAdd, denseWegner_first_coordinate_inverse_norm U g hg hU (A + H)]
    exact (le_div_iff₀ (norm_pos_iff.mpr hg)).symm
  calc
    _ = μ ((hermitianConjugate (star U)) ⁻¹' S) := congrArg (fun T => μ T) hSet
    _ = (μ.map (hermitianConjugate (star U))) S :=
      (Measure.map_apply (continuous_hermitianConjugate (star U)).measurable hS).symm
    _ = μ S := congrArg (fun M : Measure (HermitianMatrix (n + 1)) => M S) (hμ (star U))
    _ ≤ p := hFirst K

end InfiniteDyson
