module

public import MatrixBMDrift.UnitaryPolynomialRepresentationRestricted
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The tensor polynomial action is unitary on Euclidean tensor space,
and invariant tensor summands have invariant orthogonal complements. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix WithLp
open scoped BigOperators InnerProductSpace

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- The natural tensor-power action in Euclidean tensor coordinates. -/
def tensorPowerEuclideanAction {d : ℕ} (r : ℕ) (A : CMatrix d d) :
    EuclideanSpace ℂ (Fin r → Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin r → Fin d) :=
  (tensorPowerMatrix r A).toEuclideanLin

@[simp] theorem tensorPowerEuclideanAction_one (d r : ℕ) :
    tensorPowerEuclideanAction r (1 : CMatrix d d) = LinearMap.id := by
  simp [tensorPowerEuclideanAction, Matrix.toLpLin_one]

@[simp] theorem tensorPowerEuclideanAction_mul {d : ℕ} (r : ℕ) (A B : CMatrix d d) :
    tensorPowerEuclideanAction r (A*B) =
      (tensorPowerEuclideanAction r A).comp (tensorPowerEuclideanAction r B) := by
  unfold tensorPowerEuclideanAction
  rw [tensorPowerMatrix_mul]
  exact Matrix.toLpLin_mul 2 2 2 _ _

@[simp] theorem tensorPowerEuclideanAction_unitary_adjoint {d : ℕ} (r : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (tensorPowerEuclideanAction r U.val).adjoint = tensorPowerEuclideanAction r (U⁻¹).val := by
  unfold tensorPowerEuclideanAction
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← tensorPowerMatrix_conjTranspose]
  simp only [Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose]

/-- Exact preservation of the complex inner product by the tensor-power
unitary action, in all dimensions and degrees. -/
theorem tensorPowerEuclideanAction_unitary_inner {d : ℕ} (r : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x y : EuclideanSpace ℂ (Fin r → Fin d)) :
    inner ℂ (tensorPowerEuclideanAction r U.val x) (tensorPowerEuclideanAction r U.val y) =
      inner ℂ x y := by
  rw [← LinearMap.adjoint_inner_right, tensorPowerEuclideanAction_unitary_adjoint]
  change inner ℂ x (((tensorPowerEuclideanAction r (U⁻¹).val).comp
    (tensorPowerEuclideanAction r U.val)) y) = _
  rw [← tensorPowerEuclideanAction_mul]
  have hU : (U⁻¹).val * U.val = (1 : CMatrix d d) := by
    exact congrArg Subtype.val (inv_mul_cancel U)
  rw [hU, tensorPowerEuclideanAction_one]
  rfl

theorem tensorPowerEuclideanAction_unitary_norm {d : ℕ} (r : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin r → Fin d)) :
    ‖tensorPowerEuclideanAction r U.val x‖ = ‖x‖ := by
  have h := congrArg Complex.re (tensorPowerEuclideanAction_unitary_inner r U x x)
  have hs : ‖tensorPowerEuclideanAction r U.val x‖^2 = ‖x‖^2 := by
    calc
      _ = (inner ℂ (tensorPowerEuclideanAction r U.val x)
          (tensorPowerEuclideanAction r U.val x)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = (inner ℂ x x).re := h
      _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  nlinarith [norm_nonneg x, norm_nonneg (tensorPowerEuclideanAction r U.val x)]

/-- Euclidean version of the full matrix-invariance extension theorem. -/
theorem euclidean_tensor_subspace_invariant_of_unitary {d r : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin r → Fin d)))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerEuclideanAction r U.val v ∈ S) :
    ∀ A : CMatrix d d, ∀ v ∈ S, tensorPowerEuclideanAction r A v ∈ S := by
  let P := S.comap (WithLp.linearEquiv 2 ℂ ((Fin r → Fin d) → ℂ)).symm.toLinearMap
  have hP : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ P,
      tensorPowerMatrix r U.val *ᵥ v ∈ P := by
    intro U v hv
    exact hS U (toLp 2 v) hv
  intro A v hv
  exact tensor_subspace_invariant_of_unitary P hP A (ofLp v) hv

/-- The orthogonal complement of a unitary-invariant tensor subspace is
unitary-invariant, using the actual inverse/adjoint action. -/
theorem tensor_orthogonal_invariant_of_unitary {d r : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin r → Fin d)))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerEuclideanAction r U.val v ∈ S) :
    ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ Sᗮ,
      tensorPowerEuclideanAction r U.val v ∈ Sᗮ := by
  intro U v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  rw [← LinearMap.adjoint_inner_left, tensorPowerEuclideanAction_unitary_adjoint]
  exact hv _ (hS U⁻¹ w hw)

/-- Both a unitary-invariant tensor summand and its orthogonal complement
are stable under every complex matrix in the polynomial extension. -/
theorem tensor_orthogonal_invariant_all_matrices {d r : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin r → Fin d)))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerEuclideanAction r U.val v ∈ S) :
    ∀ A : CMatrix d d, ∀ v ∈ Sᗮ, tensorPowerEuclideanAction r A v ∈ Sᗮ :=
  euclidean_tensor_subspace_invariant_of_unitary Sᗮ (tensor_orthogonal_invariant_of_unitary S hS)

end MatrixBMDrift.UnitaryPolynomialRepresentation
