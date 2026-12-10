module

public import MatrixBMDrift.UnitaryPolynomialRepresentationInvariant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Restricting the tensor action to a unitary-invariant complex summand
produces an actual homogeneous polynomial representation of all matrices. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MvPolynomial
open scoped BigOperators

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- The full matrix-monoid action on any unitary-invariant tensor summand. -/
def restrictedTensorPowerHom {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    CMatrix d d →* Module.End ℂ S where
  toFun A :=
    { toFun v := ⟨tensorPowerMatrix r A *ᵥ v.val,
        tensor_subspace_invariant_of_unitary S hS A v.val v.property⟩
      map_add' v w := Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' c v := Subtype.ext (Matrix.mulVec_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp
  map_mul' A B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp only [tensorPowerMatrix_mul, Module.End.mul_apply, ← Matrix.mulVec_mulVec]
    rfl

@[simp] theorem restrictedTensorPowerHom_apply_val {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S)
    (A : CMatrix d d) (v : S) :
    (restrictedTensorPowerHom S hS A v).val = tensorPowerMatrix r A *ᵥ v.val := rfl

/-- The restricted unitary representation is the restriction of the
actual full matrix-monoid representation. -/
def restrictedUnitaryTensorRepresentation {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    Representation ℂ (Matrix.unitaryGroup (Fin d) ℂ) S :=
  (restrictedTensorPowerHom S hS).comp (Matrix.unitaryGroup (Fin d) ℂ).subtype

/-- The explicit homogeneous polynomial for one ambient tensor matrix entry. -/
def tensorPowerEntryPolynomial {d r : ℕ} (i j : Fin r → Fin d) :
    MvPolynomial (Fin d × Fin d) ℂ :=
  ∏ a : Fin r, MvPolynomial.X (i a, j a)

@[simp] theorem eval_tensorPowerEntryPolynomial {d r : ℕ}
    (A : CMatrix d d) (i j : Fin r → Fin d) :
    MvPolynomial.eval (fun p => A p.1 p.2) (tensorPowerEntryPolynomial i j) =
      tensorPowerMatrix r A i j := by
  simp [tensorPowerEntryPolynomial, tensorPowerMatrix]

theorem tensorPowerEntryPolynomial_homogeneous {d r : ℕ} (i j : Fin r → Fin d) :
    (tensorPowerEntryPolynomial i j).IsHomogeneous r := by
  unfold tensorPowerEntryPolynomial
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun a : Fin r => MvPolynomial.X (R := ℂ) (i a,j a)) (fun _ => 1)
      (fun _ _ => MvPolynomial.isHomogeneous_X _ _)

/-- A tensor matrix coefficient tested by any ambient linear functional
is an explicit finite homogeneous polynomial in the defining matrix entries. -/
def tensorPowerCoefficientPolynomial {d r : ℕ}
    (l : ((Fin r → Fin d) → ℂ) →ₗ[ℂ] ℂ) (v : (Fin r → Fin d) → ℂ) :
    MvPolynomial (Fin d × Fin d) ℂ :=
  ∑ i : Fin r → Fin d, ∑ j : Fin r → Fin d,
    MvPolynomial.C (l (Pi.single i 1) * v j) * tensorPowerEntryPolynomial i j

theorem tensorPowerCoefficientPolynomial_homogeneous {d r : ℕ}
    (l : ((Fin r → Fin d) → ℂ) →ₗ[ℂ] ℂ) (v : (Fin r → Fin d) → ℂ) :
    (tensorPowerCoefficientPolynomial l v).IsHomogeneous r := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact (tensorPowerEntryPolynomial_homogeneous i j).C_mul _

theorem eval_tensorPowerCoefficientPolynomial {d r : ℕ}
    (l : ((Fin r → Fin d) → ℂ) →ₗ[ℂ] ℂ) (v : (Fin r → Fin d) → ℂ)
    (A : CMatrix d d) :
    MvPolynomial.eval (fun p => A p.1 p.2) (tensorPowerCoefficientPolynomial l v) =
      l (tensorPowerMatrix r A *ᵥ v) := by
  classical
  have hv := pi_eq_sum_univ' (tensorPowerMatrix r A *ᵥ v)
  rw [hv, map_sum]
  simp only [tensorPowerCoefficientPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    eval_tensorPowerEntryPolynomial, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- In any basis of a unitary-invariant tensor summand, every coefficient
of its full matrix action is a homogeneous polynomial of the original degree.
This discharges polynomiality after selecting a unitary irreducible summand. -/
theorem restrictedTensorPower_matrix_coefficients_polynomial {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℂ S) (i j : κ) :
    ∃ p : MvPolynomial (Fin d × Fin d) ℂ, p.IsHomogeneous r ∧
      ∀ A : CMatrix d d, MvPolynomial.eval (fun q => A q.1 q.2) p =
        (LinearMap.toMatrix b b (restrictedTensorPowerHom S hS A)) i j := by
  obtain ⟨l, hl⟩ := (b.coord i).exists_extend
  refine ⟨tensorPowerCoefficientPolynomial l (b j).val,
    tensorPowerCoefficientPolynomial_homogeneous _ _, ?_⟩
  intro A
  rw [eval_tensorPowerCoefficientPolynomial]
  have h := DFunLike.congr_fun hl (restrictedTensorPowerHom S hS A (b j))
  rw [LinearMap.toMatrix_apply]
  exact h

end MatrixBMDrift.UnitaryPolynomialRepresentation
