module

public import MatrixBMDrift.UnitaryPolynomialRepresentationEuclidean
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.Finiteness.Basic

/-! Concrete complete reducibility of each unitary tensor power. The
orthogonal-complement proof feeds Mathlib's finite semisimple decomposition;
no irreducibility or character premise is supplied. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators InnerProductSpace MonoidAlgebra

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- Any finite-dimensional complex representation preserving the inner
product is completely reducible. The complement is the actual orthogonal
complement of each invariant subspace. -/
theorem unitary_representation_isSemisimple
    {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ G E)
    (hρ : ∀ g : G, ∀ x y : E, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    Representation.IsSemisimpleRepresentation ρ := by
  constructor
  intro σ
  let τ : Subrepresentation ρ :=
    { toSubmodule := σ.toSubmoduleᗮ
      apply_mem_toSubmodule g v hv := by
        rw [Submodule.mem_orthogonal] at hv ⊢
        intro w hw
        have hi : ρ g (ρ g⁻¹ w) = w := by
          change (ρ g * ρ g⁻¹) w = w
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        have h := hρ g (ρ g⁻¹ w) v
        rw [hi] at h
        exact h.trans (hv _ (σ.apply_mem_toSubmodule g⁻¹ hw)) }
  refine ⟨τ, ?_⟩
  have hc : IsCompl σ.toSubmodule τ.toSubmodule := σ.toSubmodule.isCompl_orthogonal
  constructor
  · apply disjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hc.inf_eq_bot
  · apply codisjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hc.sup_eq_top

/-- The actual unitary tensor representation on Euclidean tensor space. -/
def tensorPowerEuclideanRepresentation (d r : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin d) ℂ)
      (EuclideanSpace ℂ (Fin r → Fin d)) where
  toFun U := tensorPowerEuclideanAction r U.val
  map_one' := tensorPowerEuclideanAction_one d r
  map_mul' U V := tensorPowerEuclideanAction_mul r U.val V.val

/-- Every natural unitary tensor power is concretely completely reducible,
including the trivial degree-zero representation and zero-dimensional space. -/
theorem tensorPowerEuclideanRepresentation_isSemisimple (d r : ℕ) :
    Representation.IsSemisimpleRepresentation (tensorPowerEuclideanRepresentation d r) :=
  unitary_representation_isSemisimple (tensorPowerEuclideanRepresentation d r)
    (tensorPowerEuclideanAction_unitary_inner r)

/-- Actual finite direct-sum decomposition into simple group-algebra
modules. Via Mathlib's irreducible/simple-module equivalence these are
irreducible unitary-group representations, not assumed abstract summands. -/
theorem tensorPower_finite_simple_decomposition (d r : ℕ) :
    ∃ (m : ℕ) (S : Fin m → Submodule ℂ[Matrix.unitaryGroup (Fin d) ℂ]
        (tensorPowerEuclideanRepresentation d r).asModule)
      (_ : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
        ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin m, S i),
      ∀ i, IsSimpleModule ℂ[Matrix.unitaryGroup (Fin d) ℂ] (S i) := by
  let ρ := tensorPowerEuclideanRepresentation d r
  let : IsSemisimpleModule ℂ[Matrix.unitaryGroup (Fin d) ℂ] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (tensorPowerEuclideanRepresentation_isSemisimple d r)
  let : Module.Finite ℂ[Matrix.unitaryGroup (Fin d) ℂ] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  exact IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp _ _

end MatrixBMDrift.UnitaryPolynomialRepresentation
