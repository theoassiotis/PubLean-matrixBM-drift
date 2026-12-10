module

public import MatrixBMDrift.UnitaryPolynomialRepresentationWeights
public import MatrixBMDrift.UnitaryPolynomialRepresentationRestricted
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Integral nonnegative torus-character coefficients of actual invariant tensor summands. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MvPolynomial
open scoped BigOperators

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

variable {d r : ℕ}

/-- Weight projection restricted to an actual invariant tensor summand. -/
def restrictedWeightProjection
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (α : Fin d → ℕ) : Module.End ℂ S where
  toFun v := ⟨tensorWeightProjection α v.val, tensorWeightProjection_mem S hS α v.val v.property⟩
  map_add' v w := by
    apply Subtype.ext
    funext q
    by_cases hq : wordWeight q = α <;> simp [tensorWeightProjection, hq]
  map_smul' a v := by
    apply Subtype.ext
    funext q
    by_cases hq : wordWeight q = α <;> simp [tensorWeightProjection, hq]

@[simp] theorem restrictedWeightProjection_apply_val
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (α : Fin d → ℕ) (v : S) :
    (restrictedWeightProjection S hS α v).val = tensorWeightProjection α v.val := rfl

theorem restrictedWeightProjection_idempotent
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (α : Fin d → ℕ) :
    IsIdempotentElem (restrictedWeightProjection S hS α) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact tensorWeightProjection_idempotent α v.val

/-- Actual nonnegative integral multiplicity: the dimension of the pure-weight range. -/
def tensorWeightMultiplicity
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (α : Fin d → ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (restrictedWeightProjection S hS α))

theorem trace_restrictedWeightProjection
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (α : Fin d → ℕ) :
    LinearMap.trace ℂ S (restrictedWeightProjection S hS α) =
      (tensorWeightMultiplicity S hS α : ℂ) := by
  let : Module.Free ℂ (LinearMap.range (restrictedWeightProjection S hS α)) :=
    by convert Module.Free.of_divisionRing ℂ (LinearMap.range (restrictedWeightProjection S hS α)) using 1
  let : Module.Free ℂ (LinearMap.ker (restrictedWeightProjection S hS α)) :=
    by convert Module.Free.of_divisionRing ℂ (LinearMap.ker (restrictedWeightProjection S hS α)) using 1
  exact (LinearMap.IsIdempotentElem.isProj_range _ (restrictedWeightProjection_idempotent S hS α)).trace

/-- Exact operator decomposition into its integer-weight projections. -/
theorem restrictedTensorPowerHom_diagonal_eq_sum
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (z : Fin d → ℂ) :
    restrictedTensorPowerHom S hS (Matrix.diagonal z) =
      ∑ α ∈ tensorWeights d r, (∏ i, z i ^ α i) • restrictedWeightProjection S hS α := by
  have hsum : (∑ α ∈ tensorWeights d r, restrictedWeightProjection S hS α) = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simpa using sum_tensorWeightProjection v.val
  calc
    _ = restrictedTensorPowerHom S hS (Matrix.diagonal z) *
        ∑ α ∈ tensorWeights d r, restrictedWeightProjection S hS α := by rw [hsum, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact tensorWeightProjection_diagonal_action α z v.val

/-- The restricted diagonal trace has actual natural-number weight multiplicities. -/
theorem trace_restrictedTensorPowerHom_diagonal
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (z : Fin d → ℂ) :
    LinearMap.trace ℂ S (restrictedTensorPowerHom S hS (Matrix.diagonal z)) =
      ∑ α ∈ tensorWeights d r, (tensorWeightMultiplicity S hS α : ℂ) * ∏ i, z i ^ α i := by
  rw [restrictedTensorPowerHom_diagonal_eq_sum]
  simp only [map_sum, map_smul, trace_restrictedWeightProjection, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro α _
  exact mul_comm _ _

/-- Integer polynomial encoding the torus character of an actual summand. -/
def torusCharacterPolynomial
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) : MvPolynomial (Fin d) ℤ :=
  ∑ α ∈ tensorWeights d r, C (tensorWeightMultiplicity S hS α : ℤ) * ∏ i, X i ^ α i

/-- Exact trace consumer of the integer torus character polynomial. -/
theorem eval_torusCharacterPolynomial
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (z : Fin d → ℂ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) z (torusCharacterPolynomial S hS) =
      LinearMap.trace ℂ S (restrictedTensorPowerHom S hS (Matrix.diagonal z)) := by
  rw [trace_restrictedTensorPowerHom_diagonal]
  simp [torusCharacterPolynomial]

/-- Permutation conjugation preserves the trace on every actual tensor summand. -/
theorem trace_restrictedTensorPowerHom_diagonal_comp_perm
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) (z : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    LinearMap.trace ℂ S (restrictedTensorPowerHom S hS (Matrix.diagonal (z ∘ σ))) =
      LinearMap.trace ℂ S (restrictedTensorPowerHom S hS (Matrix.diagonal z)) := by
  classical
  have hdiag : Matrix.diagonal (z ∘ σ) =
      σ.permMatrix ℂ * Matrix.diagonal z * σ⁻¹.permMatrix ℂ := by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm, id_eq]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, σ.injective.ne hij]
  rw [hdiag, (restrictedTensorPowerHom S hS).map_mul,
    (restrictedTensorPowerHom S hS).map_mul, LinearMap.trace_mul_cycle]
  have hperm : σ⁻¹.permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  rw [← (restrictedTensorPowerHom S hS).map_mul, hperm, map_one, one_mul]

/-- The integer torus character of every invariant tensor summand is symmetric. -/
theorem torusCharacterPolynomial_isSymmetric
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    (torusCharacterPolynomial S hS).IsSymmetric := by
  intro σ
  apply MvPolynomial.funext
  intro x
  apply Int.cast_injective (α := ℂ)
  change (Int.castRingHom ℂ) (MvPolynomial.eval x _) =
    (Int.castRingHom ℂ) (MvPolynomial.eval x _)
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp, MvPolynomial.eval₂_rename,
    eval_torusCharacterPolynomial, eval_torusCharacterPolynomial]
  exact trace_restrictedTensorPowerHom_diagonal_comp_perm S hS _ σ

/-- The total weight multiplicity is the actual summand dimension. -/
theorem sum_tensorWeightMultiplicity
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    ∑ α ∈ tensorWeights d r, tensorWeightMultiplicity S hS α = Module.finrank ℂ S := by
  have h := trace_restrictedTensorPowerHom_diagonal S hS (fun _ => 1)
  simp only [Matrix.diagonal_one, map_one, LinearMap.trace_one, one_pow,
    Finset.prod_const_one, mul_one] at h
  exact_mod_cast h.symm

/-- A nonzero invariant summand has strictly positive torus character on every
strictly positive real row. This fixes the sign in the alternant lattice. -/
theorem eval_torusCharacterPolynomial_pos
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) [Nontrivial S]
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (torusCharacterPolynomial S hS) := by
  classical
  have hsum : 0 < ∑ α ∈ tensorWeights d r, tensorWeightMultiplicity S hS α := by
    rw [sum_tensorWeightMultiplicity]
    exact Module.finrank_pos
  obtain ⟨α, hα, hpos⟩ := Finset.sum_pos_iff.mp hsum
  simp only [torusCharacterPolynomial, eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod,
    eval₂_pow, eval₂_X]
  apply Finset.sum_pos_iff_of_nonneg (fun β _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _)) |>.mpr
  exact ⟨α, hα, mul_pos (Nat.cast_pos.mpr hpos) (Finset.prod_pos fun i _ => pow_pos (hx i) _)⟩

/-- The exact tensor degree of the integer torus character polynomial. -/
theorem torusCharacterPolynomial_homogeneous
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    (torusCharacterPolynomial S hS).IsHomogeneous r := by
  classical
  unfold torusCharacterPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro α hα
  apply MvPolynomial.IsHomogeneous.C_mul
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ)^α i)
    α (fun i _ => MvPolynomial.isHomogeneous_X_pow i (α i))
  rwa [tensorWeights_sum hα] at h

end MatrixBMDrift.UnitaryPolynomialRepresentation
