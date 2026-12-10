module

public import MatrixBMDrift.UnitaryPolynomialRepresentationInterpolation
public import MatrixBMDrift.UnitaryGaussian
public import MatrixBMDrift.GramUnitaryOrbit
public import Mathlib.Analysis.Matrix.Order

/-! Unitary-invariant tensor subspaces extend to all complex matrices.
The proof uses scalar polynomial continuation on diagonals and an actual
unitary-diagonal-unitary factorization, including singular matrices. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- A unitary-diagonal-unitary factorization of every complex square
matrix. Singular and zero-dimensional matrices are included. -/
theorem exists_unitary_diagonal_unitary {d : ℕ} (A : CMatrix d d) :
    ∃ U V : Matrix.unitaryGroup (Fin d) ℂ, ∃ z : Fin d → ℂ,
      A = U.val * Matrix.diagonal z * V.val := by
  let X := Aᴴ*A
  have hX : X.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let C := CFC.sqrt X
  have hC : C.IsHermitian := (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have hGram : Cᴴ*C = Aᴴ*A := by
    rw [hC.eq]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hGram
  let V := hC.eigenvectorUnitary
  have hspec : C = V.val * Matrix.diagonal (fun i => (hC.eigenvalues i : ℂ)) * V.valᴴ := by
    simpa only [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def] using hC.spectral_theorem
  refine ⟨U*V, V⁻¹, (fun i => (hC.eigenvalues i : ℂ)), ?_⟩
  calc
    A = U.val*C := hU.symm
    _ = U.val * (V.val * Matrix.diagonal (fun i => (hC.eigenvalues i : ℂ)) * V.valᴴ) :=
      congrArg (fun Z => U.val*Z) hspec
    _ = _ := by
      simp only [Submonoid.coe_mul, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
        Matrix.mul_assoc]

/-- A complex tensor subspace invariant under every unitary matrix is
invariant under the full matrix monoid. This supplies the extension needed
to restrict polynomial tensor representations to unitary-invariant summands. -/
theorem tensor_subspace_invariant_of_unitary {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    ∀ A : CMatrix d d, ∀ v ∈ S, tensorPowerMatrix r A *ᵥ v ∈ S := by
  intro A v hv
  obtain ⟨U, V, z, rfl⟩ := exists_unitary_diagonal_unitary A
  rw [tensorPowerMatrix_mul, tensorPowerMatrix_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  exact hS U _ (diagonal_invariant_of_unitary r S hS z _ (hS V v hv))

end MatrixBMDrift.UnitaryPolynomialRepresentation
