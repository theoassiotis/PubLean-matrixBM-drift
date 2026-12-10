module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Unitary geometry of Gram fibres

Equal Gram matrices determine an isometry between the column spans. Extending
that isometry to the ambient finite-dimensional space gives the unitary
left action used in the proof of arXiv:2107.05028v2, Theorem 1.1, §2.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace MatrixBMDrift
noncomputable section

/-- Equal output norms define an isometry between the ranges of two linear
maps. Extending it to the ambient finite-dimensional inner-product space
gives an orthogonal or unitary equivalence intertwining the maps. -/
theorem exists_linearIsometryEquiv_comp_eq_of_norm_eq
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W]
    (F G : W →ₗ[𝕜] V) (h : ∀ x, ‖F x‖ = ‖G x‖) :
    ∃ U : V ≃ₗᵢ[𝕜] V, U.toLinearMap.comp F = G := by
  have hk : LinearMap.ker F ≤ LinearMap.ker G := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply norm_eq_zero.mp
    rw [← h x, hx, norm_zero]
  let L : LinearMap.range F →ₗ[𝕜] V :=
    ((LinearMap.ker F).liftQ G hk).comp F.quotKerEquivRange.symm.toLinearMap
  have hL (x : W) (hx : F x ∈ LinearMap.range F) : L ⟨F x, hx⟩ = G x := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let I : LinearMap.range F →ₗᵢ[𝕜] V :=
    { toLinearMap := L
      norm_map' := by
        intro z
        obtain ⟨x, hx⟩ := z.property
        have hz : z = ⟨F x, LinearMap.mem_range_self F x⟩ := Subtype.ext hx.symm
        rw [hz, hL]
        exact (h x).symm }
  let U : V →ₗᵢ[𝕜] V := I.extend
  have hUs : Function.Surjective U :=
    LinearMap.surjective_of_injective U.injective
  refine ⟨LinearIsometryEquiv.ofSurjective U hUs, ?_⟩
  ext x
  change I.extend (F x) = G x
  rw [← show (⟨F x, LinearMap.mem_range_self F x⟩ : LinearMap.range F).val = F x from rfl,
    LinearIsometry.extend_apply]
  exact hL x _

/-- Equal Gram matrices give equal norms for the corresponding linear maps. -/
theorem norm_toEuclideanLin_eq_of_gram_eq
    {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n 𝕜} (h : Aᴴ * A = Bᴴ * B)
    (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  have hg : A.toEuclideanLin.adjoint.comp A.toEuclideanLin =
      B.toEuclideanLin.adjoint.comp B.toEuclideanLin := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint] using
        congrArg (fun M => M.toEuclideanLin) h
  have hi : inner 𝕜 (A.toEuclideanLin x) (A.toEuclideanLin x) =
      inner 𝕜 (B.toEuclideanLin x) (B.toEuclideanLin x) := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right]
    exact congrArg (fun L : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n =>
      inner 𝕜 x (L x)) hg
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜), hi]

/-- Every Gram fibre is a single orbit for left multiplication by the
ambient unitary group, without any full-rank assumption. -/
theorem exists_unitary_mul_eq_of_gram_eq
    {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n 𝕜} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix m m 𝕜, U ∈ Matrix.unitaryGroup m 𝕜 ∧ U * A = B := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_comp_eq_of_norm_eq
    A.toEuclideanLin B.toEuclideanLin (norm_toEuclideanLin_eq_of_gram_eq h)
  let b := EuclideanSpace.basisFun m 𝕜
  let U : Matrix m m 𝕜 := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  have hU : U.toEuclideanLin = L.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix b.toBasis b.toBasis L.toLinearMap
  refine ⟨U, ?_, ?_⟩
  · exact L.toMatrix_mem_unitaryGroup b b
  · apply Matrix.toEuclideanLin.injective
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hU] using hL


/-- A subtype-valued form of the unitary Gram-fibre orbit theorem. -/
theorem exists_unitaryGroup_mul_eq_of_gram_eq
    {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n 𝕜} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix.unitaryGroup m 𝕜, (U : Matrix m m 𝕜) * A = B := by
  obtain ⟨U, hU, hUA⟩ := exists_unitary_mul_eq_of_gram_eq h
  exact ⟨⟨U, hU⟩, hUA⟩

/-- Two matrices have the same Gram matrix exactly when a unitary left action
takes one to the other. -/
theorem gram_eq_iff_exists_unitary_mul_eq
    {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n 𝕜} :
    Aᴴ * A = Bᴴ * B ↔
      ∃ U : Matrix m m 𝕜, U ∈ Matrix.unitaryGroup m 𝕜 ∧ U * A = B := by
  refine ⟨exists_unitary_mul_eq_of_gram_eq, ?_⟩
  rintro ⟨U, hU, rfl⟩
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
    hUU, Matrix.one_mul]

/-- Any function invariant under unitary left multiplication is constant on
each Gram fibre. This is the deterministic input for Gaussian lumpability. -/
theorem eq_of_gram_eq_of_unitary_invariant
    {𝕜 m n E : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (f : Matrix m n 𝕜 → E)
    (hf : ∀ (U : Matrix.unitaryGroup m 𝕜) A, f ((U : Matrix m m 𝕜) * A) = f A)
    {A B : Matrix m n 𝕜} (h : Aᴴ * A = Bᴴ * B) : f A = f B := by
  obtain ⟨U, rfl⟩ := exists_unitaryGroup_mul_eq_of_gram_eq h
  exact (hf U A).symm


end
end MatrixBMDrift
