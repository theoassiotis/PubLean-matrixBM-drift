module

public import MatrixBMDrift.UnitaryPolynomialRepresentationSemisimple
public import MatrixBMDrift.UnitaryTensorHaarDecomposition
public import MatrixBMDrift.UnitaryTensorHaarSpan

/-! Concrete orthonormal matrix blocks of unitary-invariant tensor summands.
These blocks act on all complex matrices and preserve adjoints. -/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped BigOperators InnerProductSpace MonoidAlgebra

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- The tensor action preserves adjoints on the entire matrix monoid. -/
theorem tensorPowerEuclideanAction_star {d : ℕ} (r : ℕ) (A : CMatrix d d) :
    tensorPowerEuclideanAction r (star A) = (tensorPowerEuclideanAction r A).adjoint := by
  unfold tensorPowerEuclideanAction
  rw [Matrix.star_eq_conjTranspose, tensorPowerMatrix_conjTranspose]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint _

variable {d r : ℕ}
    (S : Subrepresentation (tensorPowerEuclideanRepresentation d r))

/-- Full matrix-monoid action on an actual invariant Euclidean tensor
summand, with its inherited inner product. -/
def tensorSummandHom : CMatrix d d →* Module.End ℂ S.toSubmodule where
  toFun A :=
    { toFun v := ⟨tensorPowerEuclideanAction r A v.val,
        euclidean_tensor_subspace_invariant_of_unitary S.toSubmodule
          (fun U v hv => S.apply_mem_toSubmodule U hv) A v.val v.property⟩
      map_add' v w := Subtype.ext (map_add _ _ _)
      map_smul' c v := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp
  map_mul' A B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact congrArg (fun f => f v.val) (tensorPowerEuclideanAction_mul r A B)

@[simp] theorem tensorSummandHom_apply_val (A : CMatrix d d) (v : S.toSubmodule) :
    (tensorSummandHom S A v).val = tensorPowerEuclideanAction r A v.val := rfl

/-- The restricted polynomial action preserves adjoints in the inherited
inner product, because both the summand and its complement are invariant. -/
theorem tensorSummandHom_star (A : CMatrix d d) :
    tensorSummandHom S (star A) = LinearMap.adjoint (𝕜 := ℂ) (E := S.toSubmodule) (F := S.toSubmodule) (tensorSummandHom S A) := by
  apply (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := S.toSubmodule) (F := S.toSubmodule) (tensorSummandHom S (star A)) (tensorSummandHom S A)).mpr
  intro x y
  change inner ℂ (tensorPowerEuclideanAction r (star A) x.val) y.val =
    inner ℂ x.val (tensorPowerEuclideanAction r A y.val)
  rw [tensorPowerEuclideanAction_star, LinearMap.adjoint_inner_left]

/-- Matrix action in an actual orthonormal basis of the summand. -/
def tensorSummandMatrixHom : CMatrix d d →*
    Matrix (Fin (Module.finrank ℂ S.toSubmodule)) (Fin (Module.finrank ℂ S.toSubmodule)) ℂ :=
  (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ S.toSubmodule)).toMonoidHom.comp
    (tensorSummandHom S)

@[simp] theorem tensorSummandMatrixHom_star (A : CMatrix d d) :
    tensorSummandMatrixHom S (star A) = star (tensorSummandMatrixHom S A) := by
  unfold tensorSummandMatrixHom
  rw [MonoidHom.comp_apply, tensorSummandHom_star]
  exact LinearMap.toMatrix_adjoint (𝕜 := ℂ) (E := S.toSubmodule) (F := S.toSubmodule)
    (stdOrthonormalBasis ℂ S.toSubmodule) (stdOrthonormalBasis ℂ S.toSubmodule)
    (tensorSummandHom S A)

/-- Every unitary input acts unitarily on the concrete summand matrix
block. No irreducibility or character assumption enters this construction. -/
theorem tensorSummandMatrixHom_mem_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorSummandMatrixHom S U.val ∈
      Matrix.unitaryGroup (Fin (Module.finrank ℂ S.toSubmodule)) ℂ := by
  rw [Unitary.mem_iff]
  constructor
  · rw [← tensorSummandMatrixHom_star, ← map_mul]
    simp
  · rw [← tensorSummandMatrixHom_star, ← map_mul]
    simp

/-- The actual continuous unitary matrix representation of the summand. -/
def tensorSummandUnitaryHom : Matrix.unitaryGroup (Fin d) ℂ →*
    Matrix.unitaryGroup (Fin (Module.finrank ℂ S.toSubmodule)) ℂ where
  toFun U := ⟨tensorSummandMatrixHom S U.val, tensorSummandMatrixHom_mem_unitary S U⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' U V := by apply Subtype.ext; exact map_mul _ U.val V.val


@[fun_prop] theorem continuous_tensorPowerEuclideanAction_apply
    (v : EuclideanSpace ℂ (Fin r → Fin d)) :
    Continuous (fun A : CMatrix d d => tensorPowerEuclideanAction r A v) := by
  unfold tensorPowerEuclideanAction
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_tensorPowerMatrix r).matrix_mulVec continuous_const)

@[fun_prop] theorem continuous_tensorSummandMatrixHom :
    Continuous (tensorSummandMatrixHom S) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let b := stdOrthonormalBasis ℂ S.toSubmodule
  change Continuous (fun A => (LinearMap.toMatrixOrthonormal b) (tensorSummandHom S A) i j)
  simp only [LinearMap.toMatrixOrthonormal_apply_apply]
  have h : Continuous (fun A : CMatrix d d => tensorSummandHom S A (b j)) :=
    (continuous_tensorPowerEuclideanAction_apply (b j).val).subtype_mk _
  exact continuous_const.inner h

@[fun_prop] theorem continuous_tensorSummandUnitaryHom :
    Continuous (tensorSummandUnitaryHom S) := by
  exact ((continuous_tensorSummandMatrixHom S).comp continuous_subtype_val).subtype_mk _

/-- Coordinate equivalence identifies the concrete unitary matrix block
with the actual restricted tensor representation. -/
def tensorSummandRepresentationEquiv :
    Representation.Equiv S.toRepresentation
      (CompactHaarSchur.representation (tensorSummandUnitaryHom S)) :=
  Representation.Equiv.mk (stdOrthonormalBasis ℂ S.toSubmodule).toBasis.equivFun
    (fun U => by
      apply LinearMap.ext
      intro v
      change _ = Matrix.mulVec (tensorSummandMatrixHom S U.val) _
      symm
      exact LinearMap.toMatrix_mulVec_repr _ _ (tensorSummandHom S U.val) v)

/-- Irreducibility is preserved by the concrete coordinate realization. -/
theorem tensorSummandUnitaryHom_irreducible
    [Representation.IsIrreducible S.toRepresentation] :
    Representation.IsIrreducible
      (CompactHaarSchur.representation (tensorSummandUnitaryHom S)) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e := tensorSummandRepresentationEquiv S
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  exact (LinearMap.isSimpleModule_iff_of_bijective f hf).mp inferInstance

/-- Trace compatibility of the concrete matrix block with its actual
restricted tensor action, valid on every complex matrix. -/
theorem trace_tensorSummandMatrixHom (A : CMatrix d d) :
    Matrix.trace (tensorSummandMatrixHom S A) =
      LinearMap.trace ℂ S.toSubmodule (tensorSummandHom S A) := by
  exact (LinearMap.trace_eq_matrix_trace ℂ
    (stdOrthonormalBasis ℂ S.toSubmodule).toBasis (tensorSummandHom S A)).symm


/-- A subrepresentation has the literal same group-algebra module as its
associated submodule. This records the compatibility needed by semisimplicity. -/
def subrepresentationModuleEquiv {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    {ρ : Representation ℂ G E} (S : Subrepresentation ρ) :
    S.toRepresentation.asModule ≃ₗ[ℂ[G]] S.asSubmodule := by
  let f : Representation.IntertwiningMap S.toRepresentation ρ :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' g := rfl }
  let fM := Representation.IntertwiningMap.equivLinearMapAsModule _ _ f
  let fS := fM.codRestrict S.asSubmodule (fun v => v.property)
  exact { fS with
    invFun := fun v => v
    left_inv _ := rfl
    right_inv _ := rfl }

/-- The finite simple-module decomposition supplies actual invariant
irreducible Euclidean tensor summands; irreducibility is proved, not assumed. -/
theorem tensorPower_finite_irreducible_subrepresentations (d r : ℕ) :
    ∃ (m : ℕ) (S : Fin m → Subrepresentation (tensorPowerEuclideanRepresentation d r))
      (_ : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
        ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin m, (S i).asSubmodule),
      ∀ i, Representation.IsIrreducible (S i).toRepresentation := by
  obtain ⟨m, T, e, hT⟩ := tensorPower_finite_simple_decomposition d r
  let S : Fin m → Subrepresentation (tensorPowerEuclideanRepresentation d r) :=
    fun i => Subrepresentation.ofSubmodule' (T i)
  refine ⟨m, S, e, ?_⟩
  intro i
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact (subrepresentationModuleEquiv (S i)).isSimpleModule_iff.mpr (hT i)


/-- Linear compression of any ambient tensor matrix to a summand's
orthonormal coordinates. On tensor matrices this is the exact summand action. -/
def tensorSummandMatrixCompression :
    Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (Module.finrank ℂ S.toSubmodule)) (Fin (Module.finrank ℂ S.toSubmodule)) ℂ where
  toFun M i j := inner ℂ ((stdOrthonormalBasis ℂ S.toSubmodule) i).val
    (M.toEuclideanLin ((stdOrthonormalBasis ℂ S.toSubmodule) j).val)
  map_add' M N := by
    ext i j
    simp only [map_add, LinearMap.add_apply, inner_add_right]
    rfl
  map_smul' c M := by
    ext i j
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply]
    rfl

@[simp] theorem tensorSummandMatrixCompression_tensorPowerMatrix (A : CMatrix d d) :
    tensorSummandMatrixCompression S (tensorPowerMatrix r A) = tensorSummandMatrixHom S A := by
  ext i j
  change _ = (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ S.toSubmodule))
    (tensorSummandHom S A) i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  rfl

/-- Equality of characters on the actual unitary group forces equality
of the full matrix characters of two actual tensor summands. -/
theorem trace_tensorSummandMatrixHom_eq_of_unitary
    (T : Subrepresentation (tensorPowerEuclideanRepresentation d r))
    (h : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      Matrix.trace (tensorSummandMatrixHom S U.val) =
        Matrix.trace (tensorSummandMatrixHom T U.val)) (A : CMatrix d d) :
    Matrix.trace (tensorSummandMatrixHom S A) =
      Matrix.trace (tensorSummandMatrixHom T A) := by
  let L := (Matrix.traceLinearMap _ ℂ ℂ).comp (tensorSummandMatrixCompression S) -
    (Matrix.traceLinearMap _ ℂ ℂ).comp (tensorSummandMatrixCompression T)
  have hL (U : Matrix.unitaryGroup (Fin d) ℂ) : L (tensorPowerMatrix r U.val) = 0 := by
    simpa only [L, LinearMap.sub_apply, LinearMap.comp_apply,
      tensorSummandMatrixCompression_tensorPowerMatrix, Matrix.traceLinearMap_apply,
      sub_eq_zero] using h U
  have := tensorPowerMatrix_linear_identity_of_unitary L hL A
  simpa only [L, LinearMap.sub_apply, LinearMap.comp_apply,
    tensorSummandMatrixCompression_tensorPowerMatrix, Matrix.traceLinearMap_apply,
    sub_eq_zero] using this


/-- The same actual tensor summand in the plain word coordinates used by
the polynomial and Schur-character modules. -/
def tensorSummandPlainSubmodule : Submodule ℂ ((Fin r → Fin d) → ℂ) :=
  S.toSubmodule.comap (WithLp.linearEquiv 2 ℂ ((Fin r → Fin d) → ℂ)).symm.toLinearMap

/-- The plain-coordinate summand is invariant under every unitary tensor action. -/
theorem tensorSummandPlainSubmodule_invariant
    (U : Matrix.unitaryGroup (Fin d) ℂ) (v : (Fin r → Fin d) → ℂ)
    (hv : v ∈ tensorSummandPlainSubmodule S) :
    tensorPowerMatrix r U.val *ᵥ v ∈ tensorSummandPlainSubmodule S :=
  S.apply_mem_toSubmodule U hv

/-- Exact coordinate equivalence from the plain summand to its Euclidean realization. -/
def tensorSummandPlainEquiv : tensorSummandPlainSubmodule S ≃ₗ[ℂ] S.toSubmodule where
  toFun v := ⟨toLp 2 v.val, v.property⟩
  invFun v := ⟨ofLp v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Full-matrix trace realization in the exact plain-coordinate API
consumed by Schur character identification. -/
theorem trace_tensorSummandMatrixHom_eq_plain (A : CMatrix d d) :
    Matrix.trace (tensorSummandMatrixHom S A) =
      LinearMap.trace ℂ (tensorSummandPlainSubmodule S)
        (restrictedTensorPowerHom (tensorSummandPlainSubmodule S)
          (tensorSummandPlainSubmodule_invariant S) A) := by
  rw [trace_tensorSummandMatrixHom]
  have hc : (tensorSummandPlainEquiv S).conj
      (restrictedTensorPowerHom (tensorSummandPlainSubmodule S)
        (tensorSummandPlainSubmodule_invariant S) A) = tensorSummandHom S A := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl
  have ht := LinearMap.trace_conj'
    (restrictedTensorPowerHom (tensorSummandPlainSubmodule S)
      (tensorSummandPlainSubmodule_invariant S) A) (tensorSummandPlainEquiv S)
  rw [hc] at ht
  exact ht


/-- Equivalent actual irreducible tensor blocks have equal full-matrix
characters, even on singular matrix inputs. -/
theorem trace_tensorSummandMatrixHom_eq_of_equiv
    (T : Subrepresentation (tensorPowerEuclideanRepresentation d r))
    (e : Representation.Equiv
      (CompactHaarSchur.representation (tensorSummandUnitaryHom S))
      (CompactHaarSchur.representation (tensorSummandUnitaryHom T)))
    (A : CMatrix d d) :
    Matrix.trace (tensorSummandMatrixHom S A) =
      Matrix.trace (tensorSummandMatrixHom T A) := by
  apply trace_tensorSummandMatrixHom_eq_of_unitary S T _ A
  intro U
  have ht := LinearMap.trace_conj'
    ((CompactHaarSchur.representation (tensorSummandUnitaryHom S)) U) e.toLinearEquiv
  rw [e.conj_apply_self] at ht
  change LinearMap.trace ℂ _ (Matrix.toLin' (tensorSummandMatrixHom T U.val)) =
    LinearMap.trace ℂ _ (Matrix.toLin' (tensorSummandMatrixHom S U.val)) at ht
  simpa only [Matrix.trace_toLin'_eq] using ht.symm

end MatrixBMDrift.UnitaryPolynomialRepresentation
