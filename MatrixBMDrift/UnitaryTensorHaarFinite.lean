module

public import MatrixBMDrift.UnitaryTensorHaarBlocks

/-! Finite trace decomposition of the actual tensor representation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators MonoidAlgebra

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- Coordinatewise endomorphism of a finite product of vector spaces. -/
def finitePiEnd {ι : Type*} (E : ι → Type*) [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] (f : ∀ i, Module.End ℂ (E i)) : Module.End ℂ (∀ i, E i) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))

/-- The trace of an actual finite direct sum is the sum of its block traces. -/
theorem trace_finitePiEnd {ι : Type*} [Fintype ι] (E : ι → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (f : ∀ i, Module.End ℂ (E i)) :
    LinearMap.trace ℂ (∀ i, E i) (finitePiEnd E f) =
      ∑ i, LinearMap.trace ℂ (E i) (f i) := by
  classical
  let b i := Module.finBasis ℂ (E i)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr,
    Pi.basis_apply, finitePiEnd, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Pi.single_eq_same, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply] using
    (LinearMap.trace_eq_matrix_trace ℂ (b i) (f i)).symm

/-- Matrix and Euclidean tensor traces use the same normalization. -/
theorem trace_tensorPowerEuclideanAction {d : ℕ} (r : ℕ) (A : CMatrix d d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin r → Fin d)) (tensorPowerEuclideanAction r A) =
      Matrix.trace (tensorPowerMatrix r A) := by
  exact (tensorPowerMatrix r A).trace_toLin_eq (PiLp.basisFun 2 ℂ (Fin r → Fin d))

/-- An algebraic finite simple decomposition is already an actual finite
character decomposition on the unitary group. -/
theorem trace_tensorPowerMatrix_eq_sum_of_moduleEquiv
    {d r m : ℕ} (S : Fin m → Subrepresentation (tensorPowerEuclideanRepresentation d r))
    (e : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
      ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin m, (S i).asSubmodule)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.trace (tensorPowerMatrix r U.val) =
      ∑ i, Matrix.trace (tensorSummandMatrixHom (S i) U.val) := by
  let eS (i : Fin m) : (S i).asSubmodule ≃ₗ[ℂ] (S i).toSubmodule :=
    ((subrepresentationModuleEquiv (S i)).symm.restrictScalars ℂ).trans
      (S i).toRepresentation.asModuleEquiv
  let f := (tensorPowerEuclideanRepresentation d r).asModuleEquiv.symm.trans
    ((e.restrictScalars ℂ).trans ((DFinsupp.linearEquivFunOnFintype (R := ℂ)).trans
      (LinearEquiv.piCongrRight eS)))
  have hcomm : f.toLinearMap.comp (tensorPowerEuclideanAction r U.val) =
      (finitePiEnd (fun i => (S i).toSubmodule)
        (fun i => tensorSummandHom (S i) U.val)).comp f.toLinearMap := by
    apply LinearMap.ext
    intro v
    have h := e.map_smul (MonoidAlgebra.single U (1 : ℂ)) v
    apply funext
    intro i
    apply Subtype.ext
    have hi := congrArg (fun w => (w i).val) h
    have hright : ((MonoidAlgebra.single U (1 : ℂ) • e v) i).val =
        tensorPowerEuclideanAction r U.val ((e v) i).val := by
      change (MonoidAlgebra.single U (1 : ℂ) • ((e v) i).val :
        (tensorPowerEuclideanRepresentation d r).asModule) = _
      rw [Representation.single_smul]
      simp only [one_smul]
      rfl
    rw [hright] at hi
    have hi' := congrArg (tensorPowerEuclideanRepresentation d r).asModuleEquiv hi
    convert hi' using 1 <;> try rfl
    rw [Representation.single_smul]
    simp only [one_smul]
    rfl
  have hconj : f.conj (tensorPowerEuclideanAction r U.val) =
      finitePiEnd (fun i => (S i).toSubmodule) (fun i => tensorSummandHom (S i) U.val) := by
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hcomm (f.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply,
      LinearEquiv.apply_symm_apply] using h
  have ht := LinearMap.trace_conj' (tensorPowerEuclideanAction r U.val) f
  rw [hconj, trace_finitePiEnd, trace_tensorPowerEuclideanAction] at ht
  simpa only [trace_tensorSummandMatrixHom] using ht.symm

/-- The same character decomposition holds on every matrix, including
singular matrices, by checked linear continuation from unitary tensor matrices. -/
theorem trace_tensorPowerMatrix_eq_sum_of_moduleEquiv_all_matrices
    {d r m : ℕ} (S : Fin m → Subrepresentation (tensorPowerEuclideanRepresentation d r))
    (e : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
      ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin m, (S i).asSubmodule)
    (A : CMatrix d d) :
    Matrix.trace (tensorPowerMatrix r A) = ∑ i, Matrix.trace (tensorSummandMatrixHom (S i) A) := by
  let L : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ →ₗ[ℂ] ℂ :=
    Matrix.traceLinearMap _ ℂ ℂ -
      ∑ i, (Matrix.traceLinearMap _ ℂ ℂ).comp (tensorSummandMatrixCompression (S i))
  have hL (U : Matrix.unitaryGroup (Fin d) ℂ) : L (tensorPowerMatrix r U.val) = 0 := by
    simpa only [L, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      tensorSummandMatrixCompression_tensorPowerMatrix, Matrix.traceLinearMap_apply,
      sub_eq_zero] using trace_tensorPowerMatrix_eq_sum_of_moduleEquiv S e U
  have := tensorPowerMatrix_linear_identity_of_unitary L hL A
  simpa only [L, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    tensorSummandMatrixCompression_tensorPowerMatrix, Matrix.traceLinearMap_apply,
    sub_eq_zero] using this

end MatrixBMDrift.UnitaryPolynomialRepresentation
