module

public import MatrixBMDrift.UnitaryTensorHaarFinite

/-! Concrete grouping of the finite tensor summands by equivalence of
actual unitary matrix representations. -/

@[expose] public section
noncomputable section
open scoped BigOperators MonoidAlgebra

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

variable {d r m : ℕ}
    (S : Fin m → Subrepresentation (tensorPowerEuclideanRepresentation d r))

/-- Equivalence of the actual unitary matrix blocks is the grouping relation. -/
def tensorSummandSetoid : Setoid (Fin m) where
  r i j := Nonempty (Representation.Equiv
    (CompactHaarSchur.representation (tensorSummandUnitaryHom (S i)))
    (CompactHaarSchur.representation (tensorSummandUnitaryHom (S j))))
  iseqv :=
    { refl _i := ⟨Representation.Equiv.refl _⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Actual isomorphism classes of irreducible summands, retaining only
classes appearing in the given finite tensor decomposition. -/
abbrev TensorSummandClass := Quotient (tensorSummandSetoid S)

instance : Fintype (TensorSummandClass S) := Fintype.ofFinite _

/-- A concrete summand representing one appearing irreducible class. -/
def tensorClassSummand (i : TensorSummandClass S) := S i.out

/-- Literal number of finite simple summands in an appearing class. -/
def tensorClassMultiplicity (i : TensorSummandClass S) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin m => Quotient.mk (tensorSummandSetoid S) j = i).card

/-- Grouping the actual finite trace sum gives the exact multiplicities;
no partition formula or character-label assumption is used. -/
theorem sum_trace_tensorSummand_eq_sum_classes (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ j, Matrix.trace (tensorSummandMatrixHom (S j) A)) =
      ∑ i : TensorSummandClass S, (tensorClassMultiplicity S i : ℂ) *
        Matrix.trace (tensorSummandMatrixHom (tensorClassSummand S i) A) := by
  classical
  have hi (i : TensorSummandClass S) (j : Fin m)
      (hj : Quotient.mk (tensorSummandSetoid S) j = i) :
      Matrix.trace (tensorSummandMatrixHom (S j) A) =
        Matrix.trace (tensorSummandMatrixHom (tensorClassSummand S i) A) := by
    have hq : Quotient.mk (tensorSummandSetoid S) j =
        Quotient.mk (tensorSummandSetoid S) i.out := hj.trans i.out_eq.symm
    obtain ⟨e⟩ := Quotient.exact hq
    exact trace_tensorSummandMatrixHom_eq_of_equiv (S j) (S i.out) e A
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
      Finset.mem_univ (Quotient.mk (tensorSummandSetoid S) j))
    (fun j => Matrix.trace (tensorSummandMatrixHom (S j) A))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin m =>
      Quotient.mk (tensorSummandSetoid S) j = i), Matrix.trace (tensorSummandMatrixHom (S j) A)) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin m =>
        Quotient.mk (tensorSummandSetoid S) j = i),
        Matrix.trace (tensorSummandMatrixHom (tensorClassSummand S i) A) from by
      apply Finset.sum_congr rfl
      intro j hj
      exact hi i j (Finset.mem_filter.mp hj).2]
  simp [tensorClassMultiplicity]

/-- The checked full-matrix irreducible trace decomposition obtained by
grouping an actual finite tensor decomposition. -/
def tensorPowerGroupedDecomposition
    (hIrred : ∀ i, Representation.IsIrreducible (S i).toRepresentation)
    (e : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
      ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin m, (S i).asSubmodule) :
    TensorPowerIrreducibleTraceDecomposition d r (TensorSummandClass S) where
  dimension i := Module.finrank ℂ (tensorClassSummand S i).toSubmodule
  multiplicity := tensorClassMultiplicity S
  matrixHom i := tensorSummandMatrixHom (tensorClassSummand S i)
  unitaryHom i := tensorSummandUnitaryHom (tensorClassSummand S i)
  continuous i := (continuous_tensorSummandMatrixHom _).comp continuous_subtype_val
  irreducible i := by
    have : Representation.IsIrreducible (tensorClassSummand S i).toRepresentation := hIrred i.out
    exact tensorSummandUnitaryHom_irreducible _
  inequivalent i j hij := by
    constructor
    intro e
    apply hij
    have hrel : (tensorSummandSetoid S).r j.out i.out := ⟨e⟩
    have hq := Quotient.sound hrel
    exact (i.out_eq.symm.trans hq.symm).trans j.out_eq
  restrict_unitary _ _ := rfl
  map_star i := tensorSummandMatrixHom_star _
  trace_eq A := by
    rw [trace_tensorPowerMatrix_eq_sum_of_moduleEquiv_all_matrices S e A]
    exact sum_trace_tensorSummand_eq_sum_classes S A

/-- A concrete finite decomposition retains the actual invariant tensor
summands and the checked group-algebra equivalence. Its `grouped` member has
definitional representative dimensions and hence can feed character identification. -/
structure TensorPowerFiniteDecomposition (d r : ℕ) where
  count : ℕ
  summand : Fin count → Subrepresentation (tensorPowerEuclideanRepresentation d r)
  equivalence : (tensorPowerEuclideanRepresentation d r).asModule ≃ₗ[
    ℂ[Matrix.unitaryGroup (Fin d) ℂ]] Π₀ i : Fin count, (summand i).asSubmodule
  irreducible : ∀ i, Representation.IsIrreducible (summand i).toRepresentation

/-- Actual grouped irreducible blocks, with no decomposition premise. -/
def TensorPowerFiniteDecomposition.grouped (F : TensorPowerFiniteDecomposition d r) :
    TensorPowerIrreducibleTraceDecomposition d r (TensorSummandClass F.summand) :=
  tensorPowerGroupedDecomposition F.summand F.irreducible F.equivalence

/-- Every natural tensor power admits the concrete finite decomposition. -/
theorem exists_tensorPowerFiniteDecomposition (d r : ℕ) :
    Nonempty (TensorPowerFiniteDecomposition d r) := by
  obtain ⟨m, S, e, hS⟩ := tensorPower_finite_irreducible_subrepresentations d r
  exact ⟨⟨m, S, e, hS⟩⟩

end MatrixBMDrift.UnitaryPolynomialRepresentation
