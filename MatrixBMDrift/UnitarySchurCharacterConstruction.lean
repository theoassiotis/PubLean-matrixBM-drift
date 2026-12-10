module

public import MatrixBMDrift.UnitarySchurCharacterIndexing
public import MatrixBMDrift.UnitaryTensorHaarGrouped

/-! Integral characters of the actual grouped tensor summands, supplying the
last concrete input to the Schur exponent-indexing construction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MvPolynomial
open scoped BigOperators
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- The actual grouped tensor decomposition has concrete integral symmetric
homogeneous torus characters with positive real evaluations. -/
def tensorPowerFiniteIntegralCharacterData {d r : ℕ} (F : TensorPowerFiniteDecomposition d r) :
    TensorPowerIntegralCharacterData F.grouped where
  polynomial i := torusCharacterPolynomial
    (tensorSummandPlainSubmodule (tensorClassSummand F.summand i))
    (tensorSummandPlainSubmodule_invariant (tensorClassSummand F.summand i))
  symmetric i := torusCharacterPolynomial_isSymmetric _ _
  homogeneous i := torusCharacterPolynomial_homogeneous _ _
  diagonal_trace i z := by
    change Matrix.trace (tensorSummandMatrixHom (tensorClassSummand F.summand i) (Matrix.diagonal z)) = _
    rw [trace_tensorSummandMatrixHom_eq_plain, eval_torusCharacterPolynomial]
  positive i x hx := by
    let S := tensorClassSummand F.summand i
    let := F.grouped.irreducible i
    have hdim : Module.finrank ℂ S.toSubmodule ≠ 0 := dimension_ne_zero (F.grouped.unitaryHom i)
    have hrank : Module.finrank ℂ (tensorSummandPlainSubmodule S) =
        Module.finrank ℂ S.toSubmodule := (tensorSummandPlainEquiv S).finrank_eq
    let : Nontrivial (tensorSummandPlainSubmodule S) :=
      Module.nontrivial_of_finrank_pos (by rw [hrank]; exact Nat.pos_of_ne_zero hdim)
    exact eval_torusCharacterPolynomial_pos (tensorSummandPlainSubmodule S)
      (tensorSummandPlainSubmodule_invariant S) x hx

/-- An actual tensor decomposition indexed by every homogeneous increasing exponent,
with no representation-theoretic input premise. -/
def tensorPowerExponentDecomposition (d r : ℕ) :
    TensorPowerIrreducibleTraceDecomposition d r (increasingExponentsOfDegree d r) :=
  (tensorPowerFiniteIntegralCharacterData
    (Classical.choice (exists_tensorPowerFiniteDecomposition d r))).indexedDecomposition

end MatrixBMDrift.CompactHaarSchur
