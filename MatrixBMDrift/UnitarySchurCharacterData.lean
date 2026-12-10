module

public import MatrixBMDrift.UnitarySchurCharacterConstruction
public import MatrixBMDrift.UnitarySchurOrbitEvaluationSingle

/-! Actual Schur-character data for every finite tensor degree. All representation,
integer-lattice, Weyl-normalization, indexing, and multiplicity inputs are constructed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- Reindexing the actual integral block characters supplies precisely the data
consumed by the confluent Schur and single-orbit moment evaluation. -/
def TensorPowerIntegralCharacterData.toSchurCharacterData
    {d r : ℕ} {κ : Type*} [Fintype κ]
    {D : TensorPowerIrreducibleTraceDecomposition d r κ}
    (P : TensorPowerIntegralCharacterData D) : TensorPowerSchurCharacterData d r where
  decomposition := P.indexedDecomposition
  multiplicity_eq := P.indexed_multiplicity_eq
  diagonal_alternant := P.indexed_diagonal_alternant
  continuous_diagonal_trace := P.indexed_continuous_diagonal_trace

/-- Constructed Schur-character indexing of the actual degree-r tensor representation.
There are no representation, character, Weyl, or coefficient premises. -/
def tensorPowerSchurCharacterData (d r : ℕ) : TensorPowerSchurCharacterData d r :=
  (tensorPowerFiniteIntegralCharacterData
    (Classical.choice (exists_tensorPowerFiniteDecomposition d r))).toSchurCharacterData

/-- Every natural tensor degree has actual homogeneous Schur-character data. -/
theorem nonempty_tensorPowerSchurCharacterData (d r : ℕ) :
    Nonempty (TensorPowerSchurCharacterData d r) :=
  ⟨tensorPowerSchurCharacterData d r⟩

end MatrixBMDrift.CompactHaarSchur
