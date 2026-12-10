module

public import InfiniteDyson.FiniteDysonSliceIdentities
public import InfiniteDyson.FiniteSimpleDysonDeterminantalAssembly
public import InfiniteDyson.TheoremAAssembly

/-! The finite determinantal input and the first two clauses of Theorem A. -/

public section

namespace InfiniteDyson

/-- Proposition 2.21 for simple finite natural data. -/
theorem simpleFiniteNaturalDysonKernelInput : SimpleFiniteNaturalDysonKernelInput :=
  simpleFiniteNaturalDysonKernelInput_of_factorialSlices finiteGaussianFactorialSliceInput

/-- Proposition 2.21, including the canonical entrance from repeated roots. -/
theorem finiteNaturalDysonKernelInput : FiniteNaturalDysonKernelInput :=
  finiteNaturalDysonKernelInput_of_factorialSlices finiteGaussianFactorialSliceInput

/-- The construction and affine covariance clauses of Theorem A. -/
theorem exists_theoremAConstruction_and_affine :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi :=
  exists_theoremAConstruction_and_affine_of_finite_natural_kernel finiteNaturalDysonKernelInput

end InfiniteDyson
