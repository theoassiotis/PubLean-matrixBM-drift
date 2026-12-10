module

public import InfiniteDyson.DeterminantalLimitIdentification
public import InfiniteDyson.RelaxationAnalyticReduction

/-! Assembly of Theorem A(i–ii) and the law passage for A(v), using the
checked determinantal limit criterion of Proposition 2.10. -/

@[expose] public section

namespace InfiniteDyson

/-- Theorem A(i–ii) with the finite Dyson law and kernel as the remaining input. -/
theorem exists_theoremAConstruction_and_affine_of_finite_natural_kernel
    (hFinite : FiniteNaturalDysonKernelInput) :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi :=
  exists_theoremAConstruction_and_affine_of_finite_and_determinantal_limits
    hFinite determinantalKernelLimitInput

/-- For a constructed family, the relaxation assertion reduces to the paper's
contour limit after removing the checked residue and backward heat terms. -/
theorem theoremARelaxation_of_construction_and_contour_limit
    (Xi : DysonFamily) (hXi : TheoremAConstruction Xi)
    (hSaddle : RelaxationSaddleLimitInput) : TheoremARelaxation Xi :=
  theoremARelaxation_of_construction_and_saddle_limit Xi hXi
    determinantalKernelLimitInput hSaddle

end InfiniteDyson
