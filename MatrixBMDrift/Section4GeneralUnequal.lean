module
public import MatrixBMDrift.Section4GeneralUnequalInputs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedUnequalDoobLaw

/-! Actual general unequal weighted kernels, their semigroups and supplied-law adapter. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
attribute [local instance] constructedScalarMeasure_probability
namespace MatrixBMDrift
namespace commonTwoLevelAssumptions
variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
include h

def unequalLowerKernel (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) n) (interiorStrictChamber (Ioi 0) n) :=
  actualFellerKMDoobKernel h.scalarDualFamily h.primal_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t)
    (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val))

theorem unequalLowerKernel_semigroup :
    h.unequalLowerKernel 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (h.unequalLowerKernel t)) ∧
      ∀ s t, h.unequalLowerKernel (s+t) = h.unequalLowerKernel t ∘ₖ h.unequalLowerKernel s := by
  obtain ⟨hh,hPos,_⟩ := h.unequal_static_inputs
  exact actualFellerKMDoobKernel_semigroup h.scalarDualFamily h.primal_regularOn.dual
    constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
    (fellerDoobEigenvalue (∑ i, (rate i-θ))) _ hh hPos
    (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_zero _)
    (fellerDoobEigenvalue_add _) h.unequal_lower_eigen

def unequalLowerSemigroup : MarkovSemigroup (interiorStrictChamber (Ioi 0) n) where
  kernel := h.unequalLowerKernel
  isMarkov := h.unequalLowerKernel_semigroup.2.1
  zero := h.unequalLowerKernel_semigroup.1
  add := h.unequalLowerKernel_semigroup.2.2

def unequalUpperKernel (t : Time) :
    Kernel (interiorStrictChamber (Ioi 0) (n+1)) (interiorStrictChamber (Ioi 0) (n+1)) :=
  actualFellerKMDoobKernel h.scalarPrimalFamily h.primal_regularOn
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t) (generalUnequalNormalizer D rate θ)

def unequalPairKernel (t : Time) : Kernel (GeneralUnequalLive n) (GeneralUnequalLive n) :=
  actualUnequalFellerYDoobKernel h.scalarPrimalFamily h.scalarDualFamily h.primal_regularOn
    constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
    zero_lt_one h.unequal_lower_nonarrival h.unequal_upper_nonarrival
    t (fellerDoobEigenvalue (∑ i, (rate i-θ)) t)
    (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val))

/-- The normalized unequal intertwining for the general actual scalar families. -/
theorem unequal_weightedDoob_intertwining (t : Time) :
    IsMarkovKernel (generalUnequalLink D rate θ) ∧ IsMarkovKernel (h.unequalUpperKernel t) ∧
      IsMarkovKernel (h.unequalPairKernel t) ∧
      generalUnequalLink D rate θ ∘ₖ h.unequalUpperKernel t =
        h.unequalPairKernel t ∘ₖ generalUnequalLink D rate θ := by
  obtain ⟨hh,hPos,hNorm⟩ := h.unequal_static_inputs
  exact actualFellerUnequalWeightedDoob_intertwining h.scalarPrimalFamily h.scalarDualFamily
    h.primal_regularOn constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one
    h.unequal_lower_nonarrival h.unequal_upper_nonarrival t (∑ i, (rate i-θ)) _
    hh hPos (h.unequal_lower_eigen t) hNorm

theorem unequal_upperNormalizer_semigroup :
    (∀ t x, ∫⁻ y, generalUnequalNormalizer D rate θ y
      ∂actualFellerKMKernel h.scalarPrimalFamily h.primal_regularOn
        constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) t x =
        fellerDoobEigenvalue (∑ i, (rate i-θ)) t * generalUnequalNormalizer D rate θ x) ∧
      h.unequalUpperKernel 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (h.unequalUpperKernel t)) ∧
      ∀ s t, h.unequalUpperKernel (s+t) = h.unequalUpperKernel t ∘ₖ h.unequalUpperKernel s := by
  obtain ⟨hh,_,hNorm⟩ := h.unequal_static_inputs
  exact actualFellerUnequalUpperNormalizer_semigroup h.scalarPrimalFamily h.scalarDualFamily
    h.primal_regularOn constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one
    h.unequal_lower_nonarrival h.unequal_upper_nonarrival
    (∑ i, (rate i-θ)) _ hh h.unequal_lower_eigen hNorm

def unequalUpperSemigroup : MarkovSemigroup (interiorStrictChamber (Ioi 0) (n+1)) where
  kernel := h.unequalUpperKernel
  isMarkov := h.unequal_upperNormalizer_semigroup.2.2.1
  zero := h.unequal_upperNormalizer_semigroup.2.1
  add := h.unequal_upperNormalizer_semigroup.2.2.2

end commonTwoLevelAssumptions
end MatrixBMDrift
