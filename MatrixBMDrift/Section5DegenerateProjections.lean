module

public import MatrixBMDrift.Section5DegenerateLinks
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedEqualDoobLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedUnequalDoobLaw

/-! Actual equal and unequal harmonic Doob projection inputs for Section 5.1. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
variable {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))

instance degenerateEqualActualFibre_isSFinite (n : ℕ) :
    IsSFiniteKernel (physicalWeightedFibreKernel (isOpen_Ioi (a := (0 : ℝ))) (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1)))) :=
  physicalWeightedFibreKernel_isSFinite (isOpen_Ioi (a := (0 : ℝ))) (isClosed_equalInterlacing (n+1))
    actualPhysicalDualSpeed_ne_top

instance degenerateUnequalActualFibre_isSFinite (n : ℕ) :
    IsSFiniteKernel (physicalWeightedFibreKernel (isOpen_Ioi (a := (0 : ℝ))) (isClosed_unequalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a b 1 1)) :=
  physicalWeightedFibreKernel_isSFinite (isOpen_Ioi (a := (0 : ℝ))) (isClosed_unequalInterlacing (n+1))
    actualPhysicalDualSpeed_ne_top

/-- The exact original primal Doob kernel survives the double-dual coefficient cast. -/
theorem degenerate_primalAsDualDoob_eq (n : ℕ) (t : Time)
    (hk : 0 < 1 / (a 1 * (1 / (a 1 * 1)))) :
    actualFellerKMDoobKernel (n := n+1) (degeneratePrimalAsDualFamily R) R.dual.dual
      constructedScalarFiltration_null_initial (by norm_num) hk t 1 (degeneratePrimalWeight a b n) =
      degeneratePrimalDoobKernel R n t := by
  ext x : 1
  have hL := actualFellerKMDoobKernel_apply (degeneratePrimalAsDualFamily R) R.dual.dual
    constructedScalarFiltration_null_initial (by norm_num) hk t 0
    (degeneratePrimalWeight a b n) (measurable_degeneratePrimalWeight a b n) x
  have hR := actualFellerKMDoobKernel_apply (degeneratePrimalFamily R) R
    constructedScalarFiltration_null_initial (by norm_num) (show (0 : ℝ) < 1 from by norm_num) t 0
    (degeneratePrimalWeight a b n) (measurable_degeneratePrimalWeight a b n) x
  simp only [fellerDoobEigenvalue_zero_rate] at hL hR
  change _ = actualFellerKMDoobKernel (degeneratePrimalFamily R) R
    constructedScalarFiltration_null_initial (by norm_num) (show (0 : ℝ) < 1 from by norm_num)
    t 1 (degeneratePrimalWeight a b n) x
  rw [hL,hR,degenerate_primalAsDualKM_eq]
  rfl


/-- Harmonicity in the literal coefficient presentation required by equal coupling. -/
theorem degenerate_equal_lower_eigen (hE : EntranceZeroNaturalInfinity a b) (n : ℕ)
    (t : Time) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    (∫⁻ y, degeneratePrimalWeight a b n y
      ∂actualFellerKMKernel (degeneratePrimalAsDualFamily R) R.dual.dual
        constructedScalarFiltration_null_initial (by norm_num)
        (one_div_pos.mpr (mul_pos (R.dual.positive 1 (by norm_num)) (degenerate_dualScale_pos R))) t x) =
      fellerDoobEigenvalue 0 t * degeneratePrimalWeight a b n x := by
  rw [degenerate_primalAsDualKM_eq, fellerDoobEigenvalue_zero_rate, one_mul]
  exact (degenerateWeights_harmonic R hE n).1 t x

theorem degenerate_unequal_lower_eigen (hE : EntranceZeroNaturalInfinity a b) (n : ℕ)
    (t : Time) (x : interiorStrictChamber (Ioi 0) (n+1)) :
    (∫⁻ y, degenerateDualWeight a b n y
      ∂actualFellerKMKernel (degenerateDualFamily R) R.dual
        constructedScalarFiltration_null_initial (by norm_num) (degenerate_dualScale_pos R) t x) =
      fellerDoobEigenvalue 0 t * degenerateDualWeight a b n x := by
  rw [fellerDoobEigenvalue_zero_rate, one_mul]
  exact (degenerateWeights_harmonic R hE n).2 t x

theorem degenerate_equal_normalizer (n : ℕ) :
    kernelNormalizer (physicalWeightedFibreKernel R.dual.isOpen (isClosed_equalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a (fun z => deriv a z-b z) 1 (1/(a 1*1))))
      (degeneratePrimalWeight a b n ∘ liveYProjection) = degenerateDualWeight a b n := by
  rw [← degenerateSpeed_eq_actual R]
  rfl

theorem degenerate_unequal_normalizer (n : ℕ) :
    kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
      (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
      (degenerateDualWeight a b n ∘ liveYProjection) = degeneratePrimalWeight a b (n+1) := by
  rw [← degenerateScale_eq_actual]
  rfl

/-- Actual harmonic pair transition for Proposition 5.5. -/
def degenerateEqualPairKernel (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) (t : Time) :
    Kernel (DegenerateEqualPair n) (DegenerateEqualPair n) :=
  actualEqualFellerYDoobKernel (degenerateDualFamily R) (degeneratePrimalAsDualFamily R)
    R.dual constructedScalarFiltration_null_initial (by norm_num) (degenerate_dualScale_pos R)
    (by norm_num) (hE.interlacing_nonregular_bounds R).2.2.1
    (hE.interlacing_nonregular_bounds R).2.2.2 t 1 (degeneratePrimalWeight a b n)

/-- Actual harmonic pair transition for Proposition 5.4. -/
def degenerateUnequalPairKernel (hE : EntranceZeroNaturalInfinity a b) (n : ℕ) (t : Time) :
    Kernel (DegenerateUnequalPair n) (DegenerateUnequalPair n) :=
  actualUnequalFellerYDoobKernel (degeneratePrimalFamily R) (degenerateDualFamily R)
    R constructedScalarFiltration_null_initial (by norm_num) (by norm_num) (by norm_num)
    (hE.interlacing_nonregular_bounds R).1 (hE.interlacing_nonregular_bounds R).2.1
    t 1 (degenerateDualWeight a b n)

/-- Normalized equal harmonic intertwining with the literal recursive weights. -/
theorem degenerateEqual_weightedDoob_intertwining (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (t : Time) :
    IsMarkovKernel (degenerateEqualLink a b n) ∧
    IsMarkovKernel ((degenerateDualSemigroup R hE n).kernel t) ∧
    IsMarkovKernel (degenerateEqualPairKernel R hE n t) ∧
    degenerateEqualLink a b n ∘ₖ (degenerateDualSemigroup R hE n).kernel t =
      degenerateEqualPairKernel R hE n t ∘ₖ degenerateEqualLink a b n := by
  have hb := hE.interlacing_nonregular_bounds R
  have h := actualFellerEqualWeightedDoob_intertwining
    (degenerateDualFamily R) (degeneratePrimalAsDualFamily R) R.dual
    constructedScalarFiltration_null_initial (by norm_num) (degenerate_dualScale_pos R)
    (by norm_num) hb.2.2.1 hb.2.2.2 t 0 (degeneratePrimalWeight a b n)
    (measurable_degeneratePrimalWeight a b n) (degeneratePrimalWeight_pos_finite R hE n)
    (degenerate_equal_lower_eigen R hE n t)
    (by rw [degenerate_equal_normalizer R]; exact degenerateDualWeight_pos_finite R hE n)
  simpa only [← degenerateEqualLink_eq_actual R n, degenerate_equal_normalizer R,
    fellerDoobEigenvalue_zero_rate, degenerateDualSemigroup, degenerateDualDoobKernel,
    degenerateEqualPairKernel] using h

/-- Normalized unequal harmonic intertwining with the literal recursive weights. -/
theorem degenerateUnequal_weightedDoob_intertwining (hE : EntranceZeroNaturalInfinity a b)
    (n : ℕ) (t : Time) :
    IsMarkovKernel (degenerateUnequalLink a b n) ∧
    IsMarkovKernel ((degeneratePrimalSemigroup R hE (n+1)).kernel t) ∧
    IsMarkovKernel (degenerateUnequalPairKernel R hE n t) ∧
    degenerateUnequalLink a b n ∘ₖ (degeneratePrimalSemigroup R hE (n+1)).kernel t =
      degenerateUnequalPairKernel R hE n t ∘ₖ degenerateUnequalLink a b n := by
  have hb := hE.interlacing_nonregular_bounds R
  have h := actualFellerUnequalWeightedDoob_intertwining
    (degeneratePrimalFamily R) (degenerateDualFamily R) R
    constructedScalarFiltration_null_initial (by norm_num) (by norm_num)
    (by norm_num) hb.1 hb.2.1 t 0 (degenerateDualWeight a b n)
    (measurable_degenerateDualWeight a b n) (degenerateDualWeight_pos_finite R hE n)
    (degenerate_unequal_lower_eigen R hE n t)
    (by rw [degenerate_unequal_normalizer R]; exact degeneratePrimalWeight_pos_finite R hE (n+1))
  simpa only [← degenerateUnequalLink_eq_actual a b n, degenerate_unequal_normalizer R,
    fellerDoobEigenvalue_zero_rate, degeneratePrimalSemigroup, degeneratePrimalDoobKernel,
    degenerateUnequalPairKernel] using h

end MatrixBMDrift
