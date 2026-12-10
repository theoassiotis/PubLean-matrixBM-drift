module

public import MatrixBMDrift.Section4GeneralScalarRegularity
public import MatrixBMDrift.BesqKilledDualFamily

/-! Actual general primal and dual scalar lifetime families on one Brownian
basis and one deterministic spatial exhaustion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The shared exhaustion, based at one, is chosen from the checked scalar producer. -/
def scalarExhaustion : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ) :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular h.dual_regularOn zero_lt_one).choose

/-- The genuine general dual family, jointly measurable in all positive starts. -/
def scalarDualFamily : ConstructedBesqLifetimeKernelFamily D.a
    (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) h.scalarExhaustion :=
  (exists_constructed_lifetimeScalarKernelFamily_of_regular h.dual_regularOn zero_lt_one).choose_spec.some

/-- The genuine general primal family uses the same exhaustion as the dual. -/
def scalarPrimalFamily : ConstructedBesqLifetimeKernelFamily D.a
    (wideDrift D.a D.b (D.eigenfunction θ)) h.scalarExhaustion :=
  Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration
    constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    h.primal_regularOn zero_lt_one h.scalarExhaustion)

/-- Neither endpoint is reached by the actual general primal family. -/
theorem scalarPrimalFamily_alive (x : Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂constructedScalarMeasure,
      (h.scalarPrimalFamily.interior x).lifetime ω = ⊤ := by
  obtain ⟨hL,hU,_,_⟩ := h.primal_boundary.interlacing_nonregular_bounds h.primal_regularOn
  exact (h.scalarPrimalFamily.interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top
    h.primal_regularOn zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one hL hU

/-- The induced normalization of the dual scale has a positive factor. -/
theorem dualScaleFactor_pos : 0 < 1 / (D.a 1 * 1) :=
  one_div_pos.mpr (mul_pos (h.primal_regularOn.positive 1 zero_lt_one) zero_lt_one)

/-- The general dual has no finite upper explosion. -/
theorem scalarDualFamily_upper_nonarrival :
    scalarFellerUpperSigma D.a
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x)
      (Ioi 0) 1 (1 / (D.a 1 * 1)) 1 = ⊤ :=
  (h.primal_boundary.interlacing_nonregular_bounds h.primal_regularOn).2.2.2

/-- Every finite endpoint of the actual dual lifetime is the absorbing zero state. -/
theorem scalarDualFamily_finite_endpoint (x : Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      (h.scalarDualFamily.interior x).lifetime ω = (L : WithTop Time) →
        (h.scalarDualFamily.interior x).endpoint ω = 0 :=
  finite_lifetime_endpoint_eq_zero_of_upper_nonarrival (h.scalarDualFamily.interior x)
    h.dual_regularOn zero_lt_one h.dualScaleFactor_pos zero_lt_one
    h.scalarDualFamily_upper_nonarrival

end commonTwoLevelAssumptions
end MatrixBMDrift
