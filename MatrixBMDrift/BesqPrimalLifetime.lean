module

public import MatrixBMDrift.BesqKilledDualFamily
public import MatrixBMDrift.WideBesqBackwardLaplace
public import MatrixBMDrift.MarkovHistory
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The actual scalar wide BESQ family on the same exhaustion as its dual.
The stopped-lifetime transition agrees with the explicit conservative law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- Choose the genuine primal lifetime family on the dual's exhaustion. -/
def wideBesqPrimalLifetimeFamily {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    ConstructedBesqLifetimeKernelFamily (fun z => 2*z)
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
      (wideBesqDualExhaustion hν hθ) :=
  Classical.choice (exists_lifetimeScalarKernelFamily_of_regular
    constructedScalarBrownian_isBrownianReal constructedScalarFiltration
    constructedScalarBrownian_adapted constructedScalarBrownian_indep_past
    (fun N _ hN => constructedScalarFiltration_null_initial N hN)
    (wideBesq_regularOn hν hθ) zero_lt_one (wideBesqDualExhaustion hν hθ))

theorem wideBesqPrimalLifetimeFamily_alive {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (x : Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂constructedScalarMeasure, ((wideBesqPrimalLifetimeFamily hν hθ).interior x).lifetime ω = ⊤ := by
  have R := wideBesq_regularOn hν hθ
  obtain ⟨hL, hU, _, _⟩ := (entranceZeroNaturalInfinity_wideBessel hν hθ).interlacing_nonregular_bounds R
  exact ((wideBesqPrimalLifetimeFamily hν hθ).interior x).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R
    zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one hL hU

/-- From a positive start the genuine physical exit clock is infinite, and
its source lifetime kernel is exactly the wide BESQ transition. -/
theorem wideBesqPrimalLifetimeFamily_kernel {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (x : Ioi (0 : ℝ)) (t : Time) :
    (wideBesqPrimalLifetimeFamily hν hθ).kernel (wideBesq_regularOn hν hθ) (x,t) =
      (wideBesqMarkovSemigroup ν θ hν hθ).kernel t x.val := by
  let F := (wideBesqPrimalLifetimeFamily hν hθ).interior x
  have hAlive := wideBesqPrimalLifetimeFamily_alive hν hθ x
  have hSurv : ∀ᵐ ω ∂constructedScalarMeasure, ω ∈ {ω | (t : WithTop Time) < F.lifetime ω} := by
    filter_upwards [hAlive] with ω hω
    exact hω ▸ WithTop.coe_lt_top t
  rw [LifetimeScalarKernelFamily.kernel_apply, ScalarInteriorFamily.killedLaw,
    Measure.restrict_eq_self_of_ae_mem hSurv]
  exact (hasMarkovLaw_wideBesqInteriorFamily hν hθ F hAlive).map_eq_kernel
    (ae_of_all _ F.path_initial) t

/-- The pinned source density of the genuine primal lifetime family agrees
pointwise with the explicit wide BESQ formula in the open interval. -/
theorem wideBesqPrimalLifetimeFamily_density {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (x y : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    actualLifetimeRegularDensity (wideBesqPrimalLifetimeFamily hν hθ) (wideBesq_regularOn hν hθ)
        constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
        t x.val y.val = wideBesqDensity ν θ t x.val y.val := by
  let F := wideBesqPrimalLifetimeFamily hν hθ
  let R := wideBesq_regularOn hν hθ
  let p := actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) t x.val
  let q := wideBesqDensity ν θ t x.val
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hP := actualLifetimeRegularDensity_properties F R constructedScalarFiltration_null_initial
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (show (0 : ℝ) < 1 from zero_lt_one) ht
  have hp : Measurable p := (actualLifetimeRegularDensity_measurable F R
    constructedScalarFiltration_null_initial (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (show (0 : ℝ) < 1 from zero_lt_one)).comp
      ((measurable_const (a := (x, (⟨t,ht⟩ : {s : Time // 0 < s})))).prodMk measurable_id)
  have hq : Continuous q := continuous_wideBesqDensity hν θ t x.val
  have hM : μ.withDensity (fun z => ENNReal.ofReal (p z)) =
      μ.withDensity (fun z => ENNReal.ofReal (q z)) := by
    have he := (hP.1 x).2
    change F.kernel R (x,t) = volume.withDensity (fun z => ENNReal.ofReal (p z)) at he
    rw [← restrict_withDensity measurableSet_Ioi, ← he, wideBesqPrimalLifetimeFamily_kernel hν hθ,
      (wideBesqMarkovSemigroup_hasDensity hν hθ x.property.le t ht).2.2, densityOn,
      restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict_of_subset subset_rfl]
  have hae := (withDensity_eq_iff_of_sigmaFinite hp.ennreal_ofReal.aemeasurable
    hq.measurable.ennreal_ofReal.aemeasurable).mp hM
  have hEq : p =ᵐ[μ] q := by
    filter_upwards [hae, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z he hz
    exact (ENNReal.ofReal_eq_ofReal_iff (hP.2.1 x z)
      (wideBesqDensity_pos hν hθ x.property.le hz t ht).le).mp he
  have hcont := actualLifetimeRegularDensity_continuous F R constructedScalarFiltration_null_initial
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (show (0 : ℝ) < 1 from zero_lt_one)
  have hpC : ContinuousOn p (Ioi 0) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hcont.comp
      ((continuous_const (y := (x, (⟨t,ht⟩ : {s : Time // 0 < s})))).prodMk continuous_id)
  exact Measure.eqOn_open_of_ae_eq hEq isOpen_Ioi hpC hq.continuousOn y.property

end MatrixBMDrift
