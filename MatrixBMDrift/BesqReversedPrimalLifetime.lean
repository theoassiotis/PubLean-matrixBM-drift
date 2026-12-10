module

public import MatrixBMDrift.BesqPrimalLifetime

/-! In the equal-width reflection theorem the upper process is the dual.
Its lower scalar process is the genuine wide BESQ primal, after applying
Siegmund duality twice. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- Applying the Siegmund drift transform twice recovers the wide-BESQ drift. -/
theorem wideBesq_doubleDual_drift (ν θ : ℝ) :
    wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ) =
      fun z => deriv (fun y : ℝ => 2*y) z - wideBesqDualDrift ν θ z := by
  funext z
  unfold wideBesqDualDrift
  ring

/-- In the equal-width orientation this is the lower scalar lifetime family. -/
def wideBesqPrimalAsDualFamily {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    ConstructedBesqLifetimeKernelFamily (fun z => 2*z)
      (fun z => deriv (fun y : ℝ => 2*y) z - wideBesqDualDrift ν θ z)
      (wideBesqDualExhaustion hν hθ) :=
  wideBesq_doubleDual_drift ν θ ▸ wideBesqPrimalLifetimeFamily hν hθ

theorem wideBesqDual_lower_nonentrance {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    scalarFellerLowerN (fun z => 2*z) (wideBesqDualDrift ν θ) (Ioi 0) 1 (1/2) 1 = ∞ := by
  have h := (entranceZeroNaturalInfinity_wideBessel hν hθ).interlacing_nonregular_bounds
    (wideBesq_regularOn hν hθ)
  unfold wideBesqDualDrift
  simpa only [show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num] using h.2.2.1

private theorem actualLifetimeRegularDensity_cast_drift {a b d : ℝ → ℝ} {c k : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (he : b = d) (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (R' : ScalarDiffusionRegularOn a d (Ioi 0))
    (hc : c ∈ Ioi 0) (hk : 0 < k) (t : Time) (x y : ℝ) :
    actualLifetimeRegularDensity (he ▸ F : ConstructedBesqLifetimeKernelFamily a d E) R'
        constructedScalarFiltration_null_initial hc hk t x y =
      actualLifetimeRegularDensity F R constructedScalarFiltration_null_initial hc hk t x y := by
  subst d
  rfl

/-- The equal-width lower source density is exactly the explicit wide BESQ
transition on interior starts and endpoints. -/
theorem wideBesqPrimalAsDualFamily_density {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (x y : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    actualLifetimeRegularDensity (wideBesqPrimalAsDualFamily hν hθ)
        (wideBesqDual_regularOn hν hθ).dual constructedScalarFiltration_null_initial zero_lt_one
        (show (0 : ℝ) < 1 / ((2*1)*(1/2)) by norm_num) t x.val y.val =
      wideBesqDensity ν θ t x.val y.val := by
  have he := actualLifetimeRegularDensity_cast_drift (wideBesq_doubleDual_drift ν θ)
    (wideBesqPrimalLifetimeFamily hν hθ) (wideBesq_regularOn hν hθ)
    (wideBesqDual_regularOn hν hθ).dual zero_lt_one (show (0 : ℝ) < 1 by norm_num) t x.val y.val
  have ht' := wideBesqPrimalLifetimeFamily_density hν hθ x y ht
  simpa only [wideBesqPrimalAsDualFamily, show (1 : ℝ) / ((2*1)*(1/2)) = 1 by norm_num] using he.trans ht'

end MatrixBMDrift
