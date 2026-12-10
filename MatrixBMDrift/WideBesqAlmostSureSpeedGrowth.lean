module
public import MatrixBMDrift.WideBesselCoefficients

/-! # Sublinear drift estimates for continuous-time speed interpolation

These estimates are analytic consequences of the checked Bessel Riccati identity.
They do not assume a stochastic differential equation representation.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace MatrixBMDrift

/-- The Bessel quotient estimate needed for the square-root growth of the wide
BESQ drift follows directly from nonnegativity of its logarithmic slope derivative. -/
theorem wideBesq_speed_quotient_squared_le {ν z : ℝ} (hν : 0≤ν) (hz : 0≤z) :
    z*(besselQuotient ν z)^2≤1 := by
  have h := deriv_besselLogSlope_nonneg hν hz
  rw [deriv_besselLogSlope hν hz] at h
  have hq := besselQuotient_pos hν hz
  nlinarith [mul_nonneg hν hq.le]

theorem wideBesq_speed_logSlope_squared_le {ν z : ℝ} (hν : 0≤ν) (hz : 0≤z) :
    (besselLogSlope ν z)^2≤z := by
  have h := mul_le_mul_of_nonneg_left (wideBesq_speed_quotient_squared_le hν hz) hz
  dsimp [besselLogSlope]
  nlinarith

/-- A global, sharp square-root upper bound on the nonconstant drift term. -/
theorem wideBesq_speed_drift_le_sqrt {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) :
    wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) x ≤
      2*(ν+1)+2*Real.sqrt (2*rate*x) := by
  rw [wideDrift_besselPhi_eq hν]
  have hz : 0≤2*rate*x := by positivity
  have hs := wideBesq_speed_logSlope_squared_le hν hz
  have hr := Real.sq_sqrt hz
  have hp := Real.sqrt_nonneg (2*rate*x)
  nlinarith

/-- The squared drift has linear growth. This is the deterministic estimate
required by the unit-interval L² oscillation argument for source Eq. (16). -/
theorem wideBesq_speed_drift_squared_le {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) :
    (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) x)^2 ≤
      8*(ν+1)^2+16*rate*x := by
  rw [wideDrift_besselPhi_eq hν]
  have hs := wideBesq_speed_logSlope_squared_le hν (show 0≤2*rate*x by positivity)
  nlinarith [sq_nonneg (2*(ν+1)-2*besselLogSlope ν (2*rate*x))]

/-- The wide BESQ drift is nonnegative throughout the nonnegative state space. -/
theorem wideBesq_speed_drift_nonneg {ν rate x : ℝ}
    (hν : 0≤ν) (hrate : 0≤rate) (hx : 0≤x) :
    0≤wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) x := by
  rw [wideDrift_besselPhi_eq hν]
  have hs : 0≤besselLogSlope ν (2*rate*x) :=
    mul_nonneg (by positivity) (besselQuotient_pos hν (by positivity)).le
  linarith

end MatrixBMDrift
