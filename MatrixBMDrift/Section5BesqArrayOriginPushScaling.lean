module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaParts

/-! Exact BESQ scaling of the actual bracket-weighted local-time curvature.
This is an analytic ingredient for origin push estimates; it does not assume
or assert a uniform rescaled Gibbs contact-density bound. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

lemma softAbsoluteCurvature_positive_dilation (c ε z : ℝ) (hc : 0 < c) :
    softAbsoluteCurvature (c*ε) (c*z)=c⁻¹*softAbsoluteCurvature ε z := by
  unfold softAbsoluteCurvature
  rw [show (c*z)^2+(c*ε)^2=c^2*(z^2+ε^2) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  by_cases hr : Real.sqrt (z^2+ε^2)=0
  · simp [hr]
  · field_simp [hc.ne',hr]

/-- Half the curvature times the literal BESQ gap bracket density
`4x+4y`; this is exactly the local-time integrand in the supplied array. -/
def besqGapHalfCurvatureCost (ε x y : ℝ) : ℝ :=
  (1/2:ℝ)*softAbsoluteCurvature ε (x-y)*(4*x+4*y)

lemma besqGapHalfCurvatureCost_nonneg (ε : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ besqGapHalfCurvatureCost ε x y := by
  exact mul_nonneg (mul_nonneg (by norm_num) (softAbsoluteCurvature_nonneg _ _)) (by positivity)

/-- Spatial BESQ dilation cancels exactly between curvature and bracket.
A finite rescaled contact expectation therefore costs time, not `1/time`. -/
theorem besqGapHalfCurvatureCost_dilation (c ε x y : ℝ) (hc : 0 < c) :
    besqGapHalfCurvatureCost (c*ε) (c*x) (c*y)=besqGapHalfCurvatureCost ε x y := by
  unfold besqGapHalfCurvatureCost
  rw [show c*x-c*y=c*(x-y) by ring,softAbsoluteCurvature_positive_dilation c ε (x-y) hc]
  field_simp [hc.ne']

/-- Exact transport of the half-curvature expectation under a dilated array
law. No self-similarity or rescaled-density hypothesis is inserted. -/
theorem lintegral_besqGapHalfCurvatureCost_map_dilation
    {n : ℕ} (M : Measure (HalfArray n)) (i j : Particle n)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost (c*ε) (x i.1 i.2) (x j.1 j.2))
      ∂M.map (fun x => c • x)) =
    ∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x j.1 j.2)) ∂M := by
  have hi : Measurable (fun x : HalfArray n => x i.1 i.2) :=
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  have hj : Measurable (fun x : HalfArray n => x j.1 j.2) :=
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  have hf : Measurable (fun x : HalfArray n =>
      ENNReal.ofReal (besqGapHalfCurvatureCost (c*ε) (x i.1 i.2) (x j.1 j.2))) := by
    apply Measurable.ennreal_ofReal
    unfold besqGapHalfCurvatureCost
    exact (measurable_const.mul ((continuous_softAbsoluteCurvature _ (mul_pos hc hε)).measurable.comp
      (hi.sub hj))).mul ((measurable_const.mul hi).add (measurable_const.mul hj))
  have hsm : Measurable (fun x : HalfArray n => c • x) := by fun_prop
  rw [lintegral_map hf hsm]
  apply lintegral_congr
  intro x
  exact congrArg ENNReal.ofReal (besqGapHalfCurvatureCost_dilation c ε (x i.1 i.2) (x j.1 j.2) hc)

/-- The literal time-rescaled occupation on a shell picks up exactly one
factor of its time scale. This is the required geometric-shell exponent. -/
theorem integral_besqGapHalfCurvatureCost_space_time_dilation
    (X Y : ℝ → ℝ) (c ε s t : ℝ) (hc : 0 < c) :
    (∫ r in c*s..c*t, besqGapHalfCurvatureCost (c*ε) (c*X (r/c)) (c*Y (r/c))) =
      c*(∫ u in s..t, besqGapHalfCurvatureCost ε (X u) (Y u)) := by
  simp_rw [besqGapHalfCurvatureCost_dilation c ε _ _ hc]
  have hh := intervalIntegral.integral_comp_div (a := c*s) (b := c*t)
    (fun u => besqGapHalfCurvatureCost ε (X u) (Y u)) hc.ne'
  simpa only [mul_div_cancel_left₀ _ hc.ne',smul_eq_mul] using hh

end MatrixBMDrift
