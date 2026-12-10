module

public import InfiniteDyson.RestartDysonCoordinateConcentrationGradient
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine exponential jets and their nonpositive Dyson generator,
for the matrix-free proof of the source Gaussian concentration estimate (6.6). -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open InterlacingDiffusions.Analysis
open scoped ENNReal NNReal Topology BigOperators
namespace InfiniteDyson
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponentiating genuine separate C¹,² jets needs no mixed derivative. -/
def concentrationExpJets {U : Set (ℝ × E)} {f : ℝ → E → ℝ} (J : C12JetsOn U f) :
    C12JetsOn U (fun t x => Real.exp (f t x)) where
  time t x := Real.exp (f t x) * J.time t x
  space t x := Real.exp (f t x) • J.space t x
  hessian t x := Real.exp (f t x) • J.hessian t x +
    (Real.exp (f t x) • J.space t x).smulRight (J.space t x)
  continuous_value := (Real.continuous_exp.comp_continuousOn J.continuous_value)
  continuous_time := (Real.continuous_exp.comp_continuousOn J.continuous_value).mul J.continuous_time
  continuous_space := (Real.continuous_exp.comp_continuousOn J.continuous_value).smul J.continuous_space
  continuous_hessian := by
    have hb : Continuous (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) => p.1.smulRight p.2) :=
      isBoundedBilinearMap_smulRight.continuous
    exact ((Real.continuous_exp.comp_continuousOn J.continuous_value).smul J.continuous_hessian).add
      (hb.comp_continuousOn (((Real.continuous_exp.comp_continuousOn J.continuous_value).smul J.continuous_space).prodMk J.continuous_space))
  hasDerivAt_time t x hx := (J.hasDerivAt_time t x hx).exp
  hasFDerivAt_space t x hx := (J.hasFDerivAt_space t x hx).exp
  hasFDerivAt_hessian t x hx :=
    (J.hasFDerivAt_space t x hx).exp.smul (J.hasFDerivAt_hessian t x hx)

/-- The affine compensated backward test before exponentiation. -/
def concentrationCompensatedJets {U : Set (ℝ × E)} {f : ℝ → E → ℝ}
    (J : C12JetsOn U f) (θ L : ℝ) :
    C12JetsOn U (fun t x => θ * f t x - θ ^ 2 * L ^ 2 * t / 2) where
  time t x := θ * J.time t x - θ ^ 2 * L ^ 2 / 2
  space t x := θ • J.space t x
  hessian t x := θ • J.hessian t x
  continuous_value := (continuousOn_const.mul J.continuous_value).sub
    (((continuousOn_const.mul continuousOn_const).mul continuous_fst.continuousOn).div_const 2)
  continuous_time := by
    have h := ((continuousOn_const : ContinuousOn (fun _ : ℝ × E => θ) U).mul J.continuous_time).sub
      (continuousOn_const : ContinuousOn (fun _ : ℝ × E => θ ^ 2 * L ^ 2 / 2) U)
    exact h.congr (fun p _ => rfl)
  continuous_space := by
    have h := (continuousOn_const : ContinuousOn (fun _ : ℝ × E => θ) U).smul J.continuous_space
    exact h.congr (fun p _ => rfl)
  continuous_hessian := by
    have h := (continuousOn_const : ContinuousOn (fun _ : ℝ × E => θ) U).smul J.continuous_hessian
    exact h.congr (fun p _ => rfl)
  hasDerivAt_time t x hx := by
    convert ((J.hasDerivAt_time t x hx).const_mul θ).sub
      (((hasDerivAt_id t).const_mul (θ ^ 2 * L ^ 2)).div_const 2) using 1
    · ext s; rfl
    · simp
  hasFDerivAt_space t x hx := (J.hasFDerivAt_space t x hx).const_mul θ |>.sub_const _
  hasFDerivAt_hessian t x hx := (J.hasFDerivAt_hessian t x hx).const_smul θ

/-- The actual generator identity for an exponential of a compensated
zero-generator backward test, retaining every coordinate variance. -/
theorem finiteDysonBackwardGenerator_concentrationExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f)
    (β θ L r : ℝ) (y : ι → ℝ)
    (hgen : finiteDysonBackwardGenerator J β r y = 0) :
    finiteDysonBackwardGenerator (concentrationExpJets (concentrationCompensatedJets J θ L)) β r y =
      Real.exp (θ * f r y - θ ^ 2 * L ^ 2 * r / 2) * (θ ^ 2 / 2) *
        ((∑ i, J.partial i r y ^ 2) - L ^ 2) := by
  simp only [finiteDysonBackwardGenerator, concentrationExpJets, concentrationCompensatedJets,
    C12JetsOn.partial, C12JetsOn.secondPartial, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  simp only [finiteDysonBackwardGenerator, C12JetsOn.partial, C12JetsOn.secondPartial] at hgen
  let e := Real.exp (θ * f r y - θ ^ 2 * L ^ 2 * r / 2)
  have hs₁ : (∑ i, e * (θ * J.space r y (Pi.single i 1)) * (β / 2 * finiteVectorDrift y i)) =
      e * θ * ∑ i, J.space r y (Pi.single i 1) * (β / 2 * finiteVectorDrift y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hs₂ : (∑ i, (e * (θ * J.hessian r y (Pi.single i 1) (Pi.single i 1)) +
      e * (θ * J.space r y (Pi.single i 1)) * (θ * J.space r y (Pi.single i 1)))) =
      e * θ * (∑ i, J.hessian r y (Pi.single i 1) (Pi.single i 1)) +
        e * θ ^ 2 * (∑ i, J.space r y (Pi.single i 1) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  change e * (θ * J.time r y - θ ^ 2 * L ^ 2 / 2) + _ + (1/2:ℝ) * _ = _
  rw [hs₁, hs₂]
  linear_combination (e * θ) * hgen

/-- A squared-gradient cap makes the compensated exponential a
nonpositive-generator test, with dimension-free compensation. -/
theorem finiteDysonBackwardGenerator_concentrationExp_nonpos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ℝ × (ι → ℝ))} {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f)
    (β θ L r : ℝ) (y : ι → ℝ)
    (hgen : finiteDysonBackwardGenerator J β r y = 0)
    (hgrad : (∑ i, J.partial i r y ^ 2) ≤ L ^ 2) :
    finiteDysonBackwardGenerator (concentrationExpJets (concentrationCompensatedJets J θ L)) β r y ≤ 0 := by
  rw [finiteDysonBackwardGenerator_concentrationExp J β θ L r y hgen]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (by positivity)) (sub_nonpos.mpr hgrad)

end
end InfiniteDyson
