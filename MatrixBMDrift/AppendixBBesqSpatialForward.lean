module

public import MatrixBMDrift.AppendixBArrayEntrance
public import MatrixBMDrift.BesselBoundaries

/-! The scalar forward transfers of the alternating BESQ array.
The equal link uses the speed factor and the unequal link uses the negative
scale factor, with the same normalization as the Gibbs determinant product. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- The scalar weight on a physical row of the equal transition. -/
def besqArrayEqualWeight (ν ρ θ : ℝ) (x : ℝ) : ℝ :=
  besselPhi ν θ x * besselPhi ν ρ x *
    speedDensity (fun u => 2*u) (fun _ => 2*(ν+1)) x

/-- The scalar scale weight before the minus sign of the unequal transition. -/
def besqArrayUnequalWeight (ν θ : ℝ) (x : ℝ) : ℝ :=
  (besselPhi ν θ x)⁻¹ ^ 2 *
    scaleDensity (fun u => 2*u) (fun _ => 2*(ν+1)) x

/-- Scalar generalized eigenfunction at a primal array level. -/
def besqArrayRatio (ν r θ : ℝ) (x : ℝ) : ℝ :=
  besselPhi ν r x / besselPhi ν θ x

/-- The equal forward integral on the positive scalar carrier.
The weak threshold at the terminal coordinate has the same Lebesgue integral. -/
def besqArrayEqualForward (ν ρ θ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Ioo (0:ℝ) y, f x * besqArrayEqualWeight ν ρ θ x

/-- The real component of the unequal forward integral. The separate
virtual particle contributes a constant one. -/
def besqArrayUnequalForward (ν θ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Ioo (0:ℝ) y, f x * -besqArrayUnequalWeight ν θ x

/-- Unnormalized form of the scale-speed flux identity for the literal
equal-width array weight paired with the adjacent unequal-width weight. -/
theorem besqArrayEqualForward_ratio_flux {ν r ρ θ y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayRatio ν r ρ x * besqArrayEqualWeight ν ρ θ x)
      (Ioo 0 y) ∧
    (r-θ) * besqArrayEqualForward ν ρ θ (besqArrayRatio ν r ρ) y *
        besqArrayUnequalWeight ν θ y = deriv (besqArrayRatio ν r θ) y := by
  let a : ℝ → ℝ := fun z => 2*z
  let b : ℝ → ℝ := fun _ => 2*(ν+1)
  let U := besselPhi ν r
  let V := besselPhi ν θ
  let c := V 1 ^ 2
  have hc : 0 < c := sq_pos_of_pos (besselPhi_pos hν hθ (by norm_num))
  have hU (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 < U x := besselPhi_pos hν hr hx.le
  have hV (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 < V x := besselPhi_pos hν hθ hx.le
  have H := entrance_eigenfunctionRatio_integral (a := a) (b := b) (u := U) (v := V)
    (by dsimp [a]; fun_prop) continuousOn_const
    (fun z hz => mul_pos (by norm_num) hz)
    ((contDiff_besselPhi hν r).contDiffOn.of_le (by simp))
    ((contDiff_besselPhi hν θ).contDiffOn.of_le (by simp)) hU hV
    ((besselPhi_monotone hν hr).mono (fun _ hz => hz.le))
    ((besselPhi_monotone hν hθ).mono (fun _ hz => hz.le))
    hr hθ (fun x _ => diffusionGenerator_besselPhi hν r x)
    (fun x _ => diffusionGenerator_besselPhi hν θ x) (entranceZeroNaturalInfinity_bessel hν) hy
  have hEq (x : ℝ) (hx : x ∈ Ioo (0:ℝ) y) :
      besqArrayRatio ν r ρ x * besqArrayEqualWeight ν ρ θ x =
        c * ((U x / V x) * speedDensity a (wideDrift a b V) x) := by
    have hxP : 0 < x := hx.1
    change besselPhi ν r x / besselPhi ν ρ x *
      (besselPhi ν θ x * besselPhi ν ρ x * speedDensity a b x) = _
    rw [speedDensity_wideBessel hν hθ hxP, speedDensity_bessel hxP]
    dsimp only [c, U, V]
    field_simp [(besselPhi_pos hν hρ hxP.le).ne', (besselPhi_pos hν hθ hxP.le).ne',
      (besselPhi_pos hν hθ (show 0 ≤ (1:ℝ) by norm_num)).ne']
  have hs : scaleDensity a (wideDrift a b V) y = c * besqArrayUnequalWeight ν θ y := by
    rw [scaleDensity_wideBessel hν hθ hy, besqArrayUnequalWeight, scaleDensity_bessel hy]
    dsimp only [c,V]
    ring
  constructor
  · apply (H.1.const_mul c).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hEq x hx).symm
  · have hflux := H.2.2
    change (r - θ) * (∫ x in Ioo (0:ℝ) y,
      (U x / V x) * speedDensity a (wideDrift a b V) x) =
      deriv (besqArrayRatio ν r θ) y / scaleDensity a (wideDrift a b V) y at hflux
    have hflux' := (eq_div_iff (scaleDensity_ne_zero a (wideDrift a b V) y)).mp hflux
    unfold besqArrayEqualForward
    rw [setIntegral_congr_fun measurableSet_Ioo hEq, integral_const_mul, ← hflux', hs]
    ring

private theorem besqArrayRatio_deriv_intervalIntegrable {ν r θ y : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hy : 0 < y) :
    IntervalIntegrable (deriv (besqArrayRatio ν r θ)) volume 0 y := by
  have hU : ContDiff ℝ 1 (besselPhi ν r) := (contDiff_besselPhi hν r).of_le (by simp)
  have hV : ContDiff ℝ 1 (besselPhi ν θ) := (contDiff_besselPhi hν θ).of_le (by simp)
  have hV0 (x : ℝ) (hx : x ∈ uIcc (0:ℝ) y) : besselPhi ν θ x ≠ 0 := by
    rw [uIcc_of_le hy.le] at hx
    exact (besselPhi_pos hν hθ hx.1).ne'
  have hc : ContinuousOn (fun x =>
      (deriv (besselPhi ν r) x * besselPhi ν θ x -
        besselPhi ν r x * deriv (besselPhi ν θ) x) / (besselPhi ν θ x)^2)
      (uIcc 0 y) :=
    (((hU.continuous_deriv_one.continuousOn.mul hV.continuous.continuousOn).sub
      (hU.continuous.continuousOn.mul hV.continuous_deriv_one.continuousOn)).div
      (hV.continuous.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hV0 x hx)))
  apply ContinuousOn.intervalIntegrable
  apply hc.congr
  intro x hx
  exact deriv_div (hU.differentiable (by simp) x) (hV.differentiable (by simp) x) (hV0 x hx)

/-- The two forward links send an earlier Bessel ratio to the difference
between its next-level ratio and the new virtual function one. In particular
the singular scale weight is integrable after the speed integration. -/
theorem besqArrayForward_ratio {ν r ρ θ y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hrθ : r < θ) (hy : 0 < y) :
    IntegrableOn (fun x => besqArrayEqualForward ν ρ θ (besqArrayRatio ν r ρ) x *
      -besqArrayUnequalWeight ν θ x) (Ioo 0 y) ∧
    besqArrayUnequalForward ν θ
        (besqArrayEqualForward ν ρ θ (besqArrayRatio ν r ρ)) y =
      (besqArrayRatio ν r θ y - 1) / (θ-r) := by
  have hi := besqArrayRatio_deriv_intervalIntegrable (r := r) hν hθ hy
  have hig : IntegrableOn (deriv (besqArrayRatio ν r θ)) (Ioo (0:ℝ) y) := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact hi.1
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) y) :
      besqArrayEqualForward ν ρ θ (besqArrayRatio ν r ρ) x *
        -besqArrayUnequalWeight ν θ x =
      (θ-r)⁻¹ * deriv (besqArrayRatio ν r θ) x := by
    rw [← (besqArrayEqualForward_ratio_flux hν hr hρ hθ hx.1).2]
    field_simp [sub_ne_zero.mpr hrθ.ne, sub_ne_zero.mpr hrθ.ne']
    ring
  have hf := intervalIntegral.integral_deriv_eq_sub
      (f := besqArrayRatio ν r θ) (fun x hx => by
        rw [uIcc_of_le hy.le] at hx
        exact (((contDiff_besselPhi hν r).differentiable (by simp) x).div
          ((contDiff_besselPhi hν θ).differentiable (by simp) x)
          (besselPhi_pos hν hθ hx.1).ne')) hi
  rw [intervalIntegral.integral_of_le hy.le, integral_Ioc_eq_integral_Ioo] at hf
  have h0 : besqArrayRatio ν r θ 0 = 1 := by
    unfold besqArrayRatio
    rw [besselPhi_zero_start, besselPhi_zero_start]
    have hg := Real.Gamma_pos_of_pos (show 0 < ν+1 by linarith)
    exact div_self (one_div_pos.mpr (mul_pos
      (Real.rpow_pos_of_pos (by norm_num) _) hg)).ne'
  constructor
  · apply (hig.const_mul (θ-r)⁻¹).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (he x hx).symm
  · unfold besqArrayUnequalForward
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul, hf, h0]
    ring

end MatrixBMDrift.AppendixB
