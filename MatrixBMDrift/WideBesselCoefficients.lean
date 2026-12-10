module

public import MatrixBMDrift.BesselAnalysis
public import MatrixBMDrift.Interacting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Elementary coefficient bounds for the wide-sense squared-Bessel diffusion
in arXiv:2107.05028v2, Section 4.3. The analytic inequality below is proved
directly from the defining Bessel series and its recurrence. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MatrixBMDrift

noncomputable def besselQuotient (ν z : ℝ) : ℝ :=
  besselSeries (ν + 1) z / besselSeries ν z

noncomputable def besselLogSlope (ν z : ℝ) : ℝ :=
  z * besselQuotient ν z

private noncomputable def quotientDerivative (ν z : ℝ) : ℝ :=
  ((besselSeries (ν + 2) z / 2) * besselSeries ν z -
    besselSeries (ν + 1) z * (besselSeries (ν + 1) z / 2)) / (besselSeries ν z)^2

private noncomputable def slopeDerivative (ν z : ℝ) : ℝ :=
  1 / 2 - ν * besselQuotient ν z - z * (besselQuotient ν z)^2 / 2

theorem besselQuotient_pos {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    0 < besselQuotient ν z := by
  exact div_pos (besselSeries_pos (by linarith) hz) (besselSeries_pos hν hz)

private theorem hasDerivAt_besselQuotient {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    HasDerivAt (besselQuotient ν) (quotientDerivative ν z) z := by
  convert (hasDerivAt_besselSeries (show 0 ≤ ν + 1 by linarith) z).div
    (hasDerivAt_besselSeries hν z) (besselSeries_pos hν hz).ne' using 1
  · rfl
  · simp only [quotientDerivative, show ν + 1 + 1 = ν + 2 by ring]

private theorem slopeDerivative_eq {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    slopeDerivative ν z = besselQuotient ν z + z * quotientDerivative ν z := by
  have h := besselSeries_recurrence hν z
  have hn := (besselSeries_pos hν hz).ne'
  unfold slopeDerivative besselQuotient quotientDerivative
  field_simp [hn]
  linear_combination besselSeries ν z * h

private theorem hasDerivAt_besselLogSlope {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    HasDerivAt (besselLogSlope ν) (slopeDerivative ν z) z := by
  rw [slopeDerivative_eq hν hz]
  convert (hasDerivAt_id z).mul (hasDerivAt_besselQuotient hν hz) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem deriv_besselLogSlope_le {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    deriv (besselLogSlope ν) z ≤ 1 / 2 := by
  rw [(hasDerivAt_besselLogSlope hν hz).deriv]
  unfold slopeDerivative
  have hq := (besselQuotient_pos hν hz).le
  nlinarith [mul_nonneg hν hq, mul_nonneg hz (sq_nonneg (besselQuotient ν z))]

theorem deriv_besselLogSlope {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    deriv (besselLogSlope ν) z =
      1 / 2 - ν * besselQuotient ν z - z * (besselQuotient ν z)^2 / 2 :=
  (hasDerivAt_besselLogSlope hν hz).deriv

private noncomputable def slopeSecondDerivative (ν z : ℝ) : ℝ :=
  -ν * quotientDerivative ν z - (besselQuotient ν z)^2 / 2 -
    z * besselQuotient ν z * quotientDerivative ν z

private theorem hasDerivAt_slopeDerivative {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    HasDerivAt (slopeDerivative ν) (slopeSecondDerivative ν z) z := by
  have hq := hasDerivAt_besselQuotient hν hz
  convert ((hasDerivAt_const z (1 / 2 : ℝ)).sub (hq.const_mul ν)).sub
    (((hasDerivAt_id z).mul (hq.pow 2)).div_const 2) using 1
  · rfl
  · simp only [slopeSecondDerivative, id_eq, Pi.pow_apply]
    ring

private theorem slopeSecondDerivative_pos_at_zero {ν z : ℝ}
    (hν : 0 ≤ ν) (hz : 0 < z) (hzero : slopeDerivative ν z = 0) :
    0 < slopeSecondDerivative ν z := by
  have hq := besselQuotient_pos hν hz.le
  have heq : besselQuotient ν z + z * quotientDerivative ν z = 0 := by
    rw [← slopeDerivative_eq hν hz.le, hzero]
  have heq₂ : z * slopeSecondDerivative ν z =
      ν * besselQuotient ν z + z * (besselQuotient ν z)^2 / 2 := by
    unfold slopeSecondDerivative
    linear_combination (-ν - z * besselQuotient ν z) * heq
  have hpos : 0 < z * slopeSecondDerivative ν z := by
    rw [heq₂]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hν hq.le)
      (div_pos (mul_pos hz (sq_pos_of_pos hq)) (by norm_num))
  exact (mul_pos_iff_of_pos_left hz).mp hpos

/-- Nonnegativity follows by fencing the derivative at its zero boundary:
at any positive zero its own derivative is strictly positive. -/
theorem deriv_besselLogSlope_nonneg {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    0 ≤ deriv (besselLogSlope ν) z := by
  have hstart : 0 < slopeDerivative ν 0 := by
    rw [slopeDerivative_eq hν (le_refl 0)]
    simpa using besselQuotient_pos hν (le_refl 0)
  have hcont : ContinuousOn (fun x => -slopeDerivative ν x) (Icc 0 z) := by
    intro x hx
    exact (hasDerivAt_slopeDerivative hν hx.1).neg.continuousAt.continuousWithinAt
  have hf (x : ℝ) (hx : x ∈ Ico 0 z) :
      HasDerivWithinAt (fun y => -slopeDerivative ν y)
        (-slopeSecondDerivative ν x) (Ici x) x :=
    (hasDerivAt_slopeDerivative hν hx.1).neg.hasDerivWithinAt
  have hboundary (x : ℝ) (hx : x ∈ Ico 0 z)
      (heq : -slopeDerivative ν x = (0 : ℝ)) : -slopeSecondDerivative ν x < 0 := by
    have hxpos : 0 < x := by
      by_contra hnot
      have hxzero : x = 0 := by linarith [hx.1]
      subst x
      linarith
    exact neg_neg_of_pos (slopeSecondDerivative_pos_at_zero hν hxpos (by linarith))
  have h := image_le_of_deriv_right_lt_deriv_boundary hcont hf
    (B := fun _ => 0) (B' := fun _ => 0) (by linarith)
    (fun x => hasDerivAt_const x 0) hboundary (right_mem_Icc.mpr hz)
  rw [(hasDerivAt_besselLogSlope hν hz).deriv]
  linarith

theorem besselLogSlope_lipschitz {ν x y : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |besselLogSlope ν x - besselLogSlope ν y| ≤ (1 / 2) * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (hz : z ∈ Ici (0 : ℝ)) => (hasDerivAt_besselLogSlope hν hz).differentiableAt)
    (fun z (hz : z ∈ Ici (0 : ℝ)) => show ‖deriv (besselLogSlope ν) z‖ ≤ (1 / 2 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (deriv_besselLogSlope_nonneg hν hz)]
      exact deriv_besselLogSlope_le hν hz)
    (convex_Ici (0 : ℝ)) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem wideDrift_besselPhi_eq {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) :
    wideDrift (fun y => 2 * y) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) x =
      2 * (ν + 1) + 2 * besselLogSlope ν (2 * rate * x) := by
  unfold wideDrift
  rw [deriv_besselPhi hν]
  unfold besselPhi besselLogSlope besselQuotient
  ring

theorem wideDrift_besselPhi_lipschitz {ν rate x y : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) x -
      wideDrift (fun z => 2 * z) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) y| ≤
        (2 * rate) * |x - y| := by
  rw [wideDrift_besselPhi_eq hν, wideDrift_besselPhi_eq hν]
  have heq : 2 * (ν + 1) + 2 * besselLogSlope ν (2 * rate * x) -
      (2 * (ν + 1) + 2 * besselLogSlope ν (2 * rate * y)) =
        2 * (besselLogSlope ν (2 * rate * x) - besselLogSlope ν (2 * rate * y)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * ((1 / 2) * |2 * rate * x - 2 * rate * y|) :=
      mul_le_mul_of_nonneg_left (besselLogSlope_lipschitz hν (by positivity) (by positivity))
        (by norm_num)
    _ = _ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 2 * rate by positivity)]
      ring

private theorem sqrt_two_mul_modulus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (2 * x) - Real.sqrt (2 * y)|^2 ≤ 2 * |x - y| := by
  rw [sq_abs]
  have hx₂ := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
  have hy₂ := Real.sq_sqrt (show 0 ≤ 2 * y by positivity)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := Real.sqrt_le_sqrt (show 2 * x ≤ 2 * y by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * x)) (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := Real.sqrt_le_sqrt (show 2 * y ≤ 2 * x by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * y)) (sub_nonneg.mpr h)]

private theorem sqrt_two_mul_modulus_integral :
    (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((2 * u)⁻¹)) = ∞ := by
  by_contra hfinite
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun u => (2 * u)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact inv_nonneg.mpr (by linarith [hu.1])
  have hint : IntegrableOn (fun u : ℝ => (2 * u)⁻¹) (Ioo 0 1) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((measurable_const.mul measurable_id).inv.aestronglyMeasurable) hnonneg).mp hfinite
  have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo 0 1) := by
    have hfun : (fun u : ℝ => u⁻¹) = (fun u : ℝ => 2 * (2 * u)⁻¹) := by
      funext u
      simp only [mul_inv_rev]
      ring
    rw [hfun]
    exact hint.const_mul 2
  have hp : IntegrableOn (fun u : ℝ => u ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa only [Real.rpow_neg_one] using hinv
  have hfalse := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hp
  linarith

/-- The squared-Bessel square-root modulus and growth condition, with any
globally Lipschitz drift on the positive half-line. -/
theorem yamadaWatanabe_two_mul_of_lipschitz {b : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x y : ℝ, 0 < x → 0 < y → |b x - b y| ≤ C * |x - y|) :
    YamadaWatanabe (fun x => 2 * x) b := by
  refine ⟨fun u => 2 * u, 2, C, measurable_const.mul measurable_id, ?_, ?_,
    sqrt_two_mul_modulus_integral, by norm_num, hC, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp
    linarith
  · intro u hu
    positivity
  · intro x hx
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * x)]
    nlinarith [sq_nonneg (x - 1)]
  · intro x y hx hy hxy
    exact ⟨sqrt_two_mul_modulus hx.le hy.le, hb x y hx hy⟩

/-- Both coefficients required for the alternating primal/dual system satisfy
the exact global Yamada--Watanabe condition used in Section 4. -/
theorem yamadaWatanabe_wideBessel {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    YamadaWatanabe (fun x => 2 * x)
      (wideDrift (fun x => 2 * x) (fun _ => 2 * (ν + 1)) (besselPhi ν rate)) ∧
    YamadaWatanabe (fun x => 2 * x)
      (fun x => deriv (fun y => 2 * y) x -
        wideDrift (fun y => 2 * y) (fun _ => 2 * (ν + 1)) (besselPhi ν rate) x) := by
  have hbound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :=
    wideDrift_besselPhi_lipschitz hν hrate hx.le hy.le
  constructor
  · exact yamadaWatanabe_two_mul_of_lipschitz (by positivity : 0 ≤ 2 * rate) hbound
  · apply yamadaWatanabe_two_mul_of_lipschitz (by positivity : 0 ≤ 2 * rate)
    intro x y hx hy
    have hd (z : ℝ) : deriv (fun t : ℝ => 2 * t) z = 2 := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul 2).deriv
    rw [hd, hd]
    have heq (a b : ℝ) : (2 - a) - (2 - b) = -(a - b) := by ring
    rw [heq, abs_neg]
    exact hbound x y hx hy

end MatrixBMDrift
