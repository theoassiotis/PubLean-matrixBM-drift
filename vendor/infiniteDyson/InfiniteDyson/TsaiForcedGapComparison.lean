module

public import InfiniteDyson.FiniteGapComparison

/-! Scalar comparison for the reciprocal drift with exterior compression.
This is the monotone-compression case of Tsai, arXiv:1405.6692v3,
Lemma 2.8, for the iteration (2.8) and Proposition 3.1. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace InfiniteDyson

/-- The scalar equation (2.8b), with the neighboring gaps supplied through
the compression function `C`. The driver is the adjacent Brownian difference
when this deterministic equation is applied to sample paths. -/
def TsaiForcedGapEquation (β a : ℝ) (W X : Time → ℝ) (C : ℝ → Time → ℝ) : Prop :=
  ∀ T : Time, X T = a + W T + β * ∫ s in (0 : ℝ)..(T : ℝ),
    (X s.toNNReal)⁻¹ - C (X s.toNNReal) s.toNNReal

/-- Deterministic comparison on a compact horizon after cancelling a common
driver. The evaluated drift inequality is needed only during a violation. -/
theorem tsai_same_driver_order_on_of_drift
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b) {T : Time}
    {W X Y f g : Time → ℝ}
    (hf : ContinuousOn f (Iic T)) (hg : ContinuousOn g (Iic T))
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal)
    (hY : ∀ t ≤ T, Y t = b + W t + β * ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal)
    (hdrift : ∀ t ≤ T, Y t < X t → f t ≤ g t) : ∀ t ≤ T, X t ≤ Y t := by
  let clock (r : ℝ) := min r.toNNReal T
  have hclock : Continuous clock := continuous_real_toNNReal.min continuous_const
  have hF : Continuous (fun r => f (clock r)) := hf.comp_continuous hclock
    (fun _ => min_le_right _ _)
  have hG : Continuous (fun r => g (clock r)) := hg.comp_continuous hclock
    (fun _ => min_le_right _ _)
  let d (r : ℝ) := a - b + β * ∫ u in (0 : ℝ)..r, f (clock u) - g (clock u)
  let d' (r : ℝ) := β * (f (clock r) - g (clock r))
  have hd (r : ℝ) : HasDerivAt d (d' r) r := by
    have hc := hF.sub hG
    have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0 : ℝ) r)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact (hi.const_mul β).const_add (a - b)
  have hrealClock (r : ℝ) (hr : r ≤ (T : ℝ)) : r.toNNReal ≤ T := by
    exact Real.toNNReal_le_iff_le_coe.mpr hr
  have hdiff (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
      d r = X r.toNNReal - Y r.toNNReal := by
    have hx := hX r.toNNReal (hrealClock r hr.2)
    have hy := hY r.toNNReal (hrealClock r hr.2)
    rw [Real.coe_toNNReal r hr.1] at hx hy
    have hInt (k : Time → ℝ) :
        (∫ u in (0 : ℝ)..r, k (clock u)) = ∫ u in (0 : ℝ)..r, k u.toNNReal := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hr.1] at hu
      simp only [clock, min_eq_left (hrealClock u (hu.2.trans hr.2))]
    dsimp only [d]
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
      hInt f, hInt g]
    linarith only [hx, hy]
  have hcmp := finite_comparison_of_one_sided_bound
    (fun _ : Unit => d) (fun _ : Unit => d') (fun _ => hd) 0 T le_rfl T.coe_nonneg
    (fun _ => by simpa [d] using sub_nonpos.mpr hab)
    (fun r hr _ hpos => by
      have hxy : Y r.toNNReal < X r.toNNReal := sub_pos.mp (hdiff r hr ▸ hpos)
      have hfg := hdrift r.toNNReal (hrealClock r hr.2) hxy
      simpa only [d', clock, min_eq_left (hrealClock r hr.2), zero_mul] using
        mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hfg))
  intro t ht
  have hmem : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  exact sub_nonpos.mp (by simpa only [hdiff t hmem, Real.toNNReal_coe] using hcmp t hmem ())

/-- On a common driver, ordered starts and smaller compression give larger
positive gap paths. Only continuity along the two paths is required. -/
theorem tsai_forcedGap_same_driver_order
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b)
    {W X Y : Time → ℝ} {CX CY : ℝ → Time → ℝ}
    (hXc : Continuous X) (hYc : Continuous Y)
    (hXp : ∀ t, 0 < X t) (hYp : ∀ t, 0 < Y t)
    (hCX : Continuous (fun t => CX (X t) t)) (hCY : Continuous (fun t => CY (Y t) t))
    (hMono : ∀ t, MonotoneOn (fun y => CX y t) (Ioi 0))
    (hCmp : ∀ t y, 0 < y → CY y t ≤ CX y t)
    (hX : TsaiForcedGapEquation β a W X CX) (hY : TsaiForcedGapEquation β b W Y CY) :
    ∀ t, X t ≤ Y t := by
  intro T
  exact tsai_same_driver_order_on_of_drift hβ hab
    (T := T) (f := fun t => (X t)⁻¹ - CX (X t) t) (g := fun t => (Y t)⁻¹ - CY (Y t) t)
    (((hXc.inv₀ fun t => (hXp t).ne').sub hCX).continuousOn)
    (((hYc.inv₀ fun t => (hYp t).ne').sub hCY).continuousOn)
    (fun t _ => hX t) (fun t _ => hY t)
    (fun t _ hYX => sub_le_sub (inv_anti₀ (hYp t) hYX.le)
      ((hCmp t (Y t) (hYp t)).trans (hMono t (hYp t) (hXp t) hYX.le))) T le_rfl

/-- A nonnegative compression gives a gap bounded above by the free Bessel
gap on the same driver, up to any common horizon of positive solutions. -/
theorem tsai_forcedGap_le_free_on
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b) {T : Time}
    {W X Q : Time → ℝ} {C : ℝ → Time → ℝ}
    (hXc : ContinuousOn X (Iic T)) (hQc : ContinuousOn Q (Iic T))
    (hXp : ∀ t ≤ T, 0 < X t) (hQp : ∀ t ≤ T, 0 < Q t)
    (hCX : ContinuousOn (fun t => C (X t) t) (Iic T))
    (hC : ∀ t ≤ T, 0 ≤ C (X t) t)
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (X s.toNNReal)⁻¹ - C (X s.toNNReal) s.toNNReal)
    (hQ : ∀ t ≤ T, Q t = b + W t + β * ∫ s in (0 : ℝ)..(t : ℝ), (Q s.toNNReal)⁻¹) :
    ∀ t ≤ T, X t ≤ Q t :=
  tsai_same_driver_order_on_of_drift hβ hab
    ((hXc.inv₀ fun t ht => (hXp t ht).ne').sub hCX)
    (hQc.inv₀ fun t ht => (hQp t ht).ne') hX hQ (fun t ht hQX => by
      calc
        (X t)⁻¹ - C (X t) t ≤ (X t)⁻¹ := sub_le_self _ (hC t ht)
        _ ≤ (Q t)⁻¹ := inv_anti₀ (hQp t ht) hQX.le)

end InfiniteDyson

end
