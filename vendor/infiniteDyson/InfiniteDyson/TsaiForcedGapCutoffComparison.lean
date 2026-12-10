module

public import InfiniteDyson.TsaiForcedGapComparison

/-! Same-driver bounds for the cutoffs in the proof of Tsai,
arXiv:1405.6692v3, Lemma 3.3. The upper free gap controls escape, and
agreement on positive prefixes lets the cutoff paths be glued. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace InfiniteDyson

private theorem continuousOn_cutoff_reciprocal
    {δ : ℝ} (hδ : 0 < δ) {T : Time} {X : Time → ℝ} (hXc : ContinuousOn X (Iic T)) :
    ContinuousOn (fun t => (max δ (X t))⁻¹) (Iic T) := by
  have hmax : ContinuousOn (fun t => max δ (X t)) (Iic T) := by
    exact (continuousOn_const (c := δ)).sup hXc
  exact hmax.inv₀ fun t _ => (hδ.trans_le (le_max_left δ (X t))).ne'

/-- The cutoff reciprocal drift with nonnegative compression on positive
inputs is bounded above by a free Bessel gap with the same driver. -/
theorem tsai_forcedGap_cutoff_le_free_on
    {β a b δ : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b) (hδ : 0 < δ) {T : Time}
    {W X Q : Time → ℝ} {C : ℝ → Time → ℝ}
    (hXc : ContinuousOn X (Iic T)) (hQc : ContinuousOn Q (Iic T))
    (hQp : ∀ t ≤ T, 0 < Q t)
    (hCX : ContinuousOn (fun t => C (X t) t) (Iic T))
    (hC : ∀ t ≤ T, 0 < X t → 0 ≤ C (X t) t)
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max δ (X s.toNNReal))⁻¹ - C (X s.toNNReal) s.toNNReal)
    (hQ : ∀ t ≤ T, Q t = b + W t + β * ∫ s in (0 : ℝ)..(t : ℝ), (Q s.toNNReal)⁻¹) :
    ∀ t ≤ T, X t ≤ Q t :=
  tsai_same_driver_order_on_of_drift hβ hab
    ((continuousOn_cutoff_reciprocal hδ hXc).sub hCX)
    (hQc.inv₀ fun t ht => (hQp t ht).ne') hX hQ (fun t ht hQX => by
      calc
        (max δ (X t))⁻¹ - C (X t) t ≤ (max δ (X t))⁻¹ :=
          sub_le_self _ (hC t ht ((hQp t ht).trans hQX))
        _ ≤ (Q t)⁻¹ := inv_anti₀ (hQp t ht) (hQX.le.trans (le_max_right _ _)))

private theorem tsai_forcedGap_cutoff_order_on_of_above_cutoffs
    {β a b δ ε : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 < ε) {T : Time}
    {W X Y : Time → ℝ} {C : ℝ → Time → ℝ}
    (hXc : ContinuousOn X (Iic T)) (hYc : ContinuousOn Y (Iic T))
    (hCX : ContinuousOn (fun t => C (X t) t) (Iic T))
    (hCY : ContinuousOn (fun t => C (Y t) t) (Iic T))
    (hMono : ∀ t ≤ T, MonotoneOn (fun y => C y t) (Ioi 0))
    (hXδ : ∀ t ≤ T, δ ≤ X t) (hYε : ∀ t ≤ T, ε ≤ Y t)
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max δ (X s.toNNReal))⁻¹ - C (X s.toNNReal) s.toNNReal)
    (hY : ∀ t ≤ T, Y t = b + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max ε (Y s.toNNReal))⁻¹ - C (Y s.toNNReal) s.toNNReal) :
    ∀ t ≤ T, X t ≤ Y t :=
  tsai_same_driver_order_on_of_drift hβ hab
    ((continuousOn_cutoff_reciprocal hδ hXc).sub hCX)
    ((continuousOn_cutoff_reciprocal hε hYc).sub hCY)
    hX hY (fun t ht hYX => by
      have hXp := hδ.trans_le (hXδ t ht)
      have hYp := hε.trans_le (hYε t ht)
      change (max δ (X t))⁻¹ - C (X t) t ≤ (max ε (Y t))⁻¹ - C (Y t) t
      rw [max_eq_right (hXδ t ht), max_eq_right (hYε t ht)]
      exact sub_le_sub (inv_anti₀ hYp hYX.le) (hMono t ht hYp hXp hYX.le))

/-- Cutoff paths with the same start and driver agree throughout every
prefix on which each path remains above its own cutoff. -/
theorem tsai_forcedGap_cutoff_eq_on_of_above_cutoffs
    {β a δ ε : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 < ε) {T : Time}
    {W X Y : Time → ℝ} {C : ℝ → Time → ℝ}
    (hXc : ContinuousOn X (Iic T)) (hYc : ContinuousOn Y (Iic T))
    (hCX : ContinuousOn (fun t => C (X t) t) (Iic T))
    (hCY : ContinuousOn (fun t => C (Y t) t) (Iic T))
    (hMono : ∀ t ≤ T, MonotoneOn (fun y => C y t) (Ioi 0))
    (hXδ : ∀ t ≤ T, δ ≤ X t) (hYε : ∀ t ≤ T, ε ≤ Y t)
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max δ (X s.toNNReal))⁻¹ - C (X s.toNNReal) s.toNNReal)
    (hY : ∀ t ≤ T, Y t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max ε (Y s.toNNReal))⁻¹ - C (Y s.toNNReal) s.toNNReal) :
    ∀ t ≤ T, X t = Y t := by
  intro t ht
  exact le_antisymm
    (tsai_forcedGap_cutoff_order_on_of_above_cutoffs hβ le_rfl hδ hε
      hXc hYc hCX hCY hMono hXδ hYε hX hY t ht)
    (tsai_forcedGap_cutoff_order_on_of_above_cutoffs hβ le_rfl hε hδ
      hYc hXc hCY hCX hMono hYε hXδ hY hX t ht)

/-- The two cutoffs may also cap the force differently away from the
prefix. Each evaluated force need only agree with the common force on it. -/
theorem tsai_forcedGap_cutoff_eq_on_of_forces_agree
    {β a δ ε : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 < ε) {T : Time}
    {W X Y : Time → ℝ} {C CX CY : ℝ → Time → ℝ}
    (hXc : ContinuousOn X (Iic T)) (hYc : ContinuousOn Y (Iic T))
    (hCX : ContinuousOn (fun t => CX (X t) t) (Iic T))
    (hCY : ContinuousOn (fun t => CY (Y t) t) (Iic T))
    (hMono : ∀ t ≤ T, MonotoneOn (fun y => C y t) (Ioi 0))
    (hXδ : ∀ t ≤ T, δ ≤ X t) (hYε : ∀ t ≤ T, ε ≤ Y t)
    (hAgreeX : ∀ t ≤ T, C (X t) t = CX (X t) t)
    (hAgreeY : ∀ t ≤ T, C (Y t) t = CY (Y t) t)
    (hX : ∀ t ≤ T, X t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max δ (X s.toNNReal))⁻¹ - CX (X s.toNNReal) s.toNNReal)
    (hY : ∀ t ≤ T, Y t = a + W t + β * ∫ s in (0 : ℝ)..(t : ℝ),
      (max ε (Y s.toNNReal))⁻¹ - CY (Y s.toNNReal) s.toNNReal) :
    ∀ t ≤ T, X t = Y t := by
  have hIntegral (θ : ℝ) (U : Time → ℝ) (CU : ℝ → Time → ℝ)
      (hAgree : ∀ s ≤ T, C (U s) s = CU (U s) s) (t : Time) (ht : t ≤ T) :
      (∫ s in (0 : ℝ)..(t : ℝ), (max θ (U s.toNNReal))⁻¹ - C (U s.toNNReal) s.toNNReal) =
        ∫ s in (0 : ℝ)..(t : ℝ), (max θ (U s.toNNReal))⁻¹ - CU (U s.toNNReal) s.toNNReal := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [hAgree s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht)))]
  refine tsai_forcedGap_cutoff_eq_on_of_above_cutoffs (a := a) (W := W) hβ hδ hε hXc hYc
    (hCX.congr hAgreeX) (hCY.congr hAgreeY) hMono hXδ hYε ?_ ?_
  · intro t ht
    simpa only [hIntegral δ X CX hAgreeX t ht] using hX t ht
  · intro t ht
    simpa only [hIntegral ε Y CY hAgreeY t ht] using hY t ht

end InfiniteDyson

end
