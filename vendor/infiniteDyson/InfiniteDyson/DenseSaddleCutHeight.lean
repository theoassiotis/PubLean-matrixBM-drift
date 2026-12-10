module

public import InfiniteDyson.DenseSaddleTailCurve

/-! Uniform height of the vertical closing chord at the fixed cut in
Assiotis–Li v1, Proposition 5.12. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

theorem exists_denseSaddleCutHeight_bound {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C t U : ℝ} (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C) (ht : 0 < t) (hU : 0 ≤ U)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u - s) (u + s))).toReal ≤
      C * (1 + s * (1 + u) ^ (q - 1) + s ^ q)) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, denseSaddleHeight a N t U ≤ M := by
  obtain ⟨K, _, hBound⟩ := exists_denseSaddleResolvent_bound hξ hq hq₂ hC hUpper
  have hDecay : Tendsto (fun v : ℝ => t * K * (v ^ (-(2 : ℝ)) +
      (1 + U) ^ (q - 1) * v ^ (1 - (2 : ℝ)) + v ^ (q - 2))) atTop (𝓝 0) := by
    have h₁ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
    have h₂ : Tendsto (fun v : ℝ => (1 + U) ^ (q - 1) * v ^ (1 - (2 : ℝ))) atTop (𝓝 0) := by
      simpa only [show 1 - (2 : ℝ) = -1 by norm_num, mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul ((1 + U) ^ (q - 1))
    have h₃ : Tendsto (fun v : ℝ => v ^ (q - 2)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq₂)
    simpa only [add_zero, mul_zero] using ((h₁.add h₂).add h₃).const_mul (t * K)
  obtain ⟨M, hM, hSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hDecay.eventually_lt_const zero_lt_one)).exists
  refine ⟨M, hM, fun N => ?_⟩
  have hTest : t * denseSaddleResolvent a N 2 U M < 1 := by
    have hh := mul_le_mul_of_nonneg_left (hBound N U M hU hM) ht.le
    rw [← mul_assoc] at hh
    exact hh.trans_lt hSmall
  by_contra! h
  have hPos := hM.trans h
  have hN : 1 ≤ N := by
    by_contra! hN
    have he : N = 0 := by omega
    subst N
    have heq := denseSaddleHeight_spec a 0 t U hPos
    simp [denseSaddleResolvent] at heq
  have hAnti := (strictAntiOn_denseSaddleResolvent_two a hN U).antitoneOn hM hPos h.le
  have hle := mul_le_mul_of_nonneg_left hAnti ht.le
  rw [denseSaddleHeight_spec a N t U hPos] at hle
  exact (not_le_of_gt hTest) hle

end InfiniteDyson
