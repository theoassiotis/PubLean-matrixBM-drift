module

public import InfiniteDyson.DenseSaddleMapDisplacementTail

/-! The displacement estimate (5.19), conditional only on the explicit
height comparability supplied separately by Lemma 5.6. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical

namespace InfiniteDyson

/-- Lemma 5.8's precise quantitative displacement estimate. The input
`l*u^(q-1) ≤ v ≤ u` is the exact large-`u` consequence of Lemma 5.6. -/
theorem exists_denseSaddleMap_displacement_bound {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C l t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hC : 0 < C) (hl : 0 < l) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N u v, 1 ≤ u → 0 < v → v ≤ u → l * u ^ (q - 1) ≤ v →
      |denseSaddleMap a N t u v - u| ≤ K * u ^ (q - 1) * Real.log (2 + u) := by
  obtain ⟨K₁, hK₁, hNear⟩ := exists_denseSaddle_near_sum_bound hξ hq hC hl hUpper
  obtain ⟨K₂, hK₂, hFar⟩ := exists_denseSaddle_far_sum_bound ha hξ hq hq₂ hC hUpper
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K := t * (K₁ + K₂ / Real.log 3)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro N u v hu hv hvu hlv
  let F (j : ℕ) := (u - a (j + 1)) / ((u - a (j + 1)) ^ 2 + v ^ 2) +
    (u + a (j + 1)) / ((u + a (j + 1)) ^ 2 + v ^ 2)
  let S := (Finset.range N).filter (fun j => a (j + 1) ≤ 2 * u)
  let T := (Finset.range N).filter (fun j => 2 * u < a (j + 1))
  have hsplit : (∑ j ∈ S, F j) + (∑ j ∈ T, F j) = denseSaddleRealSum a N u v := by
    simpa only [S, T, not_le, F, denseSaddleRealSum] using
      Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => a (j + 1) ≤ 2 * u) F
  have hNearBound := hNear N u v hu hv hvu hlv
  rw [denseSigned_near_sum_eq ha] at hNearBound
  have hNearAbs : |∑ j ∈ S, F j| ≤ K₁ * u ^ (q - 1) * Real.log (2 + u) := by
    apply le_trans ?_ hNearBound
    calc
      _ ≤ ∑ j ∈ S, |F j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ S,
          (|u - a (j + 1)| / ((u - a (j + 1)) ^ 2 + v ^ 2) +
            |u + a (j + 1)| / ((u + a (j + 1)) ^ 2 + v ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hd₁ : 0 < (u - a (j + 1)) ^ 2 + v ^ 2 := by positivity
        have hd₂ : 0 < (u + a (j + 1)) ^ 2 + v ^ 2 := by positivity
        have hh := abs_add_le ((u - a (j + 1)) / ((u - a (j + 1)) ^ 2 + v ^ 2))
          ((u + a (j + 1)) / ((u + a (j + 1)) ^ 2 + v ^ 2))
        rw [abs_div, abs_div, abs_of_pos hd₁, abs_of_pos hd₂] at hh
        exact hh
  have hTotal : |denseSaddleRealSum a N u v| ≤
      K₁ * u ^ (q - 1) * Real.log (2 + u) + K₂ * u ^ (q - 1) := by
    rw [← hsplit]
    exact (abs_add_le _ _).trans (add_le_add hNearAbs (hFar N u v hu hv hvu))
  have hlogU := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show 3 ≤ 2 + u by linarith)
  have hAbsorb := mul_le_mul_of_nonneg_left hlogU (show 0 ≤ K₂ / Real.log 3 by positivity)
  rw [div_mul_cancel₀ K₂ hlog3.ne'] at hAbsorb
  have hAbsorb' := mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg (by linarith : 0 ≤ u) (q - 1))
  rw [denseSaddleMap, add_sub_cancel_left, abs_mul, abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left hTotal ht.le).trans
  dsimp [K]
  nlinarith

/-- Uniformity on the source range (5.12), after inserting a supplied
height comparison. This theorem introduces no assumption about the saddle map. -/
theorem exists_eventually_denseSaddleMap_displacement_bound
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q C l t : ℝ}
    (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C) (hl : 0 < l) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (v : ℕ → ℝ → ℝ)
    (hHeight : ∀ᶠ u in atTop, ∀ N, 1 ≤ N → u ≤ a N / 4 →
      l * u ^ (q - 1) ≤ v N u ∧ v N u ≤ u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u in atTop, ∀ N, 1 ≤ N → u ≤ a N / 4 →
      |denseSaddleMap a N t u (v N u) - u| ≤ K * u ^ (q - 1) * Real.log (2 + u) := by
  obtain ⟨K, hK, hBound⟩ := exists_denseSaddleMap_displacement_bound ha hξ hq hq₂ hC hl ht hUpper
  refine ⟨K, hK, ?_⟩
  filter_upwards [hHeight, eventually_ge_atTop (1 : ℝ)] with u hV hu N hN huN
  obtain ⟨hlo,hhi⟩ := hV N hN huN
  have hpos : 0 < l * u ^ (q - 1) := mul_pos hl (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) _)
  exact hBound N u (v N u) hu (hpos.trans_le hlo) hhi hlo

end InfiniteDyson
