module

public import InfiniteDyson.DenseSaddleTruncations

/-! The real paired saddle map and the rational cancellation in the far
part of Assiotis–Li v1 Lemma 5.8. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

noncomputable def denseSaddleRealSum (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    ((u - a (j + 1)) / ((u - a (j + 1)) ^ 2 + v ^ 2) +
      (u + a (j + 1)) / ((u + a (j + 1)) ^ 2 + v ^ 2))

noncomputable def denseSaddleMap (a : ℕ → ℝ) (N : ℕ) (t u v : ℝ) : ℝ :=
  u + t * denseSaddleRealSum a N u v

/-- The exact paired rational identity preceding source (5.21). -/
theorem denseSaddleRealPair_eq {u v r : ℝ} (hv : 0 < v) :
    (u - r) / ((u - r) ^ 2 + v ^ 2) + (u + r) / ((u + r) ^ 2 + v ^ 2) =
      2 * u * (u ^ 2 + v ^ 2 - r ^ 2) /
        (((u - r) ^ 2 + v ^ 2) * ((u + r) ^ 2 + v ^ 2)) := by
  have h₁ : (u - r) ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h₂ : (u + r) ^ 2 + v ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Pair cancellation gains the extra reciprocal power needed in (5.21). -/
theorem abs_denseSaddleRealPair_le {u v r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hvu : v ≤ u) (hr : 2 * u < r) :
    |(u - r) / ((u - r) ^ 2 + v ^ 2) + (u + r) / ((u + r) ^ 2 + v ^ 2)| ≤
      8 * u / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hd₁ : 0 < (u - r) ^ 2 + v ^ 2 := by positivity
  have hd₂ : 0 < (u + r) ^ 2 + v ^ 2 := by positivity
  have hs : u ^ 2 + v ^ 2 - r ^ 2 ≤ 0 := by nlinarith
  have hnum : |2 * u * (u ^ 2 + v ^ 2 - r ^ 2)| ≤ 2 * u * r ^ 2 := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hu), abs_of_nonpos hs]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hleft : (r / 2) ^ 2 ≤ (u - r) ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg v, sq_nonneg (r / 2 - u)]
  have hright : r ^ 2 ≤ (u + r) ^ 2 + v ^ 2 := by nlinarith
  have hden := mul_le_mul hleft hright (sq_nonneg r) (by positivity : 0 ≤ (u - r) ^ 2 + v ^ 2)
  rw [denseSaddleRealPair_eq hv, abs_div, abs_of_pos (mul_pos hd₁ hd₂)]
  calc
    _ ≤ (2 * u * r ^ 2) / ((r / 2) ^ 2 * r ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by field_simp; ring

end InfiniteDyson
