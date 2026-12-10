module

public import InfiniteDyson.DenseSaddleClosedCutoff
public import InfiniteDyson.DenseSaddleTailLength

/-! The finite positive graphs have a polynomial length bound adequate
for (5.35). The proof splits at the last root and uses the decreasing
height after that root. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

theorem denseRootRank_le_square_growth {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hC : 0 < C)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u - s) (u + s))).toReal ≤
      C * (1 + s * (1 + u) ^ (q - 1) + s ^ q)) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ≤ (2 * C) * (1 + (a N) ^ 2) := by
  have h := denseRootRank_le_of_upper_count ha hξ hUpper hN
  have hOrigin : 0 ≤ (if origin then 1 else 0 : ℝ) := by cases origin <;> norm_num
  have hRpow : a N ^ q ≤ 1 + (a N) ^ 2 := by
    have haN := (ha.1 N hN).le
    by_cases hin : a N ≤ 1
    · exact (Real.rpow_le_one haN hin hq).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.rpow_natCast (a N) 2]
      exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hin) hq₂).trans
        (le_add_of_nonneg_left zero_le_one)
  have hLinear : a N ≤ 1 + (a N) ^ 2 := by nlinarith only [sq_nonneg (a N - 1 / 2)]
  have hGrow := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hLinear 1) hRpow) hC.le
  nlinarith only [h, hOrigin, hGrow, mul_nonneg hC.le (sq_nonneg (a N))]

/-- Polynomial bound on the actual absolute graph length, uniformly in
the finite pair cutoff. Only this restricted length is used in the
outer-arc remainder, rather than the entire algebraic boundary. -/
theorem exists_denseSaddleTail_length_bound {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m N : ℕ} {U R : ℝ}, 1 ≤ m → m + 1 ≤ N →
      0 ≤ U → a m ≤ U → U ≤ a N → a N < R →
      (N : ℝ) ≤ B * (1 + (a N) ^ 2) →
      t * denseSaddleResolvent a N 2 R 0 = 1 →
      denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R →
      (∀ n ≥ m, a (n + 1) - a n < 2 * Real.sqrt (t / 2)) →
      IntervalIntegrable (fun u => 1 + |deriv (denseSaddleHeight a N t) u|) volume U R ∧
      (∫ u in U..R, (1 + |deriv (denseSaddleHeight a N t) u|)) ≤ C * (1 + (a N) ^ 2) := by
  let K := Real.sqrt (2 * t * B)
  let b := Real.sqrt (t / 2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 + 4 * K + 2 * (K / b), by positivity, ?_⟩
  intro m N U R hm hN hU hUm hUN hR hRank hEq hTail hGap
  obtain ⟨hInt, hLen⟩ := integrable_denseSaddleHeight_deriv_positiveTail ha hm hN ht hUm hUN hR hEq hTail hGap
  refine ⟨intervalIntegrable_const.add hInt, hLen.trans ?_⟩
  let S := Real.sqrt (t * (2 * (N : ℝ)))
  have hSN : 0 ≤ S := Real.sqrt_nonneg _
  have hRa := denseSaddleRightEdge_le_sqrt_card ha ht hR hEq
  have haN : 0 ≤ a N := (ha.1 N (by omega)).le
  have hS : S ≤ K * (1 + a N) := by
    have hSq : t * (2 * (N : ℝ)) ≤ (K * (1 + a N)) ^ 2 := by
      rw [mul_pow, show K ^ 2 = 2 * t * B from Real.sq_sqrt (by positivity)]
      have h := mul_le_mul_of_nonneg_left hRank (by positivity : 0 ≤ 2 * t)
      have hK' : 0 ≤ 2 * t * B := by positivity
      nlinarith only [h, mul_nonneg haN hK']
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hSq⟩
  change R - U + (a N - U) * (S / b) + S ≤ _
  have hL : R - U ≤ S + a N := by linarith only [hRa, hU]
  have hRight := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hS hb.le))
    (sub_nonneg.mpr hUN)
  have hWeight : (a N - U) * (S / b) ≤ (K / b) * (a N * (1 + a N)) := by
    have hCross : 0 ≤ K * (1 + a N) / b := by positivity
    calc
      _ ≤ (a N - U) * (K * (1 + a N) / b) := hRight
      _ ≤ a N * (K * (1 + a N) / b) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ hU) hCross
      _ = _ := by ring
  have hSimple : 1 + a N ≤ 2 * (1 + (a N)^2) := by
    nlinarith only [sq_nonneg (a N - 1 / 2)]
  have hSimple₂ : a N * (1 + a N) ≤ 2 * (1 + (a N)^2) := by
    nlinarith only [sq_nonneg (a N - 1 / 2)]
  have h₁ := mul_le_mul_of_nonneg_left hSimple hK
  have h₂ := mul_le_mul_of_nonneg_left hSimple₂ (div_nonneg hK hb.le)
  nlinarith only [hL, hS, hWeight, hSimple, h₁, h₂]

end InfiniteDyson
