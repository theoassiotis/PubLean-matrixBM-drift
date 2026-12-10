module

public import InfiniteDyson.DenseSaddleCurveCounts

/-! Elementary slope controls for the finite saddle-curve length in
Assiotis–Li v1, Lemma 5.11. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace InfiniteDyson

variable {ι : Type*}

/-- Cauchy–Schwarz also bounds the reciprocal of the curvature sum
using only the number of roots and the saddle equation. -/
theorem finiteDenseSaddleA_lower_card {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u v : ℝ} (ht : 0 < t)
    (hEq : t * finiteDenseSaddleSum S a u v = 1) :
    1 / (t ^ 2 * (S.card : ℝ)) ≤ finiteDenseSaddleA S a u v := by
  have hCard : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j => (finiteDenseSaddleDenom a u v j)⁻¹) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  change finiteDenseSaddleSum S a u v ^ 2 ≤ finiteDenseSaddleA S a u v * (S.card : ℝ) at hCS
  have hSum : finiteDenseSaddleSum S a u v = 1 / t := by
    apply (eq_div_iff ht.ne').mpr
    simpa only [mul_comm] using hEq
  rw [hSum, div_pow, one_pow] at hCS
  have hh := (div_le_iff₀ (sq_pos_of_pos ht)).mp hCS
  exact (div_le_iff₀ (mul_pos (sq_pos_of_pos ht) hCard)).mpr (by nlinarith [hh])

/-- A global finite-cardinality slope estimate, requiring no local
counting information. It is useful wherever the height stays positive. -/
theorem finiteDenseSaddle_height_slope_le_card {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hEq : t * finiteDenseSaddleSum S a u v = 1) :
    |-finiteDenseSaddleB S a u v / (v * finiteDenseSaddleA S a u v)| ≤
      Real.sqrt (t * (S.card : ℝ)) / v := by
  have hCard : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  let κ := v ^ 2 / (t ^ 2 * (S.card : ℝ))
  have hκ : 0 < κ := div_pos (sq_pos_of_pos hv) (mul_pos (sq_pos_of_pos ht) hCard)
  have hLower : κ ≤ v ^ 2 * finiteDenseSaddleA S a u v := by
    have hh := mul_le_mul_of_nonneg_left (finiteDenseSaddleA_lower_card hS a ht hEq) (sq_nonneg v)
    simpa only [κ, div_eq_mul_inv, one_mul] using hh
  have hs := finiteDenseSaddle_height_slope_sq_le hS a ht hv hκ hEq hLower
  have hK : 1 / (t * κ) = (Real.sqrt (t * (S.card : ℝ)) / v) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos ht hCard).le]
    dsimp only [κ]
    field_simp
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hv.le)).mp
  rw [sq_abs, ← hK]
  exact hs

/-- The actual chosen height has the same cardinality slope estimate. -/
theorem finiteDenseSaddleHeight_deriv_le_card {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u) :
    |deriv (finiteDenseSaddleHeight S a t) u| ≤
      Real.sqrt (t * (S.card : ℝ)) / finiteDenseSaddleHeight S a t u := by
  rw [(finiteDenseSaddleHeight_derivatives hS a ht hv).1.deriv]
  exact finiteDenseSaddle_height_slope_le_card hS a ht hv
    (finiteDenseSaddleHeight_spec S a t u hv)

/-- Beyond all roots the saddle height is decreasing. -/
theorem finiteDenseSaddleHeight_deriv_nonpos {S : Finset ι} (hS : S.Nonempty)
    (a : ι → ℝ) {t u : ℝ} (ht : 0 < t) (hv : 0 < finiteDenseSaddleHeight S a t u)
    (hRoots : ∀ j ∈ S, a j ≤ u) : deriv (finiteDenseSaddleHeight S a t) u ≤ 0 := by
  rw [(finiteDenseSaddleHeight_derivatives hS a ht hv).1.deriv]
  have hA := finiteDenseSaddleA_pos hS a u hv
  have hB : 0 ≤ finiteDenseSaddleB S a u (finiteDenseSaddleHeight S a t u) := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (sub_nonneg.mpr (hRoots j hj)) (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (mul_nonneg hv.le hA.le)

/-- The source paired truncation has exactly `2N` indexed roots. -/
theorem denseSaddleHeight_deriv_le_card (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    |deriv (denseSaddleHeight a N t) u| ≤
      Real.sqrt (t * (2 * (N : ℝ))) / denseSaddleHeight a N t u := by
  have hh := finiteDenseSaddleHeight_deriv_le_card (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv
  have hfun : denseSaddleHeight a N t = finiteDenseSaddleHeight
      (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t := rfl
  rw [hfun]
  simpa only [denseSaddleHeight, finiteDenseSaddlePairIndices, Finset.card_product, Finset.card_range,
    Finset.card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, mul_comm, denseSaddleHeight] using hh

/-- The actual paired height is decreasing to the right of every node. -/
theorem denseSaddleHeight_deriv_nonpos_of_nodes (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u)
    (hRoots : ∀ p ∈ finiteDenseSaddlePairIndices N, finiteDenseSaddlePairNodes a p ≤ u) :
    deriv (denseSaddleHeight a N t) u ≤ 0 :=
  finiteDenseSaddleHeight_deriv_nonpos (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv hRoots

end InfiniteDyson
