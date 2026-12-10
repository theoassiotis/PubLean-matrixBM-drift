module

public import InfiniteDyson.TsaiDampedFiniteDysonLog

@[expose] public section
noncomputable section
open Filter
namespace InfiniteDyson

/-- The already chosen collision cutoff also absorbs the finite damping budget. -/
theorem tsaiDampedFiniteExistence_collision_rate (N : ℕ) (κ b c : ℝ)
    (hc : 0 ≤ c) (n : ℕ) :
    ((N : ℝ)^2 * Real.log (2 * finiteExistenceRadius b n) -
      (1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ + c) /
      (-Real.log (finiteExistenceCutoff N κ b n)) ≤ (1 + c) / ((n : ℝ) + 1) := by
  have hr := (finiteExistenceRadius_properties b).1 n
  have hbase : 0 ≤ (N : ℝ)^2 * (2 * finiteExistenceRadius b n) :=
    mul_nonneg (sq_nonneg _) (by linarith [hr.1])
  have hge : (n : ℝ) + 1 ≤ finiteExistenceExponent N κ b n := by
    dsimp [finiteExistenceExponent]
    nlinarith [abs_nonneg ((1 / 2 : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * Real.log κ),
      abs_nonneg (Real.log κ), Nat.cast_nonneg (α := ℝ) n]
  have hcorr : c / (-Real.log (finiteExistenceCutoff N κ b n)) ≤ c / ((n : ℝ) + 1) := by
    rw [finiteExistenceCutoff, Real.log_exp, neg_neg]
    exact div_le_div_of_nonneg_left hc (by positivity) hge
  have hrate := finiteExistence_collision_rate N κ b n
  rw [add_div]
  calc
    _ ≤ 1 / ((n : ℝ) + 1) + c / ((n : ℝ) + 1) := add_le_add hrate hcorr
    _ = _ := (add_div _ _ _).symm

end InfiniteDyson
