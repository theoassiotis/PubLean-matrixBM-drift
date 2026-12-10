module

public import InfiniteDyson.Parameters
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-! Lemma 3.4 of Assiotis–Li and the common time horizon in Theorem 3.1. -/

@[expose] public section

open Filter Finset Set
open scoped BigOperators Topology

namespace InfiniteDyson

noncomputable section

theorem ExtendedInitial.gamma2_nonneg {b : ℝ} (v : ExtendedInitial b) : 0 ≤ v.gamma2 :=
  sub_nonneg.mpr v.squareBound

/-- Reciprocal-square mass beyond the first `m` coordinates of each tail. -/
def ExtendedInitial.tailSquaresFrom {b : ℝ} (v : ExtendedInitial b) (m : ℕ) : ℝ :=
  (∑' j, v.posTail.value (j + m) ^ 2) + (∑' j, v.negTail.value (j + m) ^ 2)

private def ExtendedInitial.headSquares {b : ℝ} (v : ExtendedInitial b) (m : ℕ) : ℝ :=
  (∑ j ∈ range m, v.posTail.value j ^ 2) + (∑ j ∈ range m, v.negTail.value j ^ 2)

private theorem ExtendedInitial.tailSquaresFrom_nonneg {b : ℝ} (v : ExtendedInitial b)
    (m : ℕ) : 0 ≤ v.tailSquaresFrom m :=
  add_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private theorem ExtendedInitial.tailSquaresFrom_add_gamma2 {b : ℝ} (v : ExtendedInitial b)
    (m : ℕ) : v.tailSquaresFrom m + v.gamma2 = v.delta - v.headSquares m := by
  have hp := v.posTail.squareSummable.sum_add_tsum_nat_add m
  have hn := v.negTail.squareSummable.sum_add_tsum_nat_add m
  unfold tailSquaresFrom gamma2 tailSquares headSquares
  linarith only [hp, hn]

/-- Lemma 3.4. The escaping mass and the defect are controlled together. -/
theorem ExtendedInitial.Converges.eventually_tailSquaresFrom_add_gamma2_le {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ n in atTop, (u n).tailSquaresFrom m + (u n).gamma2 ≤ v.gamma2 + ε := by
  have hhead : Tendsto v.headSquares atTop (𝓝 v.tailSquares) :=
    v.posTail.squareSummable.hasSum.tendsto_sum_nat.add
      v.negTail.squareSummable.hasSum.tendsto_sum_nat
  have hsmall : ∀ᶠ m in atTop, v.delta - v.headSquares m < v.gamma2 + ε / 2 :=
    (tendsto_const_nhds.sub hhead).eventually_lt_const (by unfold ExtendedInitial.gamma2; linarith)
  obtain ⟨m, hm⟩ := hsmall.exists
  obtain ⟨hpos, hneg, _, _, _, _, hdelta⟩ := h
  have huhead : Tendsto (fun n => (u n).headSquares m) atTop (𝓝 (v.headSquares m)) :=
    (tendsto_finsetSum (range m) (fun j _ => (hpos j).pow 2)).add
      (tendsto_finsetSum (range m) (fun j _ => (hneg j).pow 2))
  refine ⟨m, ?_⟩
  filter_upwards [(hdelta.sub huhead).eventually_le_const
      (show v.delta - v.headSquares m < v.gamma2 + ε by linarith)] with n hn
  rw [(u n).tailSquaresFrom_add_gamma2]
  exact hn

theorem ExtendedInitial.Converges.eventually_gamma2_lt {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {d : ℝ} (hd : v.gamma2 < d) : ∀ᶠ n in atTop, (u n).gamma2 < d := by
  obtain ⟨m, hm⟩ := h.eventually_tailSquaresFrom_add_gamma2_le
    (show 0 < (d - v.gamma2) / 2 by linarith)
  filter_upwards [hm] with n hn
  linarith [(u n).tailSquaresFrom_nonneg m]

/-- The finite set of times in Theorem 3.1 eventually lies in the approximating horizons. -/
theorem ExtendedInitial.Converges.eventually_times_subset {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    {J : Finset ℝ} (hJ : ↑J ⊆ v.times) : ∀ᶠ n in atTop, ↑J ⊆ (u n).times := by
  change ∀ᶠ n in atTop, ∀ t ∈ J, t ∈ (u n).times
  rw [Filter.eventually_all_finset]
  intro t ht
  have ht' : t ∈ v.times := hJ ht
  have h0 : 0 < t := ht'.1
  have hd : v.gamma2 < 1 / t := (lt_div_iff₀ h0).2 ht'.2
  filter_upwards [h.eventually_gamma2_lt hd] with n hn
  exact ⟨h0, (lt_div_iff₀ h0).1 hn⟩

end
end InfiniteDyson
