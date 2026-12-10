module

public import InfiniteDyson.RelaxationExactSaddle
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The elementary endpoint/crossing proof in Assiotis–Li,
arXiv:2609.26386v1, Lemma 7.6, HTML line 2448. This gives a second,
purely finite-time existence proof for the actual saddle equation, without
using its asymptotic profile. Complex phase derivatives remain separate. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators Classical
namespace InfiniteDyson

/-- The actual summable resolvent series vanishes at infinity. -/
theorem tendsto_reciprocalSquareSaddleSeries_atTop {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) :
    Tendsto (reciprocalSquareSaddleSeries b) atTop (𝓝 0) := by
  have hp : Tendsto (fun w : ℝ => w ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hterm (j : ℕ) : Tendsto (fun w : ℝ => (b j ^ 2 + w ^ 2)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun w => by nlinarith [sq_nonneg (b j)]) hp
  have hbound : ∀ᶠ w : ℝ in atTop, ∀ j, ‖(b j ^ 2 + w ^ 2)⁻¹‖ ≤ (b j)⁻¹ ^ 2 := by
    exact Eventually.of_forall (fun w j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity)), inv_pow]
      exact (inv_le_inv₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hb j)) (sq_nonneg w))
        (sq_pos_of_pos (hb j))).mpr (le_add_of_nonneg_right (sq_nonneg w)))
  change Tendsto (fun w => ∑' j, (b j ^ 2 + w ^ 2)⁻¹) atTop (𝓝 0)
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence hs hterm hbound

/-- The optional central atom and the entire positive-root contribution both
vanish at infinity, at each fixed finite time. -/
theorem tendsto_positiveSaddleQ_atTop {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) (ε : Bool) (n : ℝ) :
    Tendsto (positiveSaddleQ ε n b) atTop (𝓝 0) := by
  have hp : Tendsto (fun w : ℝ => (w ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hh := (hp.const_mul ((if ε then (1 : ℝ) else 0) / n)).add
    ((tendsto_reciprocalSquareSaddleSeries_atTop hb hs).const_mul (2 / n))
  convert hh using 1
  · funext w
    dsimp only [positiveSaddleQ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

/-- The first `n` roots below unit scale give the source's lower bound,
uniformly for either choice of the central atom. -/
theorem two_div_le_positiveSaddleQ_of_first_roots {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2))
    {n : ℕ} (hn : 0 < n) (hfirst : ∀ j < n, b j ≤ 1) (ε : Bool) (w : ℝ) :
    2 / (1 + w ^ 2) ≤ positiveSaddleQ ε (n : ℝ) b w := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsmall (j : ℕ) (hj : j ∈ Finset.range n) :
      (1 + w ^ 2)⁻¹ ≤ (b j ^ 2 + w ^ 2)⁻¹ := by
    apply (inv_le_inv₀ (by positivity : 0 < 1 + w ^ 2)
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hb j)) (sq_nonneg w))).mpr
    nlinarith [hb j, hfirst j (Finset.mem_range.mp hj)]
  have hhead : (n : ℝ) * (1 + w ^ 2)⁻¹ ≤ reciprocalSquareSaddleSeries b w := by
    calc
      _ = ∑ _j ∈ Finset.range n, (1 + w ^ 2)⁻¹ := by simp
      _ ≤ ∑ j ∈ Finset.range n, (b j ^ 2 + w ^ 2)⁻¹ := Finset.sum_le_sum hsmall
      _ ≤ _ := (summable_reciprocalSquareSaddleSeries hb hs w).sum_le_tsum
        (Finset.range n) (fun _ _ => inv_nonneg.mpr (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hhead (show 0 ≤ 2 / (n : ℝ) by positivity)
  have he : 2 / (n : ℝ) * ((n : ℝ) * (1 + w ^ 2)⁻¹) = 2 / (1 + w ^ 2) := by
    field_simp
  have hε : 0 ≤ (if ε then (1 : ℝ) else 0) / ((n : ℝ) * w ^ 2) := by
    split <;> positivity
  rw [he] at hmul
  unfold positiveSaddleQ
  linarith

/-- In particular the no-central-atom value at zero is at least two;
continuity of the resolvent series makes this the genuine right endpoint limit. -/
theorem positiveSaddleQ_false_zero_ge_two {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2))
    {n : ℕ} (hn : 0 < n) (hfirst : ∀ j < n, b j ≤ 1) :
    2 ≤ positiveSaddleQ false (n : ℝ) b 0 := by
  simpa using two_div_le_positiveSaddleQ_of_first_roots hb hs hn hfirst false 0

theorem tendsto_positiveSaddleQ_false_zero {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) (n : ℝ) :
    Tendsto (positiveSaddleQ false n b) (𝓝[>] (0 : ℝ))
      (𝓝 (positiveSaddleQ false n b 0)) := by
  have hc : Continuous (positiveSaddleQ false n b) := by
    change Continuous (fun w => positiveSaddleQ false n b w)
    simpa only [positiveSaddleQ, Bool.false_eq_true, ↓reduceIte, zero_div, zero_add] using
      (continuous_reciprocalSquareSaddleSeries hb hs).const_mul (2 / n)
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The source finite-time crossing follows directly from its first-`n` root
bound and the actual vanishing at infinity, with no empirical asymptotic input. -/
theorem existsUnique_positiveSaddleQ_of_first_roots {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2))
    {n : ℕ} (hn : 0 < n) (hfirst : ∀ j < n, b j ≤ 1) (ε : Bool) :
    ∃! w : ℝ, 0 < w ∧ positiveSaddleQ ε (n : ℝ) b w = 1 := by
  have hl : 1 < positiveSaddleQ ε (n : ℝ) b (1 / 2) := by
    have hh := two_div_le_positiveSaddleQ_of_first_roots hb hs hn hfirst ε (1 / 2)
    norm_num at hh
    linarith
  obtain ⟨r, hr, hQr⟩ := ((eventually_gt_atTop (1 / 2 : ℝ)).and
    ((tendsto_positiveSaddleQ_atTop hb hs ε (n : ℝ)).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1))).exists
  exact existsUnique_positive_crossing_of_bracket
    (continuousOn_positiveSaddleQ hb hs ε (by exact_mod_cast hn))
    (strictAntiOn_positiveSaddleQ hb hs ε (by exact_mod_cast hn)) (by norm_num)
    hr.le hl hQr

/-- At every time satisfying the literal source scale inequalities, a unique
positive saddle exists. This does not invoke an asymptotic integral limit. -/
theorem PowerCounting.existsUnique_relaxationSaddleQ_of_scale_bounds
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {T : ℝ}
    (hn : 0 < criticalIndex a T) (hL : 0 < relaxationLength a T)
    (haL : a (criticalIndex a T) ≤ relaxationLength a T) :
    ∃! w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1 := by
  have hfirst : ∀ j < criticalIndex a T, a (j + 1) / relaxationLength a T ≤ 1 := by
    intro j hj
    apply (div_le_one hL).mpr
    exact (h.1.2.1.monotoneOn (Nat.succ_pos j) hn (by omega)).trans haL
  exact existsUnique_positiveSaddleQ_of_first_roots
    (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL)
    (h.summable_inverseSquare_rescaledRoots T) hn hfirst ε

/-- The eventual source existence assertion follows directly from (7.10).
This independent route uses neither pointwise Q convergence nor the beta integral. -/
theorem PowerCounting.eventually_existsUnique_exactSaddle_by_first_roots
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop, ∃! w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1 := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  have hn : 0 < criticalIndex a T := hT.2.1
  have hL : 0 < relaxationLength a T := (h.1.1 _ hn).trans_le hT.2.2.1
  exact h.existsUnique_relaxationSaddleQ_of_scale_bounds ε hn hL hT.2.2.1

/-- The chosen exact saddle consequently solves the source equation at every
sufficiently large time, using only the finite-time crossing proof. -/
theorem PowerCounting.eventually_exactSaddle_spec_by_first_roots
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop, 0 < relaxationExactSaddle a ε T ∧
      relaxationSaddleQ a ε T (relaxationExactSaddle a ε T) = 1 ∧
      ∀ z : ℝ, 0 < z → relaxationSaddleQ a ε T z = 1 → z = relaxationExactSaddle a ε T := by
  filter_upwards [h.eventually_existsUnique_exactSaddle_by_first_roots ε] with T hT
  have hw := relaxationExactSaddle_spec_of_exists hT.exists
  exact ⟨hw.1, hw.2, fun z hz he => hT.unique ⟨hz, he⟩ hw⟩

end InfiniteDyson
