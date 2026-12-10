module

public import InfiniteDyson.TsaiPaddedLimitPositivity

/-! The deterministic restart-grid induction in Tsai Proposition 5.6.
A short-interval positivity implication propagates the initial positivity
and yields one positive bound on every compact time horizon. -/

@[expose] public section
open Set
open scoped NNReal
namespace InfiniteDyson
noncomputable section

/-- Short-interval positivity at deterministic restart times suffices.
The initial positivity premise at later grid points is proved by induction,
rather than required as an additional hypothesis. -/
theorem tsai_compact_lower_of_restart_steps
    {L : ℤ → Time → ℝ} {grid : ℕ → Time}
    (hzero : grid 0 = 0) (hmono : Monotone grid)
    (hcover : ∀ T : Time, ∃ n, T ≤ grid (n+1))
    (hinit : ∀ i, 0 < L i 0)
    (hstep : ∀ n, (∀ i, 0 < L i (grid n)) →
      ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (grid n) (grid (n+1)), ε ≤ L i t) :
    ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ L i t := by
  have hnodes (n : ℕ) : ∀ i, 0 < L i (grid n) := by
    induction n with
    | zero => simpa only [hzero] using hinit
    | succ n ih =>
      intro i
      obtain ⟨ε,hε,hbound⟩ := hstep n ih i
      exact hε.trans_le (hbound _ ⟨hmono (Nat.le_succ n),le_rfl⟩)
  have hprefix (n : ℕ) (i : ℤ) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ grid (n+1), ε ≤ L i t := by
    induction n with
    | zero =>
      obtain ⟨ε,hε,hbound⟩ := hstep 0 (hnodes 0) i
      refine ⟨ε,hε,fun t ht => hbound t ⟨?_,ht⟩⟩
      rw [hzero]
      exact zero_le
    | succ n ih =>
      obtain ⟨ε,hε,hbound⟩ := ih
      obtain ⟨δ,hδ,hnext⟩ := hstep (n+1) (hnodes (n+1)) i
      refine ⟨min ε δ, lt_min hε hδ, fun t ht => ?_⟩
      by_cases hp : t ≤ grid (n+1)
      · exact (min_le_left _ _).trans (hbound t hp)
      · exact (min_le_right _ _).trans (hnext t ⟨(le_of_not_ge hp),ht⟩)
  intro i T
  obtain ⟨n,hn⟩ := hcover T
  obtain ⟨ε,hε,hbound⟩ := hprefix n i
  exact ⟨ε,hε,fun t ht => hbound t (ht.trans hn)⟩

end
end InfiniteDyson
