module

public import InfiniteDyson.DenseSaddleCurveImplicit

/-! Exact paired indexing for the finite dense saddle in §5 of
Assiotis–Li, arXiv:2609.26386v1. The optional central atom is absent. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace InfiniteDyson

/-- The literal first `N` positive roots and their two signs. -/
def finiteDenseSaddlePairIndices (N : ℕ) : Finset (ℕ × Bool) :=
  (Finset.range N) ×ˢ (Finset.univ : Finset Bool)

/-- A signed root, with the positive sign indexed by `true`. -/
def finiteDenseSaddlePairNodes (a : ℕ → ℝ) (p : ℕ × Bool) : ℝ :=
  if p.2 then a (p.1 + 1) else -a (p.1 + 1)

theorem finiteDenseSaddlePairIndices_nonempty {N : ℕ} (hN : 1 ≤ N) :
    (finiteDenseSaddlePairIndices N).Nonempty := by
  exact ⟨(0, false), by simp [finiteDenseSaddlePairIndices]; omega⟩

/-- The indexed finite saddle sum is exactly the existing paired
resolvent, without a normalizing particle-count factor. -/
theorem finiteDenseSaddleSum_pairs_eq (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    finiteDenseSaddleSum (finiteDenseSaddlePairIndices N)
      (finiteDenseSaddlePairNodes a) u v = denseSaddleResolvent a N 2 u v := by
  unfold finiteDenseSaddleSum finiteDenseSaddlePairIndices denseSaddleResolvent
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finiteDenseSaddlePairNodes, finiteDenseSaddleDenom,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add,
    denseRadialResolvent, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- The source saddle equation in the shared finite indexing. -/
theorem finiteDenseSaddleSum_pairs_equation (a : ℕ → ℝ) (N : ℕ) (t u v : ℝ) :
    t * finiteDenseSaddleSum (finiteDenseSaddlePairIndices N)
      (finiteDenseSaddlePairNodes a) u v = 1 ↔ t * denseSaddleResolvent a N 2 u v = 1 := by
  rw [finiteDenseSaddleSum_pairs_eq]


/-- The source's chosen positive paired saddle height. -/
def denseSaddleHeight (a : ℕ → ℝ) (N : ℕ) (t u : ℝ) : ℝ :=
  finiteDenseSaddleHeight (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t u

theorem denseSaddleHeight_pos_of_exists (a : ℕ → ℝ) (N : ℕ) (t u : ℝ)
    (he : ∃ v : ℝ, 0 < v ∧ t * denseSaddleResolvent a N 2 u v = 1) :
    0 < denseSaddleHeight a N t u := by
  apply (finiteDenseSaddleHeight_spec_of_exists
    (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t u _).1
  simpa only [finiteDenseSaddleSum_pairs_eq] using he

theorem denseSaddleHeight_spec (a : ℕ → ℝ) (N : ℕ) (t u : ℝ)
    (hv : 0 < denseSaddleHeight a N t u) :
    t * denseSaddleResolvent a N 2 u (denseSaddleHeight a N t u) = 1 := by
  simpa only [finiteDenseSaddleSum_pairs_eq, denseSaddleHeight] using
    finiteDenseSaddleHeight_spec (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t u hv

theorem denseSaddleHeight_eq_of_positive_solution (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hEq : t * denseSaddleResolvent a N 2 u v = 1) :
    denseSaddleHeight a N t u = v := by
  apply finiteDenseSaddleHeight_eq_of_positive_solution (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv
  rwa [finiteDenseSaddleSum_pairs_eq]

theorem differentiableAt_denseSaddleHeight (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    DifferentiableAt ℝ (denseSaddleHeight a N t) u :=
  differentiableAt_finiteDenseSaddleHeight (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv

end InfiniteDyson
