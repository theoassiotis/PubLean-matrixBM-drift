module

public import InfiniteDyson.DenseSaddleCurvePairs
public import InfiniteDyson.DenseSaddleMapDisplacement

/-! Exact paired-root form of Lemma 5.7, Assiotis–Li v1. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace InfiniteDyson

def denseSaddleCurveA (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  finiteDenseSaddleA (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) u v

def denseSaddleCurveB (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) : ℝ :=
  finiteDenseSaddleB (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) u v

/-- The real source saddle map evaluated on its actual chosen curve. -/
def denseSaddleCurveMap (a : ℕ → ℝ) (N : ℕ) (t u : ℝ) : ℝ :=
  denseSaddleMap a N t u (denseSaddleHeight a N t u)

theorem finiteDenseSaddleMap_pairs_eq (a : ℕ → ℝ) (N : ℕ) (t u : ℝ) (v : ℝ → ℝ) :
    finiteDenseSaddleMap (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t v u =
      denseSaddleMap a N t u (v u) := by
  unfold finiteDenseSaddleMap denseSaddleMap denseSaddleRealSum finiteDenseSaddlePairIndices
  rw [Finset.sum_product]
  simp only [finiteDenseSaddlePairNodes, finiteDenseSaddleDenom, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]

/-- The exact first derivative of the actual positive paired height. -/
theorem hasDerivAt_denseSaddleHeight (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    HasDerivAt (denseSaddleHeight a N t)
      (-denseSaddleCurveB a N u (denseSaddleHeight a N t u) /
        (denseSaddleHeight a N t u * denseSaddleCurveA a N u (denseSaddleHeight a N t u))) u := by
  exact (finiteDenseSaddleHeight_derivatives (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv).1

/-- The exact second identity of (5.16) for the source paired map. -/
theorem hasDerivAt_denseSaddleCurveMap (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    HasDerivAt (denseSaddleCurveMap a N t)
      (2 * t * (denseSaddleHeight a N t u ^ 2 * denseSaddleCurveA a N u (denseSaddleHeight a N t u) +
        denseSaddleCurveB a N u (denseSaddleHeight a N t u) ^ 2 /
          denseSaddleCurveA a N u (denseSaddleHeight a N t u))) u := by
  have hh := (finiteDenseSaddleHeight_derivatives (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv).2
  have hfun : finiteDenseSaddleMap (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t
      (finiteDenseSaddleHeight (finiteDenseSaddlePairIndices N) (finiteDenseSaddlePairNodes a) t) =
      denseSaddleCurveMap a N t := by
    funext x
    rw [finiteDenseSaddleMap_pairs_eq]
    rfl
  rw [hfun] at hh
  exact hh

theorem denseSaddleCurveMap_deriv_bounds (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u : ℝ} (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    0 < deriv (denseSaddleCurveMap a N t) u ∧ deriv (denseSaddleCurveMap a N t) u ≤ 2 := by
  rw [(hasDerivAt_denseSaddleCurveMap a hN ht hv).deriv]
  exact finiteDenseSaddle_derivative_bounds (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv (by
      rw [finiteDenseSaddleSum_pairs_eq]
      exact denseSaddleHeight_spec a N t u hv)

/-- Strict monotonicity required for the source saddle inversion in
Lemma 5.9, on any convex positive-height interval. -/
theorem denseSaddleCurveMap_strictMonoOn (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ u ∈ D, 0 < denseSaddleHeight a N t u) :
    StrictMonoOn (denseSaddleCurveMap a N t) D := by
  apply strictMonoOn_of_deriv_pos hD
  · intro u hu
    exact (hasDerivAt_denseSaddleCurveMap a hN ht (hPos u hu)).continuousAt.continuousWithinAt
  · intro u hu
    exact (denseSaddleCurveMap_deriv_bounds a hN ht (hPos u (interior_subset hu))).1

/-- The exact map has Lipschitz constant two on any convex
positive-height interval. -/
theorem denseSaddleCurveMap_lipschitzOnWith (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ u ∈ D, 0 < denseSaddleHeight a N t u) :
    LipschitzOnWith 2 (denseSaddleCurveMap a N t) D := by
  apply hD.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun u => deriv (denseSaddleCurveMap a N t) u)
  · intro u hu
    exact (hasDerivAt_denseSaddleCurveMap a hN ht (hPos u hu)).differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro u hu
    have hb := denseSaddleCurveMap_deriv_bounds a hN ht (hPos u hu)
    change ‖deriv (denseSaddleCurveMap a N t) u‖ ≤ (2 : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos hb.1]
    exact hb.2

end InfiniteDyson
