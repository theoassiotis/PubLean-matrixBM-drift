module

public import InfiniteDyson.DenseSaddleZContourResidues
public import InfiniteDyson.DenseSaddleVerticalPhasePairs

/-! Literal paired root indexing and branch-free normalization of the
finite source polynomial in the `z` contour. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- Finite paired node type shared with the finite native kernel bridge.
`true` is the positive root and `false` is the negative root. -/
def denseSaddleZPairNode (a : ℕ → ℝ) (N : ℕ) (p : Fin N × Bool) : ℝ :=
  if p.2 then a (p.1.val + 1) else -a (p.1.val + 1)

theorem denseSaddleZPairNode_injective {a : ℕ → ℝ} (ha : PositiveRootSequence a) (N : ℕ) :
    Function.Injective (denseSaddleZPairNode a N) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi : 1 ≤ i.val + 1 := by omega
  have hj : 1 ≤ j.val + 1 := by omega
  have hai := ha.1 _ hi
  have haj := ha.1 _ hj
  cases b <;> cases c
  · have he : i = j := Fin.ext (by
      have := ha.2.1.injOn hi hj (neg_injective (by simpa [denseSaddleZPairNode] using h))
      omega)
    exact congrArg (fun k => (k, false)) he
  · have hh : -a (i.val + 1) = a (j.val + 1) := by simpa [denseSaddleZPairNode] using h
    linarith
  · have hh : a (i.val + 1) = -a (j.val + 1) := by simpa [denseSaddleZPairNode] using h
    linarith
  · have he : i = j := Fin.ext (by
      have := ha.2.1.injOn hi hj (by simpa [denseSaddleZPairNode] using h)
      omega)
    exact congrArg (fun k => (k, true)) he

private theorem pair_ratio_eq {r : ℂ} (hr : r ≠ 0) (w z : ℂ) :
    ((w + r) / (z + r)) * ((w - r) / (z - r)) =
      (1 - w ^ 2 / r ^ 2) / (1 - z ^ 2 / r ^ 2) := by
  rw [div_mul_div_comm]
  have hN (x : ℂ) : (x + r) * (x - r) = (-r ^ 2) * (1 - x ^ 2 / r ^ 2) := by
    field_simp
    ring
  rw [hN w, hN z]
  exact mul_div_mul_left _ _ (neg_ne_zero.mpr (pow_ne_zero 2 hr))

/-- The node product is exactly the quotient of the source paired
polynomials, including points where either numerator polynomial vanishes. -/
theorem prod_denseSaddleZPairNode_ratio {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (N : ℕ) (w z : ℂ) :
    (∏ p : Fin N × Bool, (w - (denseSaddleZPairNode a N p : ℂ)) /
      (z - (denseSaddleZPairNode a N p : ℂ))) =
      denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, denseSaddleZPairNode, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_neg, sub_neg_eq_add]
  have hPair (i : Fin N) :
      ((w - (a (i.val + 1) : ℂ)) / (z - (a (i.val + 1) : ℂ))) *
        ((w + (a (i.val + 1) : ℂ)) / (z + (a (i.val + 1) : ℂ))) =
        (1 - w ^ 2 / (a (i.val + 1) : ℂ) ^ 2) / (1 - z ^ 2 / (a (i.val + 1) : ℂ) ^ 2) := by
    rw [mul_comm]
    exact pair_ratio_eq (Complex.ofReal_ne_zero.mpr (ha.1 (i.val + 1) (by omega)).ne') w z
  simp_rw [hPair]
  rw [Finset.prod_div_distrib]
  unfold denseSaddlePairedPolynomial
  rw [Fin.prod_univ_eq_prod_range (fun j => (1 : ℂ) - w ^ 2 / (a (j + 1) : ℂ) ^ 2) N,
    Fin.prod_univ_eq_prod_range (fun j => (1 : ℂ) - z ^ 2 / (a (j + 1) : ℂ) ^ 2) N]

end InfiniteDyson
