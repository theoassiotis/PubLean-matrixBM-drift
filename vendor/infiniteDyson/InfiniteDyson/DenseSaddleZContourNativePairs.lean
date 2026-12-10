module

public import InfiniteDyson.DenseSaddleZContourPairs
public import InfiniteDyson.DenseSaddleFiniteHeatBridgePairs

/-! The exact finite polynomial and simple node enumeration used by the
native finite Dyson kernel, retaining the optional origin atom. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- Finite source polynomial with its optional simple central zero. -/
def denseSaddleNativePolynomial (a : ℕ → ℝ) (origin : Bool) (N : ℕ) (z : ℂ) : ℂ :=
  (if origin then z else 1) * denseSaddlePairedPolynomial a N z

/-- Distinct positive source roots give a simple native finite tuple,
including the optional origin. -/
theorem denseSaddleNativePoleNode_injective {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ) :
    Function.Injective (denseSaddleNativePoleNode a origin N) := by
  rintro (i | p) (j | q) h
  · congr 1
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    cases origin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi hj <;> omega
  · have hp := ha.1 (q.1.val + 1) (by omega)
    cases hb : q.2 <;> simp [denseSaddleNativePoleNode, hb] at h <;> linarith
  · have hq := ha.1 (p.1.val + 1) (by omega)
    cases hb : p.2 <;> simp [denseSaddleNativePoleNode, hb] at h <;> linarith
  · exact congrArg Sum.inr (denseSaddleZPairNode_injective ha N h)

/-- Exact branch-free native source ratio. This includes zeros and the
empty pair family; no logarithmic branch convention is involved. -/
theorem prod_denseSaddleNativePoleNode_ratio {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) (N : ℕ) (w z : ℂ) :
    (∏ i : denseSaddleNativePoleIndex origin N,
      (w - (denseSaddleNativePoleNode a origin N i : ℂ)) /
        (z - (denseSaddleNativePoleNode a origin N i : ℂ))) =
      denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z := by
  change (∏ i : Fin (if origin then 1 else 0) ⊕ (Fin N × Bool),
    (w - (denseSaddleNativePoleNode a origin N i : ℂ)) /
      (z - (denseSaddleNativePoleNode a origin N i : ℂ))) = _
  rw [Fintype.prod_sum_type]
  have hPair : (∏ p : Fin N × Bool,
      (w - (denseSaddleNativePoleNode a origin N (Sum.inr p) : ℂ)) /
        (z - (denseSaddleNativePoleNode a origin N (Sum.inr p) : ℂ))) =
      denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z := by
    exact prod_denseSaddleZPairNode_ratio ha N w z
  rw [hPair]
  simp only [denseSaddleNativePoleNode, Sum.elim_inl, Complex.ofReal_zero, sub_zero]
  cases origin <;> simp [denseSaddleNativePolynomial, div_mul_div_comm]

end InfiniteDyson
