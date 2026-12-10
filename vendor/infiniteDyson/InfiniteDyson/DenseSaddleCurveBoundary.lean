module

public import InfiniteDyson.DenseSaddleCurveCounts
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact differentiation of the real boundary phase along the chosen
finite saddle curve in Assiotis–Li v1, §5.5. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace InfiniteDyson

variable {ι : Type*}

/-- Differentiating the finite logarithmic phase along a positive height
curve, before using the saddle cancellation. -/
theorem hasDerivAt_finiteDenseBoundaryPhase_raw (S : Finset ι) (a : ι → ℝ)
    {v : ℝ → ℝ} {u v' t x : ℝ} (hvd : HasDerivAt v v' u) (hv : 0 < v u) :
    HasDerivAt (fun r => finiteDenseVerticalLogPhase S a t r x (v r))
      (((u - x) - v u * v') / t +
        ∑ j ∈ S, ((u - a j) + v u * v') / finiteDenseSaddleDenom a u (v u) j) u := by
  have hlog (j : ι) : HasDerivAt
      (fun r : ℝ => Real.log (finiteDenseSaddleDenom a r (v r) j))
      ((2 * (u - a j) + 2 * v u * v') / finiteDenseSaddleDenom a u (v u) j) u := by
    have hd := (((hasDerivAt_id u).sub_const (a j)).pow 2).add (hvd.pow 2)
    have hh := hd.log (finiteDenseSaddleDenom_pos a u hv j).ne'
    convert hh using 1 <;> (try ext r) <;> simp [finiteDenseSaddleDenom]
  have hSum := HasDerivAt.sum (fun j (_ : j ∈ S) => hlog j)
  have hPoly := ((((hasDerivAt_id u).sub_const x).pow 2).sub (hvd.pow 2)).div_const (2 * t)
  have hh := hPoly.add (hSum.const_mul (1 / 2 : ℝ))
  have hh' : HasDerivAt (fun r => finiteDenseVerticalLogPhase S a t r x (v r))
      ((2 * (u - x) - 2 * v u * v') / (2 * t) +
        (1 / 2 : ℝ) * ∑ j ∈ S,
          (2 * (u - a j) + 2 * v u * v') / finiteDenseSaddleDenom a u (v u) j) u := by
    convert hh using 1 <;> (try ext r) <;>
      simp [finiteDenseVerticalLogPhase, Finset.sum_div, Finset.mul_sum] <;> ring
  apply hh'.congr_deriv
  rw [Finset.mul_sum]
  have hterms : (∑ j ∈ S,
      (1 / 2 : ℝ) * ((2 * (u - a j) + 2 * v u * v') / finiteDenseSaddleDenom a u (v u) j)) =
      ∑ j ∈ S, ((u - a j) + v u * v') / finiteDenseSaddleDenom a u (v u) j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hterms]
  ring

/-- Along an exact saddle, the height derivative cancels entirely from
the real boundary-phase derivative. -/
theorem hasDerivAt_finiteDenseBoundaryPhase (S : Finset ι) (a : ι → ℝ)
    {v : ℝ → ℝ} {u v' t x : ℝ} (ht : 0 < t) (hvd : HasDerivAt v v' u) (hv : 0 < v u)
    (hEq : t * finiteDenseSaddleSum S a u (v u) = 1) :
    HasDerivAt (fun r => finiteDenseVerticalLogPhase S a t r x (v r))
      ((finiteDenseSaddleMap S a t v u - x) / t) u := by
  apply (hasDerivAt_finiteDenseBoundaryPhase_raw S a hvd hv).congr_deriv
  have hSplit : (∑ j ∈ S, ((u - a j) + v u * v') / finiteDenseSaddleDenom a u (v u) j) =
      (∑ j ∈ S, (u - a j) / finiteDenseSaddleDenom a u (v u) j) +
        v u * v' * finiteDenseSaddleSum S a u (v u) := by
    simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, finiteDenseSaddleSum, Finset.mul_sum]
  rw [hSplit]
  unfold finiteDenseSaddleMap
  field_simp
  linear_combination (v u * v') * hEq

/-- The actual normalized-polynomial phase on the positive chosen
saddle curve. -/
def denseSaddleBoundaryPhase (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ) : ℝ :=
  denseSaddleVerticalPhase a N t u x (denseSaddleHeight a N t u)

/-- Literal polynomial boundary-phase derivative, including the
normalizing root-product constant. -/
theorem hasDerivAt_denseSaddleBoundaryPhase {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x u : ℝ}
    (ht : 0 < t) (hv : 0 < denseSaddleHeight a N t u) :
    HasDerivAt (denseSaddleBoundaryPhase a N t x)
      ((denseSaddleCurveMap a N t u - x) / t) u := by
  have hder := hasDerivAt_finiteDenseBoundaryPhase (finiteDenseSaddlePairIndices N)
    (finiteDenseSaddlePairNodes a) (x := x) ht (hasDerivAt_denseSaddleHeight a hN ht hv) hv
    (by rw [finiteDenseSaddleSum_pairs_eq]; exact denseSaddleHeight_spec a N t u hv)
  rw [finiteDenseSaddleMap_pairs_eq] at hder
  have hd := hder.sub_const (2 * ∑ j ∈ Finset.range N, Real.log |a (j + 1)|)
  apply hd.congr_of_eventuallyEq
  have hPos := eventually_finiteDenseSaddleHeight_pos_and_eq (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) ht hv
  filter_upwards [hPos] with r hr
  exact denseSaddleVerticalPhase_eq_finite ha t r x (denseSaddleHeight a N t r)
    (fun j _ => finiteDenseSaddleDenom_pos _ _ hr.1 j)

end InfiniteDyson
