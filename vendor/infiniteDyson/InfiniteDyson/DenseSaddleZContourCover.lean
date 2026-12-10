module

public import InfiniteDyson.DenseSaddleZContourResidues

/-! Finite additivity of the genuine meromorphic contour formula over
intervals that cover each selected source pole exactly once. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- A finite family of positive graph loops covers the selected real
poles once. Its sum is exactly the corresponding finite residue sum. -/
theorem sum_denseSaddleZContourIntegral_finite_rational
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → ℝ) (ha : Function.Injective a) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (S : Finset ι) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ) (w : ℂ)
    (hUR : ∀ k, U k < R k) (hw : ∀ k, R k < w.re)
    (hUa : ∀ k i, a i ≠ U k) (hRa : ∀ k i, a i ≠ R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, (∃ k, U k < a i ∧ a i < R k) ↔ i ∈ S)
    (hUnique : ∀ i k l, U k < a i ∧ a i < R k → U l < a i ∧ a i < R l → k = l) :
    (∑ k, denseSaddleZContourIntegral (denseSaddleFiniteRationalIntegrand a F w)
      (H k) (H' k) (U k) (R k)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i ∈ S, finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) := by
  classical
  rw [Finset.sum_congr rfl (fun k _ => denseSaddleZContourIntegral_finite_rational a ha hF
    (hUR k) (hw k) (hUa k) (hRa k) (hH k) (hPos k) (hZero k) (hdH k) (hiH k)),
    ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hS : Finset.univ.filter (fun i : ι => i ∈ S) = S := by ext i; simp
  rw [← hS, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · obtain ⟨k, hk⟩ := (hCover i).mpr hi
    rw [Finset.sum_eq_single k, ite_eq_left hi, ite_eq_left hk]
    · intro l _ hl
      exact ite_eq_right (fun h => hl (hUnique i l k h hk))
    · simp
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun h => hi ((hCover i).mp ⟨k, h⟩))

end InfiniteDyson
