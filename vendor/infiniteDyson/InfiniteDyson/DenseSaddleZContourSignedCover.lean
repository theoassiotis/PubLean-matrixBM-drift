module

public import InfiniteDyson.DenseSaddleZContourReflection
public import InfiniteDyson.DenseSaddleZContourCover

/-! A finite cover combining ordinary core/positive graph loops and
reflected negative-tail graph loops, with exact residue multiplicity. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- A graph loop or its literal orientation-preserving origin reflection. -/
def denseSaddleSignedZContourIntegral (reflected : Bool) (f : ℂ → ℂ)
    (H H' : ℝ → ℝ) (U R : ℝ) : ℂ :=
  if reflected then denseSaddleReflectedZContourIntegral f H H' U R
    else denseSaddleZContourIntegral f H H' U R

/-- The real poles enclosed by an ordinary or reflected graph loop. -/
def denseSaddleSignedPoleInterval (reflected : Bool) (U R : ℝ) : Set ℝ :=
  if reflected then Ioo (-R) (-U) else Ioo U R

/-- Arbitrary finite ordinary/reflected contour covers sum the selected
residues exactly once. This combines both tails with finitely many core
loops without replacing their actual curve integrals by an abstract law. -/
theorem sum_denseSaddleSignedZContourIntegral_finite_rational
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → ℝ) (ha : Function.Injective a) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (S : Finset ι) (reflected : κ → Bool) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ) (w : ℂ)
    (hUR : ∀ k, U k < R k) (hw : ∀ k, (if reflected k then -U k else R k) < w.re)
    (hUa : ∀ k i, a i ≠ if reflected k then -U k else U k)
    (hRa : ∀ k i, a i ≠ if reflected k then -R k else R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, (∃ k, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k)) ↔ i ∈ S)
    (hUnique : ∀ i k l, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) →
      a i ∈ denseSaddleSignedPoleInterval (reflected l) (U l) (R l) → k = l) :
    (∑ k, denseSaddleSignedZContourIntegral (reflected k) (denseSaddleFiniteRationalIntegrand a F w)
      (H k) (H' k) (U k) (R k)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i ∈ S, finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) := by
  classical
  have hFormula (k : κ) :
      denseSaddleSignedZContourIntegral (reflected k) (denseSaddleFiniteRationalIntegrand a F w)
        (H k) (H' k) (U k) (R k) = (2 * (Real.pi : ℂ) * Complex.I) *
          ∑ i, if a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) then
            finiteLagrangeWeight Finset.univ (fun i => (a i : ℂ)) i w * F (a i : ℂ) else 0 := by
    cases hr : reflected k
    · simpa only [denseSaddleSignedZContourIntegral, denseSaddleSignedPoleInterval, hr,
        Bool.false_eq_true, ↓reduceIte, mem_Ioo] using
        denseSaddleZContourIntegral_finite_rational a ha hF (hUR k)
          (by simpa only [hr, Bool.false_eq_true, ↓reduceIte] using hw k)
          (by simpa only [hr, Bool.false_eq_true, ↓reduceIte] using hUa k)
          (by simpa only [hr, Bool.false_eq_true, ↓reduceIte] using hRa k)
          (hH k) (hPos k) (hZero k) (hdH k) (hiH k)
    · simpa only [denseSaddleSignedZContourIntegral, denseSaddleSignedPoleInterval, hr,
        ↓reduceIte, mem_Ioo] using
        denseSaddleReflectedZContourIntegral_finite_rational a ha hF (hUR k)
          (by simpa only [hr, ↓reduceIte] using hw k)
          (by simpa only [hr, ↓reduceIte] using hUa k)
          (by simpa only [hr, ↓reduceIte] using hRa k)
          (hH k) (hPos k) (hZero k) (hdH k) (hiH k)
  rw [Finset.sum_congr rfl (fun k _ => hFormula k), ← Finset.mul_sum, Finset.sum_comm]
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
