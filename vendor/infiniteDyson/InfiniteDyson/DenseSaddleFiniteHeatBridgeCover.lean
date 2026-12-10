module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeContour
public import InfiniteDyson.DenseSaddleZContourSignedCover

/-! The exact native finite diagonal on a finite cover by ordinary and
reflected source loops. Every finite pole is counted exactly once. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial Topology
namespace InfiniteDyson
noncomputable section

theorem sum_denseSaddleSignedZContourIntegral_gaussian_all_poles
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → ℝ) (ha : Function.Injective a) (t : ℝ≥0) (x : ℝ)
    (reflected : κ → Bool) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ) (w : ℂ)
    (hUR : ∀ k, U k < R k) (hw : ∀ k, (if reflected k then -U k else R k) < w.re)
    (hUa : ∀ k i, a i ≠ if reflected k then -U k else U k)
    (hRa : ∀ k i, a i ≠ if reflected k then -R k else R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, ∃ k, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k))
    (hUnique : ∀ i k l, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) →
      a i ∈ denseSaddleSignedPoleInterval (reflected l) (U l) (R l) → k = l) :
    (∑ k, denseSaddleSignedZContourIntegral (reflected k)
      (denseSaddleFiniteRationalIntegrand a
        (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ)))) w)
      (H k) (H' k) (U k) (R k)) =
      (2*(Real.pi:ℂ)*Complex.I) *
        ∑ i : ι, Complex.exp (-(((x-a i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
          finiteLagrangeWeight univ (fun j => (a j:ℂ)) i w := by
  have hz := sum_denseSaddleSignedZContourIntegral_finite_rational a ha
    (differentiable_denseSaddlePoleGaussian t x) univ reflected H H' U R w
    hUR hw hUa hRa hH hPos hZero hdH hiH
    (fun i => by simp only [Finset.mem_univ, iff_true]; exact hCover i) hUnique
  rw [hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((a i:ℂ)-x)^2 = ((x-a i:ℝ):ℂ)^2 by push_cast; ring]
  ring

/-- Full finite source contour formula, including both reflected tails
and ordinary core loops, obtained from the literal native heat/dual kernel. -/
theorem finiteGaussianHeatDualKernel_diagonal_source_cover
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ}
    (e : Fin n ≃ ι) (a : ι → ℝ) (ha : Function.Injective a)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ)
    (reflected : κ → Bool) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ)
    (hUR : ∀ k, U k < R k) (hB : ∀ k, (if reflected k then -U k else R k) < B)
    (hUa : ∀ k i, a i ≠ if reflected k then -U k else U k)
    (hRa : ∀ k i, a i ≠ if reflected k then -R k else R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, ∃ k, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k))
    (hUnique : ∀ i k l, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) →
      a i ∈ denseSaddleSignedPoleInterval (reflected l) (U l) (R l) → k = l) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
          ((2*(Real.pi:ℂ)*Complex.I)⁻¹ *
            ∑ k, denseSaddleSignedZContourIntegral (reflected k)
              (denseSaddleFiniteRationalIntegrand a
                (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))))
                ((B:ℂ)+Complex.I*(s:ℂ))) (H k) (H' k) (U k) (R k)) := by
  rw [finiteGaussianHeatDualKernel_diagonal_vertical_integral_sum e a t ht x B]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [sum_denseSaddleSignedZContourIntegral_gaussian_all_poles a ha t x
    reflected H H' U R ((B:ℂ)+Complex.I*(s:ℂ)) hUR (fun k => by simpa using hB k)
    hUa hRa hH hPos hZero hdH hiH hCover hUnique,
    inv_mul_cancel_left₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)]

theorem integrable_verticalGaussian_source_cover
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → ℝ) (ha : Function.Injective a)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ)
    (reflected : κ → Bool) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ)
    (hUR : ∀ k, U k < R k) (hB : ∀ k, (if reflected k then -U k else R k) < B)
    (hUa : ∀ k i, a i ≠ if reflected k then -U k else U k)
    (hRa : ∀ k i, a i ≠ if reflected k then -R k else R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, ∃ k, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k))
    (hUnique : ∀ i k l, a i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) →
      a i ∈ denseSaddleSignedPoleInterval (reflected l) (U l) (R l) → k = l) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      ∑ k, denseSaddleSignedZContourIntegral (reflected k)
        (denseSaddleFiniteRationalIntegrand a
          (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))))
          ((B:ℂ)+Complex.I*(s:ℂ))) (H k) (H' k) (U k) (R k)) volume := by
  have hi := integrable_verticalGaussian_finiteLagrangeSum a
    (fun i => Complex.exp (-(((x-a i:ℝ):ℂ)^2)/(2*(t:ℂ)))) t ht x B
  convert hi.const_mul (2*(Real.pi:ℂ)*Complex.I) using 1
  funext s
  rw [sum_denseSaddleSignedZContourIntegral_gaussian_all_poles a ha t x
    reflected H H' U R ((B:ℂ)+Complex.I*(s:ℂ)) hUR (fun k => by simpa using hB k)
    hUa hRa hH hPos hZero hdH hiH hCover hUnique]
  ring

end
end InfiniteDyson
