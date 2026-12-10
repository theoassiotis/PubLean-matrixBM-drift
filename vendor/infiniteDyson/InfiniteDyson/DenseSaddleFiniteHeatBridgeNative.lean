module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeCover
public import InfiniteDyson.DenseSaddleZContourNativePairs

/-! Literal paired-polynomial source contour formula for the native finite
kernel, retaining its optional origin atom and all normalization constants. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial Topology
namespace InfiniteDyson
noncomputable section

theorem denseSaddleFiniteRationalIntegrand_native
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (F : ℂ → ℂ) (w z : ℂ) :
    denseSaddleFiniteRationalIntegrand (denseSaddleNativePoleNode a origin N) F w z =
      F z * ((w-z)⁻¹ *
        (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z)) := by
  rw [denseSaddleFiniteRationalIntegrand, prod_denseSaddleNativePoleNode_ratio ha]

theorem denseSaddleFiniteRationalIntegrand_native_fun
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (F : ℂ → ℂ) (w : ℂ) :
    denseSaddleFiniteRationalIntegrand (denseSaddleNativePoleNode a origin N) F w =
      (fun z => F z * ((w-z)⁻¹ *
        (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z))) :=
  funext (denseSaddleFiniteRationalIntegrand_native ha origin N F w)

/-- Exact finite source polynomial formula on a cover of both tails and
the core, with the optional simple central root included in the native tuple. -/
theorem finiteGaussianHeatDualKernel_diagonal_native_source_cover
    {κ : Type*} [Fintype κ] {n : ℕ}
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool) (N : ℕ)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ)
    (reflected : κ → Bool) (H H' : κ → ℝ → ℝ) (U R : κ → ℝ)
    (hUR : ∀ k, U k < R k) (hB : ∀ k, (if reflected k then -U k else R k) < B)
    (hUa : ∀ k i, denseSaddleNativePoleNode a origin N i ≠ if reflected k then -U k else U k)
    (hRa : ∀ k i, denseSaddleNativePoleNode a origin N i ≠ if reflected k then -R k else R k)
    (hH : ∀ k, ContinuousOn (H k) (Icc (U k) (R k)))
    (hPos : ∀ k u, u ∈ Ico (U k) (R k) → 0 < H k u)
    (hZero : ∀ k, H k (R k) = 0)
    (hdH : ∀ k u, u ∈ Ioo (U k) (R k) → HasDerivAt (H k) (H' k u) u)
    (hiH : ∀ k, IntervalIntegrable (H' k) volume (U k) (R k))
    (hCover : ∀ i, ∃ k, denseSaddleNativePoleNode a origin N i ∈
      denseSaddleSignedPoleInterval (reflected k) (U k) (R k))
    (hUnique : ∀ i k l,
      denseSaddleNativePoleNode a origin N i ∈ denseSaddleSignedPoleInterval (reflected k) (U k) (R k) →
      denseSaddleNativePoleNode a origin N i ∈ denseSaddleSignedPoleInterval (reflected l) (U l) (R l) → k = l) :
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
          ((2*(Real.pi:ℂ)*Complex.I)⁻¹ *
            ∑ k, denseSaddleSignedZContourIntegral (reflected k)
              (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
                ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
                  (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
                    denseSaddleNativePolynomial a origin N z)))
              (H k) (H' k) (U k) (R k)) := by
  simpa only [denseSaddleFiniteRationalIntegrand_native_fun ha] using
    finiteGaussianHeatDualKernel_diagonal_source_cover e (denseSaddleNativePoleNode a origin N)
      (denseSaddleNativePoleNode_injective ha origin N) t ht x B
      reflected H H' U R hUR hB hUa hRa hH hPos hZero hdH hiH hCover hUnique

end
end InfiniteDyson
