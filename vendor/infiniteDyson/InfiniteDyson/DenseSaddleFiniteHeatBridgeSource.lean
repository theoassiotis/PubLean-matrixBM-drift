module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeNative
public import InfiniteDyson.DenseSaddleZContourSourceCover

/-! The complete finite source formula on its literal fixed-core and
positive/reflected-negative tail contours, derived from the native kernel. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial Topology
namespace InfiniteDyson
noncomputable section

theorem denseSaddleSourceZContourIntegral_gaussian_native
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (t : ℝ≥0) (x : ℝ) {w : ℂ} (hw : R < w.re)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleSourceZContourIntegral a m δ
      (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) * ((w-z)⁻¹ *
        (denseSaddleNativePolynomial a origin N w / denseSaddleNativePolynomial a origin N z)))
      H H' U R =
      (2*(Real.pi:ℂ)*Complex.I) *
        ∑ i : denseSaddleNativePoleIndex origin N,
          Complex.exp (-(((x-denseSaddleNativePoleNode a origin N i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
            finiteLagrangeWeight univ (fun j => (denseSaddleNativePoleNode a origin N j:ℂ)) i w := by
  rw [denseSaddleSourceZContourIntegral_native ha origin hm hN hLeft hRight hUR hR hδ
    hinside hsep (differentiable_denseSaddlePoleGaussian t x) hw hH hPos hZero hdH hiH]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((denseSaddleNativePoleNode a origin N i:ℂ)-x)^2 =
    ((x-denseSaddleNativePoleNode a origin N i:ℝ):ℂ)^2 by push_cast; ring]
  ring

/-- Exact finite right-line formula on the actual source partition. All
coverage and multiplicity facts are derived from the source roots; there
is no abstract contour-cover, root-count, or density hypothesis. -/
theorem finiteGaussianHeatDualKernel_diagonal_source
    {n : ℕ} {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (e : Fin n ≃ denseSaddleNativePoleIndex origin N)
    {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (hB : R < B)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
          ((2*(Real.pi:ℂ)*Complex.I)⁻¹ *
            denseSaddleSourceZContourIntegral a m δ
              (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
                ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
                  (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
                    denseSaddleNativePolynomial a origin N z))) H H' U R) := by
  rw [finiteGaussianHeatDualKernel_diagonal_vertical_integral_sum e _ t ht x B]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  rw [denseSaddleSourceZContourIntegral_gaussian_native ha origin hm hN hLeft hRight hUR hR hδ
    hinside hsep t x (by simpa using hB) hH hPos hZero hdH hiH,
    inv_mul_cancel_left₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)]

/-- Absolute convergence of the actual finite source contour expression
on its right vertical line, including the optional origin atom. -/
theorem integrable_verticalGaussian_source
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {U R δ : ℝ}
    (hLeft : a m < U) (hRight : U < a (m+1)) (hUR : U < R) (hR : a N < R) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ) (hB : R < B)
    {H H' : ℝ → ℝ} (hH : ContinuousOn H (Icc U R))
    (hPos : ∀ u ∈ Ico U R, 0 < H u) (hZero : H R = 0)
    (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      denseSaddleSourceZContourIntegral a m δ
        (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))) *
          ((((B:ℂ)+Complex.I*(s:ℂ))-z)⁻¹ *
            (denseSaddleNativePolynomial a origin N ((B:ℂ)+Complex.I*(s:ℂ)) /
              denseSaddleNativePolynomial a origin N z))) H H' U R) volume := by
  have hi := integrable_verticalGaussian_finiteLagrangeSum (denseSaddleNativePoleNode a origin N)
    (fun i => Complex.exp (-(((x-denseSaddleNativePoleNode a origin N i:ℝ):ℂ)^2)/(2*(t:ℂ)))) t ht x B
  convert hi.const_mul (2*(Real.pi:ℂ)*Complex.I) using 1
  funext s
  rw [denseSaddleSourceZContourIntegral_gaussian_native ha origin hm hN hLeft hRight hUR hR hδ
    hinside hsep t x (by simpa using hB) hH hPos hZero hdH hiH]
  ring

end
end InfiniteDyson
