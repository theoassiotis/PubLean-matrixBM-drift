module

public import InfiniteDyson.DenseSaddleFiniteHeatBridgeEnumeration
public import InfiniteDyson.DenseSaddleZContourResidues

/-! Exact finite Gaussian native-kernel / positively oriented source-loop
identity. The right vertical line stays to the right of the whole loop. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial Topology

namespace InfiniteDyson
noncomputable section

theorem differentiable_denseSaddlePoleGaussian (t : ℝ≥0) (x : ℝ) :
    Differentiable ℂ (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ)))) := by
  fun_prop

theorem denseSaddleZContourIntegral_gaussian_all_poles
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a) (t : ℝ≥0) (x : ℝ)
    {H H' : ℝ → ℝ} {U R : ℝ} {w : ℂ} (hUR : U < R) (hw : R < w.re)
    (hIn : ∀ i, U < a i ∧ a i < R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    denseSaddleZContourIntegral
      (denseSaddleFiniteRationalIntegrand a
        (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ)))) w) H H' U R =
      (2*(Real.pi:ℂ)*Complex.I) *
        ∑ i : ι, Complex.exp (-(((x-a i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
          finiteLagrangeWeight univ (fun j => (a j:ℂ)) i w := by
  have hz := denseSaddleZContourIntegral_finite_rational a ha
    (differentiable_denseSaddlePoleGaussian t x) hUR hw
    (fun i => (hIn i).1.ne') (fun i => (hIn i).2.ne)
    hH hPos hZero hdH hiH
  simp only [ite_eq_left (hIn _)] at hz
  rw [hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((a i:ℂ)-x)^2 = ((x-a i:ℝ):ℂ)^2 by push_cast; ring]
  ring

/-- One actual source loop enclosing all finite poles recovers the full
native diagonal kernel after integration on any right vertical line.
No count or asymptotic input appears in this finite identity. -/
theorem finiteGaussianHeatDualKernel_diagonal_source_loop
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin n ≃ ι) (a : ι → ℝ) (ha : Function.Injective a)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ)
    {H H' : ℝ → ℝ} {U R : ℝ} (hUR : U < R) (hB : R < B)
    (hIn : ∀ i, U < a i ∧ a i < R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) t x t x =
      (((2*Real.pi*(t:ℝ) : ℝ):ℂ))⁻¹ *
        ∫ s : ℝ, denseSaddleVerticalGaussian t x B s *
          ((2*(Real.pi:ℂ)*Complex.I)⁻¹ *
            denseSaddleZContourIntegral
              (denseSaddleFiniteRationalIntegrand a
                (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))))
                ((B:ℂ)+Complex.I*(s:ℂ))) H H' U R) := by
  rw [finiteGaussianHeatDualKernel_diagonal_vertical_integral_sum e a t ht x B]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  have hz := denseSaddleZContourIntegral_gaussian_all_poles a ha t x hUR
    (w := (B:ℂ)+Complex.I*(s:ℂ)) (by simpa using hB)
    hIn hH hPos hZero hdH hiH
  rw [hz, inv_mul_cancel_left₀ (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)]

/-- The actual loop expression is absolutely integrable along the right
vertical line; the finite residue equality supplies the domination. -/
theorem integrable_verticalGaussian_source_loop
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : Function.Injective a)
    (t : ℝ≥0) (ht : t ≠ 0) (x B : ℝ)
    {H H' : ℝ → ℝ} {U R : ℝ} (hUR : U < R) (hB : R < B)
    (hIn : ∀ i, U < a i ∧ a i < R)
    (hH : ContinuousOn H (Icc U R)) (hPos : ∀ u ∈ Ico U R, 0 < H u)
    (hZero : H R = 0) (hdH : ∀ u ∈ Ioo U R, HasDerivAt H (H' u) u)
    (hiH : IntervalIntegrable H' volume U R) :
    Integrable (fun s : ℝ => denseSaddleVerticalGaussian t x B s *
      denseSaddleZContourIntegral
        (denseSaddleFiniteRationalIntegrand a
          (fun z : ℂ => Complex.exp (-((z-x)^2)/(2*(t:ℂ))))
          ((B:ℂ)+Complex.I*(s:ℂ))) H H' U R) volume := by
  have hi : Integrable (fun s : ℝ => ∑ i : ι,
      Complex.exp (-(((x-a i:ℝ):ℂ)^2)/(2*(t:ℂ))) *
        (denseSaddleVerticalGaussian t x B s *
          finiteLagrangeWeight univ (fun j => (a j:ℂ)) i
            ((B:ℂ)+Complex.I*(s:ℂ)))) volume := by
    exact integrable_finsetSum _ fun i _ =>
      (integrable_verticalGaussian_finiteLagrangeWeight a i t ht x B).const_mul _
  convert hi.const_mul (2*(Real.pi:ℂ)*Complex.I) using 1
  funext s
  rw [denseSaddleZContourIntegral_gaussian_all_poles a ha t x hUR
    (by simpa using hB) hIn hH hPos hZero hdH hiH]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end InfiniteDyson
