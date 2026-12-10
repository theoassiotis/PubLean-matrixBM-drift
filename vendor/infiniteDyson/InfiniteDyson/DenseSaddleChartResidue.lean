module

public import InfiniteDyson.DenseSaddleTailChart

/-! The exact crossing contribution of the oriented graph charts in
(5.42), and the vanishing residue on pieces to the left. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem denseVerticalChartResidue_of_left {Z g : ℝ → ℂ} {A : Set ℝ} {u : ℝ}
    (hA : MeasurableSet A) (hLeft : ∀ r ∈ A, (Z r).re ≤ u) : denseVerticalChartResidue Z g A u = 0 := by
  unfold denseVerticalChartResidue
  suffices he : (fun r => g r * (if u < (Z r).re then (1 : ℂ) else 0)) =ᵐ[volume.restrict A]
      fun _ => 0 by rw [integral_congr_ae he, integral_zero]
  filter_upwards [ae_restrict_mem hA] with r hr
  simp [not_lt_of_ge (hLeft r hr)]

theorem denseVerticalChartResidue_graph_pair {H : ℝ → ℝ} {U u R : ℝ}
    (hU : U ≤ u) (huR : u ≤ R) (hCont : ContinuousOn H (Icc U R))
    (hDiff : ∀ r ∈ Ioo U R, DifferentiableAt ℝ H r)
    (hInt : IntervalIntegrable (deriv H) volume U R) (h₀ : H R = 0) :
    denseVerticalChartResidue (denseSaddleGraphPoint H 1) (fun r => -denseSaddleGraphTangent (deriv H) 1 r)
        (Icc U R) u +
      denseVerticalChartResidue (denseSaddleGraphPoint H (-1)) (denseSaddleGraphTangent (deriv H) (-1))
        (Icc U R) u = (2 : ℂ) * Complex.I * (H u : ℂ) := by
  let D := Icc U R
  let gPlus := denseSaddleGraphTangent (deriv H) 1
  let gMinus := denseSaddleGraphTangent (deriv H) (-1)
  have hUR : U ≤ R := hU.trans huR
  have hPlus : IntegrableOn gPlus D := (intervalIntegrable_iff_integrableOn_Icc_of_le hUR).mp
    (intervalIntegrable_denseSaddleGraphTangent hInt 1)
  have hMinus : IntegrableOn gMinus D := (intervalIntegrable_iff_integrableOn_Icc_of_le hUR).mp
    (intervalIntegrable_denseSaddleGraphTangent hInt (-1))
  have hInd (g : ℝ → ℂ) (r : ℝ) : g r * (if u < r then (1 : ℂ) else 0) = (Ioi u).indicator g r := by
    by_cases hr : u < r
    · rw [ite_eq_left hr, indicator_of_mem (show r ∈ Ioi u from hr), mul_one]
    · rw [ite_eq_right hr, indicator_of_notMem (show r ∉ Ioi u from hr), mul_zero]
  have hCut (g : ℝ → ℂ) (hi : IntegrableOn g D) :
      IntegrableOn (fun r => g r * (if u < r then (1 : ℂ) else 0)) D := by
    have e := funext (hInd g)
    rw [e]
    exact hi.indicator measurableSet_Ioi
  unfold denseVerticalChartResidue
  have hMaps (s r : ℝ) : (denseSaddleGraphPoint H s r).re = r := by
    simp [denseSaddleGraphPoint, Complex.mul_re]
  simp_rw [hMaps]
  change (∫ r in D, (-gPlus) r * (if u < r then (1 : ℂ) else 0)) +
    (∫ r in D, gMinus r * (if u < r then (1 : ℂ) else 0)) = _
  rw [← integral_add (hCut (-gPlus) hPlus.neg) (hCut gMinus hMinus)]
  dsimp only [D]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hUR]
  refine Eq.trans ?_ (integral_denseSaddleGraphCrossing hU huR hCont hDiff hInt h₀)
  congr 1
  funext r
  by_cases h : u < r <;> simp [h, gPlus, gMinus] <;> ring

end InfiniteDyson
