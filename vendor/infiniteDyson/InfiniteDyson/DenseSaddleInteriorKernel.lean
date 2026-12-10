module

public import InfiniteDyson.DenseSaddleSourceChartControl
public import InfiniteDyson.DenseSaddleSourceResidue
public import InfiniteDyson.DenseSaddleNaturalKernel

/-! The literal interior identity (5.42) after the contour shift. The
source's optional atom is included in the finite polynomial and the
same crossed residue occurs for either choice. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal

namespace InfiniteDyson

theorem DenseSaddleSourceGeometry.diagonal_eq_crossing_add_chart_sum
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N n : ℕ} (hN : 1 ≤ N)
    (origin : Bool) (e : Fin n ≃ denseSaddleNativePoleIndex origin N) {x C : ℝ}
    (P : G.Point N x)
    (hInt : IntervalIntegrable (deriv (denseSaddleHeight a N t)) volume G.U P.rightEdge)
    (hCharts : let H := denseSaddleHeight a N t
      let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
      ∀ i, DenseSaddleCheckedChart a N t x P.u P.rightEdge C (J i)) :
    let τ : ℝ≥0 := ⟨t, ht.le⟩
    let H := denseSaddleHeight a N t
    let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
    finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) τ x τ x =
      (H P.u / (Real.pi * t) : ℝ) +
        ((2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (t : ℂ))⁻¹ *
          ∑ i, (J i).verticalIntegral a N origin t x P.u := by
  dsimp only
  let τ : ℝ≥0 := ⟨t, ht.le⟩
  let H := denseSaddleHeight a N t
  let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
  let B := P.rightEdge + 1
  let k := 2 * (Real.pi : ℂ) * Complex.I
  let D := k ^ 2 * (t : ℂ)
  have hB : P.rightEdge < B := by dsimp only [B]; linarith
  have huR : P.u ≤ P.rightEdge := P.u_mem.2.trans (by
    have haN := ha.1 N hN
    linarith only [haN, P.rightEdge_gt])
  have hH := continuous_denseSaddleHeight a hN ht
  have hPos (r : ℝ) (hr : r ∈ Ico G.U P.rightEdge) : 0 < H r := by
    rw [← P.tail_domain] at hr
    exact (denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hr.1
  have h0 := denseSaddleHeight_rightEdge_eq_zero ha hN ht P.rightEdge_gt P.rightEdge_eq
  have hdH (r : ℝ) (hr : r ∈ Ioo G.U P.rightEdge) : HasDerivAt H (deriv H r) r :=
    (differentiableAt_denseSaddleHeight a hN ht (hPos r ⟨hr.1.le, hr.2⟩)).hasDerivAt
  have hRight (i : DenseSaddleSourceChartIndex a G.m) :=
    (hCharts i).integrable_right ht hB origin
  have hτ : τ ≠ 0 := fun h => ht.ne' (congrArg (fun s : ℝ≥0 => (s : ℝ)) h)
  have hRaw := finiteGaussianHeatDualKernel_diagonal_chart_sum_of_integrable ha origin
    G.m_pos hN e G.cut_left G.cut_right (G.rightEdge_gt_cut P) P.rightEdge_gt G.δ_pos
    G.core_inside G.core_separated τ hτ x B hB
    hH.continuousOn hPos h0 hdH hInt hRight
  have hRightForm : finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i))
      τ x τ x = D⁻¹ * ∑ i, (J i).verticalIntegral a N origin t x B := hRaw
  have hCut (reflect : Bool) (r : ℝ)
      (hr : r ∈ (denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge 1).carrier) :
      ((denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge 1).position r).re ≤ G.U := by
    have h := G.actual_tail_chord_fixed_data N reflect (deriv H) P.rightEdge
    exact G.carrier_real_le _ (h.carrier_mem r hr)
  have hCore (a₀ : ↥(denseCoreCenters a G.m)) (j : Fin 3) (r : ℝ)
      (hr : r ∈ (denseSaddleLoopCharts false (denseCoreHeight a₀ G.δ) (fun _ => -1)
        (a₀ - G.δ) (a₀ + G.δ) j).carrier) :
      ((denseSaddleLoopCharts false (denseCoreHeight a₀ G.δ) (fun _ => -1)
        (a₀ - G.δ) (a₀ + G.δ) j).position r).re ≤ G.U := by
    have h := G.core_fixed_data a₀.property j
    exact G.carrier_real_le _ (h.carrier_mem r hr)
  have hResidue : (∑ i, (J i).crossingResidue P.u) = 2 * Complex.I * (H P.u : ℂ) :=
    G.sum_sourceChart_crossingResidue ha ht hN P hInt hCut hCore
  have hEach (i : DenseSaddleSourceChartIndex a G.m) :
      (J i).verticalIntegral a N origin t x B = (J i).verticalIntegral a N origin t x P.u +
        k * (J i).crossingResidue P.u := (hCharts i).shift ht hB (huR.trans_lt hB) origin
  have hSum : (∑ i, (J i).verticalIntegral a N origin t x B) =
      (∑ i, (J i).verticalIntegral a N origin t x P.u) + k * (2 * Complex.I * (H P.u : ℂ)) := by
    simp_rw [hEach]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hResidue]
  have hNorm : D⁻¹ * (k * (2 * Complex.I * (H P.u : ℂ))) = (H P.u / (Real.pi * t) : ℝ) := by
    rw [mul_comm D⁻¹, ← div_eq_mul_inv]
    exact denseSaddleGraphCrossing_normalization ht.ne'
  change finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) τ x τ x =
    (H P.u / (Real.pi * t) : ℝ) + D⁻¹ * (∑ i, (J i).verticalIntegral a N origin t x P.u)
  rw [hRightForm, hSum, mul_add, hNorm, add_comm]

end InfiniteDyson
