module

public import InfiniteDyson.DenseSaddleSourceTailCharts
public import InfiniteDyson.DenseSaddleChartResidue

/-! The crossing residue on the actual finite family of tail and core
charts. Only the two positively placed tail graphs meet the new line. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

noncomputable def DenseSaddleContourChart.crossingResidue (J : DenseSaddleContourChart) (u : ℝ) : ℂ :=
  denseVerticalChartResidue J.position J.tangent J.carrier u

theorem DenseSaddleContourChart.crossingResidue_eq_zero (J : DenseSaddleContourChart) {u : ℝ}
    (hLeft : ∀ r ∈ J.carrier, (J.position r).re ≤ u) : J.crossingResidue u = 0 :=
  denseVerticalChartResidue_of_left measurableSet_Icc hLeft

/-- Summing the actual crossed parts gives `z₊ − z₋`, with the source
positive orientation and coefficient in (5.42). -/
theorem DenseSaddleSourceGeometry.sum_sourceChart_crossingResidue
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (P : G.Point N x)
    (hInt : IntervalIntegrable (deriv (denseSaddleHeight a N t)) volume G.U P.rightEdge)
    (hCut : ∀ reflect : Bool, let H := denseSaddleHeight a N t
      let J := denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge 1
      ∀ r ∈ J.carrier, (J.position r).re ≤ G.U)
    (hCore : ∀ (a₀ : ↥(denseCoreCenters a G.m)) (j : Fin 3),
      let J := denseSaddleLoopCharts false (denseCoreHeight a₀ G.δ) (fun _ => -1)
        (a₀ - G.δ) (a₀ + G.δ) j
      ∀ r ∈ J.carrier, (J.position r).re ≤ G.U) :
    let H := denseSaddleHeight a N t
    let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
    ∑ i, (J i).crossingResidue P.u = 2 * Complex.I * (H P.u : ℂ) := by
  dsimp only
  let H := denseSaddleHeight a N t
  let T := fun reflect => denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge
  let C := fun a₀ : ↥(denseCoreCenters a G.m) => denseSaddleLoopCharts false
    (denseCoreHeight a₀ G.δ) (fun _ => -1) (a₀ - G.δ) (a₀ + G.δ)
  have huR : P.u ≤ P.rightEdge := P.u_mem.2.trans (by
    have hNpos := ha.1 N hN
    linarith [P.rightEdge_gt])
  have hDiff (r : ℝ) (hr : r ∈ Ioo G.U P.rightEdge) : DifferentiableAt ℝ H r := by
    have hm : r ∈ Ico G.U P.rightEdge := ⟨hr.1.le, hr.2⟩
    rw [← P.tail_domain] at hm
    exact differentiableAt_denseSaddleHeight a hN ht
      ((denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hm.1)
  have hZero := denseSaddleHeight_rightEdge_eq_zero ha hN ht P.rightEdge_gt P.rightEdge_eq
  have hArc := denseVerticalChartResidue_graph_pair P.u_mem.1 huR
    (continuous_denseSaddleHeight a hN ht).continuousOn hDiff hInt hZero
  have hZc (reflect : Bool) : (T reflect 1).crossingResidue P.u = 0 :=
    (T reflect 1).crossingResidue_eq_zero (fun r hr => (hCut reflect r hr).trans P.u_mem.1)
  have hZn₀ : (T true 0).crossingResidue P.u = 0 := by
    apply DenseSaddleContourChart.crossingResidue_eq_zero
    intro r hr
    have hrU : G.U ≤ r := hr.1
    change (denseTailGraphPoint true H 1 r).re ≤ P.u
    rw [denseTailGraphPoint_re]
    have h₁ := G.U_one
    have h₂ := P.u_mem.1
    change -r ≤ P.u
    linarith only [hrU, h₁, h₂]
  have hZn₂ : (T true 2).crossingResidue P.u = 0 := by
    apply DenseSaddleContourChart.crossingResidue_eq_zero
    intro r hr
    have hrU : G.U ≤ r := hr.1
    change (denseTailGraphPoint true H (-1) r).re ≤ P.u
    rw [denseTailGraphPoint_re]
    have h₁ := G.U_one
    have h₂ := P.u_mem.1
    change -r ≤ P.u
    linarith only [hrU, h₁, h₂]
  have hCoreZero (a₀ : ↥(denseCoreCenters a G.m)) (j : Fin 3) : (C a₀ j).crossingResidue P.u = 0 :=
    (C a₀ j).crossingResidue_eq_zero (fun r hr => (hCore a₀ j r hr).trans P.u_mem.1)
  have hPosTail : ∑ j, (T false j).crossingResidue P.u = 2 * Complex.I * (H P.u : ℂ) := by
    rw [Fin.sum_univ_three, hZc false, add_zero]
    exact hArc
  have hNegTail : ∑ j, (T true j).crossingResidue P.u = 0 := by
    rw [Fin.sum_univ_three, hZn₀, hZc true, hZn₂, add_zero, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  change (∑ reflect, ∑ j, (T reflect j).crossingResidue P.u) +
    (∑ a₀ : ↥(denseCoreCenters a G.m), ∑ j, (C a₀ j).crossingResidue P.u) = _
  simp [hPosTail, hNegTail, hCoreZero, H]

end InfiniteDyson
