module

public import InfiniteDyson.DenseSaddleSourceTailCharts
public import InfiniteDyson.DenseSaddleFixedChartBounds

/-! Local chart data consumed by the exact vertical shift and the
uniform absolute bound for the source contour. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

structure DenseSaddleCheckedChart (a : ℕ → ℝ) (N : ℕ) (t x u R C : ℝ)
    (J : DenseSaddleContourChart) : Prop where
  ordered : J.lower ≤ J.upper
  continuous_position : Continuous J.position
  measurable_tangent : Measurable J.tangent
  integrable_tangent : IntegrableOn J.tangent J.carrier
  avoids : ∀ r ∈ J.carrier, denseSaddlePairedPolynomial a N (J.position r) ≠ 0 ∧
    J.position r ≠ 0 ∧ (J.position r).re ≤ R
  ae_line : ∀ᵐ r : ℝ ∂volume.restrict J.carrier, (J.position r).re ≠ u
  left : ∀ ε : Bool, let f := denseVerticalChartIntegrand a N ε t x J.position J.tangent u
    IntegrableOn f (J.carrier ×ˢ (univ : Set ℝ)) ∧
      (∫ p in J.carrier ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C

theorem DenseSaddleCheckedChart.mono_bound {a : ℕ → ℝ} {N : ℕ} {t x u R C D : ℝ}
    {J : DenseSaddleContourChart} (h : DenseSaddleCheckedChart a N t x u R C J) (hCD : C ≤ D) :
    DenseSaddleCheckedChart a N t x u R D J :=
  { ordered := h.ordered
    continuous_position := h.continuous_position
    measurable_tangent := h.measurable_tangent
    integrable_tangent := h.integrable_tangent
    avoids := h.avoids
    ae_line := h.ae_line
    left := fun e => ⟨(h.left e).1, (h.left e).2.trans hCD⟩ }

theorem DenseSaddleSourceGeometry.rightEdge_gt_cut
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {N : ℕ} {x : ℝ} (P : G.Point N x) : G.U < P.rightEdge := by
  have hU := G.U_one
  have hu := P.u_mem.1
  have hN := P.u_mem.2
  linarith only [hU, hu, hN, P.rightEdge_gt]

theorem DenseSaddleSourceGeometry.checked_fixed_chart
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {x L : ℝ}
    (P : G.Point N x) (J : DenseSaddleContourChart)
    (hOrd : J.lower ≤ J.upper) (hZ : Continuous J.position)
    (hg : Measurable J.tangent) (hgi : IntegrableOn J.tangent J.carrier)
    (hCarrier : ∀ r ∈ J.carrier, J.position r ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M)
    (hLength : (∫ r in J.carrier, ‖J.tangent r‖) ≤ L) :
    DenseSaddleCheckedChart a N t x P.u P.rightEdge
      (((1 + G.fixedCarrierLower⁻¹) * L) * (2 * Real.sqrt (Real.pi / (G.c / 24)))) J := by
  refine ⟨hOrd, hZ, hg, hgi, ?_, ?_, ?_⟩
  · intro r hr
    have hK := hCarrier r hr
    exact ⟨G.pairedPolynomial_ne_zero_on_carrier N _ hK, (G.carrier_avoid _ hK).1,
      (G.carrier_real_le _ hK).trans (G.rightEdge_gt_cut P).le⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J.carrier from measurableSet_Icc)]
      with r hr
    exact ((G.carrier_real_le _ (hCarrier r hr)).trans_lt
      (by linarith only [G.point_u_ge_cut_add_one P])).ne
  · intro ε
    exact G.fixed_chart_bound ha ht hN P measurableSet_Icc hZ.measurable hg hgi hCarrier hLength ε

theorem DenseSaddleSourceGeometry.checked_tail_graph
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {x C : ℝ}
    (P : G.Point N x)
    (hInt : IntervalIntegrable (deriv (denseSaddleHeight a N t)) volume G.U P.rightEdge)
    (hBound : let H := denseSaddleHeight a N t
      ∀ (reflect : Bool) (sign : ℝ), |sign| = 1 → ∀ ε : Bool,
        let f := denseVerticalChartIntegrand a N ε t x (denseTailGraphPoint reflect H sign)
          (denseTailGraphTangent reflect (deriv H) sign) P.u
        IntegrableOn f (Icc G.U P.rightEdge ×ˢ (univ : Set ℝ)) ∧
          (∫ p in Icc G.U P.rightEdge ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C)
    (reflect : Bool) (j : Fin 3) (hj : j ≠ 1) :
    let H := denseSaddleHeight a N t
    DenseSaddleCheckedChart a N t x P.u P.rightEdge C
      (denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge j) := by
  dsimp only
  let H := denseSaddleHeight a N t
  have hCont := continuous_denseSaddleHeight a hN ht
  have hOrd := (G.rightEdge_gt_cut P).le
  have hL := fun e => G.tail_graph_chart_L1 P hBound reflect e j hj
  fin_cases j
  · obtain ⟨hA, hAe⟩ := G.tail_graph_avoids ha ht hN P reflect (sign := 1) (by norm_num)
    refine ⟨hOrd, continuous_denseTailGraphPoint reflect hCont 1,
      (measurable_denseTailGraphTangent reflect (measurable_deriv H) 1).neg,
      (G.tail_graph_tangent_integrable P hInt reflect 1).neg, hA, hAe, hL⟩
  · exact False.elim (hj rfl)
  · obtain ⟨hA, hAe⟩ := G.tail_graph_avoids ha ht hN P reflect (sign := -1) (by norm_num)
    refine ⟨hOrd, continuous_denseTailGraphPoint reflect hCont (-1),
      measurable_denseTailGraphTangent reflect (measurable_deriv H) (-1),
      G.tail_graph_tangent_integrable P hInt reflect (-1), hA, hAe, hL⟩

end InfiniteDyson
