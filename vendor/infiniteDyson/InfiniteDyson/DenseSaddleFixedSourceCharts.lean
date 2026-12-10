module

public import InfiniteDyson.DenseSaddleFixedChartBounds
public import InfiniteDyson.DenseSaddleContourCharts

/-! Actual contour-chart adapters for the fixed core loops and the two
closing tail chords. Reflected tail chords keep their literal orientation. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- All row-uniform fixed-carrier facts for one literal source chart. -/
structure DenseSaddleFixedSourceChartData
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (C : DenseSaddleContourChart) : Prop where
  position_continuous : Continuous C.position
  tangent_measurable : Measurable C.tangent
  tangent_integrable : IntegrableOn C.tangent C.carrier
  lower_le_upper : C.lower ≤ C.upper
  carrier_mem : ∀ r ∈ C.carrier, C.position r ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M
  length_le : (∫ r in C.carrier, ‖C.tangent r‖) ≤ max (4*G.δ) (2*G.M)

/-- One fixed-chart certificate gives the genuine joint left-line bound
for both origin choices, uniformly over the source rows and spatial points. -/
theorem DenseSaddleFixedSourceChartData.left_bound
    {a : ℕ → ℝ} {q t : ℝ} {G : DenseSaddleSourceGeometry a q t}
    {C : DenseSaddleContourChart} (hC : DenseSaddleFixedSourceChartData G C)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} {x : ℝ}
    (hN : 1 ≤ N) (P : G.Point N x) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x C.position C.tangent P.u)
      (C.carrier ×ˢ (univ : Set ℝ)) ∧
      (∫ y in C.carrier ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x C.position C.tangent P.u y‖) ≤
        ((1+G.fixedCarrierLower⁻¹)*max (4*G.δ) (2*G.M))*(2*Real.sqrt (Real.pi/(G.c/24))) :=
  G.fixed_chart_bound ha ht hN P measurableSet_Icc hC.position_continuous.measurable
    hC.tangent_measurable hC.tangent_integrable hC.carrier_mem hC.length_le ε

private theorem fixedSourceChartData_of_const_tangent
    {a : ℕ → ℝ} {q t : ℝ} {G : DenseSaddleSourceGeometry a q t}
    {C : DenseSaddleContourChart} (hZ : Continuous C.position) (g : ℂ)
    (hg : ∀ r, C.tangent r=g) (hlr : C.lower ≤ C.upper)
    (hCarrier : ∀ r ∈ C.carrier, C.position r ∈ denseCoreCompactCarrier a G.m G.δ G.U G.M)
    (hLength : (C.upper-C.lower)*‖g‖ ≤ max (4*G.δ) (2*G.M)) :
    DenseSaddleFixedSourceChartData G C := by
  have he : C.tangent=(fun _ => g) := funext hg
  refine ⟨hZ,by rw [he]; exact measurable_const,?_,hlr,hCarrier,?_⟩
  · rw [he]
    exact integrableOn_const isCompact_Icc.measure_ne_top
  · rw [he]
    change (∫ r in Icc C.lower C.upper, ‖g‖) ≤ _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_const,smul_eq_mul]
    exact hLength

/-- The reflected actual closing chord is parameter-reversed at `-U`. -/
theorem denseSaddleLoopCharts_chord_position_fixed
    (reflect : Bool) (H H' : ℝ → ℝ) (U R r : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).position r =
      if reflect then denseCoreCutChord (-U) (H U) (1-r) else denseCoreCutChord U (H U) r := by
  cases reflect <;>
    simp only [denseSaddleLoopCharts_one_position,denseTailGraphPoint,Bool.false_eq_true,
      Bool.true_eq,↓reduceIte,denseSaddleGraphPoint,denseCoreCutChord,finiteContourSegment,
      denseCoreCutPoint]
  all_goals push_cast; ring

/-- Its literal oriented tangent is reversed at the reflected chord. -/
theorem denseSaddleLoopCharts_chord_tangent_fixed
    (reflect : Bool) (H H' : ℝ → ℝ) (U R r : ℝ) :
    (denseSaddleLoopCharts reflect H H' U R 1).tangent r =
      if reflect then -denseCoreCutChordTangent (H U) else denseCoreCutChordTangent (H U) := by
  cases reflect <;>
    simp only [denseSaddleLoopCharts_one_tangent,denseTailGraphPoint,Bool.false_eq_true,
      Bool.true_eq,↓reduceIte,denseSaddleGraphPoint,denseCoreCutChordTangent]
  all_goals push_cast; ring

/-- Each actual tail chord has all fixed-chart facts; its graph function
and derivative need no regularity away from the single cut point. -/
theorem DenseSaddleSourceGeometry.tail_chord_fixed_data
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (reflect : Bool) (H H' : ℝ → ℝ) (R : ℝ) (hh : 0 ≤ H G.U) (hM : H G.U ≤ G.M) :
    DenseSaddleFixedSourceChartData G (denseSaddleLoopCharts reflect H H' G.U R 1) := by
  let C := denseSaddleLoopCharts reflect H H' G.U R 1
  let g := if reflect then -denseCoreCutChordTangent (H G.U) else denseCoreCutChordTangent (H G.U)
  apply fixedSourceChartData_of_const_tangent (C := C) _ g _ _ _ _
  · change Continuous (finiteContourSegment _ _)
    unfold finiteContourSegment
    fun_prop
  · exact fun r => denseSaddleLoopCharts_chord_tangent_fixed reflect H H' G.U R r
  · exact zero_le_one
  · intro r hr
    change r ∈ Icc (0:ℝ) 1 at hr
    dsimp only [C]
    rw [denseSaddleLoopCharts_chord_position_fixed]
    cases reflect
    · exact denseCoreCutChord_mem_carrier a G.m G.δ G.U G.M (Or.inl rfl) hh hM hr
    · exact denseCoreCutChord_mem_carrier a G.m G.δ G.U G.M (Or.inr rfl) hh hM
        ⟨by linarith [hr.2],by linarith [hr.1]⟩
  · change (1-0)*‖g‖ ≤ _
    have hn : ‖g‖=2*(H G.U) := by
      dsimp [g]
      cases reflect <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte,norm_neg]
      all_goals exact norm_denseCoreCutChordTangent hh
    rw [hn]
    exact (by nlinarith : (1-0)*(2*H G.U) ≤ 2*G.M).trans (le_max_right _ _)

/-- The actual saddle-height tail chord is uniformly controlled by G. -/
theorem DenseSaddleSourceGeometry.actual_tail_chord_fixed_data
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (N : ℕ) (reflect : Bool) (H' : ℝ → ℝ) (R : ℝ) :
    DenseSaddleFixedSourceChartData G
      (denseSaddleLoopCharts reflect (denseSaddleHeight a N t) H' G.U R 1) :=
  G.tail_chord_fixed_data reflect _ H' R (denseSaddleHeight_nonneg a N t G.U) (G.cut_height N)

/-- Every actual core chart, with its upper negative tangent, belongs to
the fixed carrier and has length at most `4δ`. The certificate uses the
common maximum shared with both tail chords. -/
theorem DenseSaddleSourceGeometry.core_fixed_data
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {center : ℝ} (hcenter : center ∈ denseCoreCenters a G.m) (j : Fin 3) :
    DenseSaddleFixedSourceChartData G (denseSaddleLoopCharts false
      (denseCoreHeight center G.δ) (fun _ => -1) (center-G.δ) (center+G.δ) j) := by
  fin_cases j
  · apply fixedSourceChartData_of_const_tangent _ (-denseCoreGraphTangent 1) _ _ _ _
    · exact (continuous_denseCoreGraph center G.δ 1)
    · intro r
      simp [denseSaddleLoopCharts,denseTailGraphTangent,denseSaddleGraphTangent,denseCoreGraphTangent] <;> ring
    · change center-G.δ ≤ center+G.δ
      linarith [G.δ_pos]
    · intro r hr
      exact denseCoreGraph_mem_carrier a G.m G.δ G.U G.M hcenter (Or.inl rfl) hr
    · change ((center+G.δ)-(center-G.δ))*‖-denseCoreGraphTangent 1‖ ≤ _
      rw [norm_neg]
      have hh := norm_denseCoreGraphTangent_le (sign := 1) (by norm_num)
      exact (by nlinarith [G.δ_pos] : ((center+G.δ)-(center-G.δ))*‖denseCoreGraphTangent 1‖ ≤ 4*G.δ).trans
        (le_max_left _ _)
  · apply fixedSourceChartData_of_const_tangent _ (denseCoreChordTangent G.δ) _ _ _ _
    · exact continuous_denseCoreChord center G.δ
    · intro r
      change denseTailGraphPoint false (denseCoreHeight center G.δ) (-1) (center-G.δ)-
        denseTailGraphPoint false (denseCoreHeight center G.δ) 1 (center-G.δ)=denseCoreChordTangent G.δ
      simp only [denseTailGraphPoint,Bool.false_eq_true,↓reduceIte,denseSaddleGraphPoint,
        denseCoreHeight,denseCoreChordTangent]
      push_cast
      ring
    · exact zero_le_one
    · intro r hr
      exact denseCoreChord_mem_carrier a G.m G.δ G.U G.M hcenter hr
    · change (1-0)*‖denseCoreChordTangent G.δ‖ ≤ _
      rw [norm_denseCoreChordTangent G.δ_pos.le]
      simpa only [sub_zero,one_mul] using (le_max_left (4*G.δ) (2*G.M))
  · apply fixedSourceChartData_of_const_tangent _ (denseCoreGraphTangent (-1)) _ _ _ _
    · exact continuous_denseCoreGraph center G.δ (-1)
    · intro r
      simp [denseSaddleLoopCharts,denseTailGraphTangent,denseSaddleGraphTangent,denseCoreGraphTangent]
    · change center-G.δ ≤ center+G.δ
      linarith [G.δ_pos]
    · intro r hr
      exact denseCoreGraph_mem_carrier a G.m G.δ G.U G.M hcenter (Or.inr rfl) hr
    · change ((center+G.δ)-(center-G.δ))*‖denseCoreGraphTangent (-1)‖ ≤ _
      have hh := norm_denseCoreGraphTangent_le (sign := -1) (by norm_num)
      exact (by nlinarith [G.δ_pos] : ((center+G.δ)-(center-G.δ))*‖denseCoreGraphTangent (-1)‖ ≤ 4*G.δ).trans
        (le_max_left _ _)


/-- The tail-chord certificate in the literal full source-chart family. -/
theorem DenseSaddleSourceGeometry.tail_source_chord_fixed_data
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (N : ℕ) (reflect : Bool) (H' : ℝ → ℝ) (R : ℝ) :
    DenseSaddleFixedSourceChartData G
      (denseSaddleSourceCharts a G.m G.δ (denseSaddleHeight a N t) H' G.U R (Sum.inl reflect,1)) :=
  G.actual_tail_chord_fixed_data N reflect H' R

/-- The core certificate in the literal full source-chart family. -/
theorem DenseSaddleSourceGeometry.core_source_chart_fixed_data
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (H H' : ℝ → ℝ) (R : ℝ) (center : ↥(denseCoreCenters a G.m)) (j : Fin 3) :
    DenseSaddleFixedSourceChartData G
      (denseSaddleSourceCharts a G.m G.δ H H' G.U R (Sum.inr center,j)) :=
  G.core_fixed_data center.property j

/-- Fixed-chart data also discharge every right-line integrability
premise when the line lies strictly beyond the common real cut. -/
theorem DenseSaddleFixedSourceChartData.right_integrable
    {a : ℕ → ℝ} {q t : ℝ} {G : DenseSaddleSourceGeometry a q t}
    {C : DenseSaddleContourChart} (hC : DenseSaddleFixedSourceChartData G C)
    (N : ℕ) (ε : Bool) (ht : 0 < t) (x B : ℝ) (hB : G.U < B) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x C.position C.tangent B)
      (C.carrier ×ˢ (univ : Set ℝ)) := by
  apply C.integrable_right a N ε ht x B hC.position_continuous.continuousOn hC.tangent_integrable
  · exact fun r hr => G.pairedPolynomial_ne_zero_on_carrier N _ (hC.carrier_mem r hr)
  · exact fun r hr _ => (G.carrier_avoid _ (hC.carrier_mem r hr)).1
  · exact fun r hr => (G.carrier_real_le _ (hC.carrier_mem r hr)).trans_lt hB

end
end InfiniteDyson
