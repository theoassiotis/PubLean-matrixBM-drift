module

public import InfiniteDyson.DenseSaddleCheckedCharts
public import InfiniteDyson.DenseSaddleFixedSourceCharts

/-! Simultaneous absolute control of all actual finite source charts.
The number of charts and their bound are fixed before choosing the
rank cutoff or the spatial point. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem exists_denseSaddle_sourceCharts_bound {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {q t B : ℝ} (ht : 0 < t) (hB : 0 < B) (G : DenseSaddleSourceGeometry a q t)
    (hRank : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ B * (1 + (a N) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (P : G.Point N x),
      let H := denseSaddleHeight a N t
      let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
      IntervalIntegrable (deriv H) volume G.U P.rightEdge ∧
        ∀ i, DenseSaddleCheckedChart a N t x P.u P.rightEdge C (J i) := by
  obtain ⟨C₁, hC₁, hT⟩ := exists_denseSaddle_wholeTail_L1 ha ht hB G hRank
  let L := max (4 * G.δ) (2 * G.M)
  let C₂ := ((1 + G.fixedCarrierLower⁻¹) * L) * (2 * Real.sqrt (Real.pi / (G.c / 24)))
  have hC₂ : 0 ≤ C₂ := by
    have hd := G.fixedCarrierLower_pos
    have hL : 0 ≤ L := (show 0 ≤ 4 * G.δ by have := G.δ_pos; positivity).trans (le_max_left _ _)
    have hc := G.c_pos
    dsimp only [C₂]
    positivity
  refine ⟨C₁ + C₂, add_pos_of_pos_of_nonneg hC₁ hC₂, ?_⟩
  intro N hN x hx P
  dsimp only
  let H := denseSaddleHeight a N t
  let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
  obtain ⟨hInt, hBound⟩ := hT hN hx P
  refine ⟨hInt, ?_⟩
  have hFixed (i : DenseSaddleSourceChartIndex a G.m) (h : DenseSaddleFixedSourceChartData G (J i)) :
      DenseSaddleCheckedChart a N t x P.u P.rightEdge (C₁ + C₂) (J i) :=
    (G.checked_fixed_chart ha ht hN P (J i) h.lower_le_upper h.position_continuous
      h.tangent_measurable h.tangent_integrable h.carrier_mem h.length_le).mono_bound
        (le_add_of_nonneg_left hC₁.le)
  rintro ⟨b, j⟩
  rcases b with reflect | a₀
  · by_cases hj : j = 1
    · subst j
      exact hFixed (Sum.inl reflect, 1) (G.tail_source_chord_fixed_data N reflect (deriv H) P.rightEdge)
    · exact (G.checked_tail_graph ha ht hN P hInt hBound reflect j hj).mono_bound
        (le_add_of_nonneg_right hC₂)
  · exact hFixed (Sum.inr a₀, j) (G.core_source_chart_fixed_data H (deriv H) P.rightEdge a₀ j)

theorem DenseSaddleCheckedChart.integrable_right
    {a : ℕ → ℝ} {N : ℕ} {t x u R C B : ℝ} {J : DenseSaddleContourChart}
    (h : DenseSaddleCheckedChart a N t x u R C J) (ht : 0 < t) (hB : R < B) (ε : Bool) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x J.position J.tangent B)
      (J.carrier ×ˢ (univ : Set ℝ)) :=
  J.integrable_right a N ε ht x B h.continuous_position.continuousOn h.integrable_tangent
    (fun r hr => (h.avoids r hr).1) (fun r hr _ => (h.avoids r hr).2.1)
    (fun r hr => (h.avoids r hr).2.2.trans_lt hB)

theorem DenseSaddleCheckedChart.shift
    {a : ℕ → ℝ} {N : ℕ} {t x u R C B : ℝ} {J : DenseSaddleContourChart}
    (h : DenseSaddleCheckedChart a N t x u R C J) (ht : 0 < t) (hB : R < B) (huB : u < B) (ε : Bool) :
    J.verticalIntegral a N ε t x B = J.verticalIntegral a N ε t x u +
      (2 * (Real.pi : ℂ) * Complex.I) * denseVerticalChartResidue J.position J.tangent J.carrier u := by
  have hSource : ∀ᵐ r : ℝ ∂volume.restrict J.carrier,
      denseSaddlePairedPolynomial a N (J.position r) ≠ 0 ∧ (ε = true → J.position r ≠ 0) ∧
        (J.position r).re < B ∧ (J.position r).re ≠ u := by
    filter_upwards [h.ae_line, ae_restrict_mem (μ := volume)
      (show MeasurableSet J.carrier from measurableSet_Icc)] with r hr hmem
    exact ⟨(h.avoids r hmem).1, fun _ => (h.avoids r hmem).2.1,
      (h.avoids r hmem).2.2.trans_lt hB, hr⟩
  simpa only [DenseSaddleContourChart.verticalIntegral, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (denseVerticalChart_shift a N ε ht x J.position J.tangent J.carrier huB hSource
      (h.integrable_right ht hB ε) (h.left ε).1).2

theorem DenseSaddleCheckedChart.norm_verticalIntegral_le
    {a : ℕ → ℝ} {N : ℕ} {t x u R C : ℝ} {J : DenseSaddleContourChart}
    (h : DenseSaddleCheckedChart a N t x u R C J) (ε : Bool) :
    ‖J.verticalIntegral a N ε t x u‖ ≤ C := by
  unfold DenseSaddleContourChart.verticalIntegral denseVerticalChartIntegral
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (norm_integral_le_integral_norm _).trans (h.left ε).2

end InfiniteDyson
