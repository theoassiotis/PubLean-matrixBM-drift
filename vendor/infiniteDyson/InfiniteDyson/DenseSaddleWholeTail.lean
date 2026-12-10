module

public import InfiniteDyson.DenseSaddleOuterChart
public import InfiniteDyson.DenseSaddleRegularChart
public import InfiniteDyson.DenseSaddleSourceGeometry
public import InfiniteDyson.DenseSaddleTailUniformLength

/-! The complete positive and reflected tail graphs of the finite
interior density proof. The overlap at the separator has zero length. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem denseSaddle_chart_bound_adjacent {F : ℝ × ℝ → ℂ} {U r₀ R C₁ C₂ : ℝ}
    (hU : U ≤ r₀) (hR : r₀ ≤ R)
    (hI : IntegrableOn F (Icc U r₀ ×ˢ (univ : Set ℝ)))
    (hI' : IntegrableOn F (Ioc r₀ R ×ˢ (univ : Set ℝ)))
    (hL : (∫ p in Icc U r₀ ×ˢ (univ : Set ℝ), ‖F p‖) ≤ C₁)
    (hL' : (∫ p in Ioc r₀ R ×ˢ (univ : Set ℝ), ‖F p‖) ≤ C₂) :
    IntegrableOn F (Icc U R ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc U R ×ˢ (univ : Set ℝ), ‖F p‖) ≤ C₁ + C₂ := by
  let A := Icc U r₀ ×ˢ (univ : Set ℝ)
  let B := Ioc r₀ R ×ˢ (univ : Set ℝ)
  have he : A ∪ B = Icc U R ×ˢ (univ : Set ℝ) := by
    dsimp only [A, B]
    rw [← Set.union_prod, Icc_union_Ioc_eq_Icc hU hR]
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr (fun p hp hq => ?_)
    exact (not_lt_of_ge hp.1.2) hq.1.1
  rw [← he]
  refine ⟨hI.union hI', ?_⟩
  rw [setIntegral_union hd (measurableSet_Ioc.prod MeasurableSet.univ) hI.norm hI'.norm]
  exact add_le_add hL hL'

theorem exists_denseSaddle_wholeTail_L1 {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {q t B : ℝ} (ht : 0 < t) (hB : 0 < B) (G : DenseSaddleSourceGeometry a q t)
    (hRank : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ B * (1 + (a N) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x)
      (P : G.Point N x),
      let H := denseSaddleHeight a N t
      IntervalIntegrable (deriv H) volume G.U P.rightEdge ∧
      ∀ (reflect : Bool) (sign : ℝ), |sign| = 1 → ∀ ε : Bool,
        let f := denseVerticalChartIntegrand a N ε t x (denseTailGraphPoint reflect H sign)
          (denseTailGraphTangent reflect (deriv H) sign) P.u
        IntegrableOn f (Icc G.U P.rightEdge ×ˢ (univ : Set ℝ)) ∧
          (∫ p in Icc G.U P.rightEdge ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C := by
  obtain ⟨C₁, hC₁, hRegular⟩ := exists_denseSaddle_regularChart_L1 G.c_pos G.L_pos.le
  obtain ⟨L, hL, hLength⟩ := exists_denseSaddleTail_length_bound ha ht hB
  obtain ⟨C₂, hC₂, hOuter⟩ := exists_denseSaddle_outerChart_L1 ha G.c_pos hL
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro N hN x hx P
  dsimp only
  let H := denseSaddleHeight a N t
  let r₀ := a N / 4
  have haN := ha.1 N hN
  have hUr : G.U ≤ r₀ := P.u_mem.1.trans (P.u_mem.2.trans (by dsimp only [r₀]; linarith))
  have hrN : r₀ < a N := by dsimp only [r₀]; linarith
  have hrR : r₀ < P.rightEdge := hrN.trans P.rightEdge_gt
  have hUR : G.U ≤ P.rightEdge := hUr.trans hrR.le
  have hu : P.u ∈ Icc G.U r₀ := ⟨P.u_mem.1, by dsimp only [r₀]; linarith [P.u_mem.2]⟩
  have hSep : a N / 8 ≤ r₀ - P.u := by dsimp only [r₀]; linarith [P.u_mem.2]
  obtain ⟨hI, hIₗ⟩ := hLength G.m_pos P.tail_index (zero_le_one.trans G.U_one) G.cut_left.le
    (hUr.trans hrN.le) P.rightEdge_gt (hRank N hN) P.rightEdge_eq P.tail_domain G.small_gaps
  have hI' : IntervalIntegrable (deriv H) volume G.U P.rightEdge := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hUR] at hI ⊢
    exact hI.mono' (measurable_deriv H).aestronglyMeasurable (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      linarith)
  refine ⟨hI', ?_⟩
  intro reflect sign hsign ε
  have hp (r : ℝ) (hr : r ∈ Icc G.U r₀) : 0 < H r := (G.local_control N hN r hr).1
  have hSlope (r : ℝ) (hr : r ∈ Icc G.U r₀) : |deriv H r| ≤ G.L :=
    (G.local_control N hN r hr).2.2.2.2.2.2
  have hCount := G.point_local_bounds hN P |>.2.1
  obtain ⟨hA, hAₗ⟩ := hRegular ha ht hx G.U_one hu H (continuous_denseSaddleHeight a hN ht)
    hp P.critical hCount hSlope (fun r hr => (P.local_gap r hr).1)
    (fun r hr => (P.local_gap r hr).2) reflect sign hsign ε
  obtain ⟨hD, hDₗ⟩ := hOuter hN ht hx G.U_one P.u_mem.1 hSep hrR P.rightEdge_gt
    P.rightEdge_eq P.tail_domain P.map_eq (P.local_gap r₀ ⟨hUr, le_rfl⟩).2 hCount hI hIₗ reflect sign hsign ε
  exact denseSaddle_chart_bound_adjacent hUr hrR.le hA hD hAₗ hDₗ

end InfiniteDyson
