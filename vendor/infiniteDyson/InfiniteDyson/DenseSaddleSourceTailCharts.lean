module

public import InfiniteDyson.DenseSaddleContourCharts
public import InfiniteDyson.DenseSaddleWholeTail

/-! The chart geometry and tangent integrability for the oriented
positive and reflected tail graphs used in the final contour sum. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem denseVerticalChartIntegrand_neg_tangent (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ)
    (Z g : ℝ → ℂ) (u : ℝ) :
    denseVerticalChartIntegrand a N ε t x Z (fun r => -g r) u =
      fun p => -denseVerticalChartIntegrand a N ε t x Z g u p := by
  funext p
  simp [denseVerticalChartIntegrand]

theorem DenseSaddleSourceGeometry.tail_graph_tangent_integrable
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {N : ℕ} {x : ℝ} (P : G.Point N x)
    (hInt : IntervalIntegrable (deriv (denseSaddleHeight a N t)) volume G.U P.rightEdge)
    (reflect : Bool) (sign : ℝ) :
    IntegrableOn (denseTailGraphTangent reflect (deriv (denseSaddleHeight a N t)) sign)
      (Icc G.U P.rightEdge) := by
  have hUR : G.U ≤ P.rightEdge := P.u_mem.1.trans (P.u_mem.2.trans (by
    have hPos := zero_lt_one.trans_le G.U_one
    linarith [P.rightEdge_gt, P.u_mem.1, P.u_mem.2]))
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hUR]
  have h := intervalIntegrable_denseSaddleGraphTangent hInt sign
  cases reflect
  · exact h
  · exact h.neg

theorem DenseSaddleSourceGeometry.tail_graph_avoids
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    (ha : PositiveRootSequence a) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (P : G.Point N x) (reflect : Bool) {sign : ℝ} (hsign : |sign| = 1) :
    let Z := denseTailGraphPoint reflect (denseSaddleHeight a N t) sign
    (∀ r ∈ Icc G.U P.rightEdge,
      denseSaddlePairedPolynomial a N (Z r) ≠ 0 ∧ Z r ≠ 0 ∧ (Z r).re ≤ P.rightEdge) ∧
      (∀ᵐ r : ℝ ∂volume.restrict (Icc G.U P.rightEdge), (Z r).re ≠ P.u) := by
  dsimp only
  let H := denseSaddleHeight a N t
  let Z := denseTailGraphPoint reflect H sign
  have hPos (r : ℝ) (hr : r ∈ Icc G.U P.rightEdge) : 0 < H r ∨ a N < r := by
    rcases lt_or_eq_of_le hr.2 with hp | rfl
    · left
      have hmem : r ∈ Ico G.U P.rightEdge := ⟨hr.1, hp⟩
      rw [← P.tail_domain] at hmem
      exact (denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hmem.1
    · exact Or.inr P.rightEdge_gt
  have hURpos : 0 < P.rightEdge := (ha.1 N hN).trans P.rightEdge_gt
  refine ⟨?_, ?_⟩
  · intro r hr
    have hNorm := (zero_lt_one.trans_le (G.U_one.trans hr.1)).trans_le
      ((le_abs_self r).trans (denseTailGraphPoint_norm_ge reflect H sign r))
    refine ⟨denseTailGraphPoint_poly_ne_zero ha reflect hsign (hPos r hr), norm_pos_iff.mp hNorm, ?_⟩
    rw [denseTailGraphPoint_re]
    have hr₀ := zero_le_one.trans (G.U_one.trans hr.1)
    cases reflect
    · exact hr.2
    · exact (neg_nonpos.mpr hr₀).trans hURpos.le
  · cases reflect
    · have hAE : ∀ᵐ r : ℝ ∂volume.restrict (Icc G.U P.rightEdge), r ≠ P.u :=
        (Measure.ae_ne volume P.u).filter_mono (ae_mono Measure.restrict_le_self)
      exact hAE.mono (fun r hr => by simpa [denseTailGraphPoint_re] using hr)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
      rw [denseTailGraphPoint_re]
      have h₁ := zero_lt_one.trans_le (G.U_one.trans hr.1)
      have h₂ := zero_lt_one.trans_le (G.U_one.trans P.u_mem.1)
      simp only [Bool.true_eq, ↓reduceIte]
      linarith

/-- The two actual graph charts of each tail, with the sign from their
orientation retained. -/
theorem DenseSaddleSourceGeometry.tail_graph_chart_L1
    {a : ℕ → ℝ} {q t : ℝ} (G : DenseSaddleSourceGeometry a q t)
    {N : ℕ} {x C : ℝ} (P : G.Point N x)
    (hBound : let H := denseSaddleHeight a N t
      ∀ (reflect : Bool) (sign : ℝ), |sign| = 1 → ∀ ε : Bool,
        let f := denseVerticalChartIntegrand a N ε t x (denseTailGraphPoint reflect H sign)
          (denseTailGraphTangent reflect (deriv H) sign) P.u
        IntegrableOn f (Icc G.U P.rightEdge ×ˢ (univ : Set ℝ)) ∧
          (∫ p in Icc G.U P.rightEdge ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C)
    (reflect : Bool) (ε : Bool) (j : Fin 3) (hj : j ≠ 1) :
    let H := denseSaddleHeight a N t
    let J := denseSaddleLoopCharts reflect H (deriv H) G.U P.rightEdge j
    let f := denseVerticalChartIntegrand a N ε t x J.position J.tangent P.u
    IntegrableOn f (J.carrier ×ˢ (univ : Set ℝ)) ∧
      (∫ p in J.carrier ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C := by
  fin_cases j
  · let H := denseSaddleHeight a N t
    let Z := denseTailGraphPoint reflect H 1
    let g := denseTailGraphTangent reflect (deriv H) 1
    change IntegrableOn (denseVerticalChartIntegrand a N ε t x Z (fun r => -g r) P.u)
      (Icc G.U P.rightEdge ×ˢ (univ : Set ℝ)) ∧
      (∫ p in Icc G.U P.rightEdge ×ˢ (univ : Set ℝ),
        ‖denseVerticalChartIntegrand a N ε t x Z (fun r => -g r) P.u p‖) ≤ C
    rw [denseVerticalChartIntegrand_neg_tangent]
    obtain ⟨hi, hb⟩ := hBound reflect 1 (by norm_num) ε
    exact ⟨hi.neg, by simpa only [norm_neg] using hb⟩
  · exact False.elim (hj rfl)
  · exact hBound reflect (-1) (by norm_num) ε

end InfiniteDyson
