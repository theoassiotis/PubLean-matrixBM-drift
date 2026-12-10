module

public import InfiniteDyson.DenseSaddleInteriorKernel
public import InfiniteDyson.TheoremAFromDenseRegions

/-! Proposition 5.12 and the interior part of Theorem 5.1, including §5.8.
The checked density is the exact natural kernel for every finite paired
row, with arbitrary admissible cutoff and either origin choice. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace InfiniteDyson

theorem exists_denseSaddle_diagonal_bound_of_geometry
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {q t B : ℝ} (ht : 0 < t) (hB : 0 < B)
    (G : DenseSaddleSourceGeometry a q t)
    (hRank : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ B * (1 + (a N) ^ 2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (origin : Bool) (ζ : Configuration) (b : ℝ) (w : ExtendedInitial b),
      1 ≤ N → ζ.mass = denseRootsWithOrigin a origin N → NaturalData ζ w →
      ∀ x : ℝ, G.Rₜ ≤ |x| → 16 * |x| ≤ a N →
        (extendedKernel w t x t x).re ≤ D * (1 + |x| ^ (q - 1)) := by
  obtain ⟨C, hC, hChart⟩ := exists_denseSaddle_sourceCharts_bound ha ht hB G hRank
  let k := ((2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (t : ℂ))⁻¹
  let K := ‖k‖ * ((Fintype.card (DenseSaddleSourceChartIndex a G.m) : ℝ) * C)
  let T := G.C₁ / (Real.pi * t)
  let D := 1 + K + T
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hT : 0 ≤ T := div_nonneg G.C₁_pos.le (mul_nonneg Real.pi_pos.le ht.le)
  have hD : 0 < D := by dsimp only [D]; linarith only [hK, hT]
  refine ⟨D, hD, ?_⟩
  intro N origin ζ b w hN hMass hNat
  have hPos (x : ℝ) (hx : G.Rₜ ≤ x) (hxN : 16 * x ≤ a N) :
      (extendedKernel w t x t x).re ≤ D * (1 + x ^ (q - 1)) := by
    obtain ⟨P⟩ := G.interior N hN x hx (by linarith only [hxN])
    have hx₀ : 0 ≤ x := zero_le_one.trans (G.Rₜ_one.trans hx)
    obtain ⟨hInt, hCharts⟩ := hChart hN hx₀ P
    let H := denseSaddleHeight a N t
    let J := denseSaddleSourceCharts a G.m G.δ H (deriv H) G.U P.rightEdge
    let e := (Fintype.equivFin (denseSaddleNativePoleIndex origin N)).symm
    let τ : ℝ≥0 := ⟨t, ht.le⟩
    have hτ : τ ≠ 0 := fun h => ht.ne' (congrArg (fun s : ℝ≥0 => (s : ℝ)) h)
    have hKern : extendedKernel w t x t x =
        finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i)) τ x τ x :=
      w.extendedKernel_eq_denseSaddleNativeHeatDualKernel ζ hNat ha origin N hMass e τ τ hτ hτ x x
    have hF := G.diagonal_eq_crossing_add_chart_sum ha ht hN origin e P hInt hCharts
    have hNative : finiteGaussianHeatDualKernel (fun i => denseSaddleNativePoleNode a origin N (e i))
        τ x τ x = (H P.u / (Real.pi * t) : ℝ) +
          k * (∑ i, (J i).verticalIntegral a N origin t x P.u) := hF
    have hSum : ‖∑ i, (J i).verticalIntegral a N origin t x P.u‖ ≤
        (Fintype.card (DenseSaddleSourceChartIndex a G.m) : ℝ) * C := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : DenseSaddleSourceChartIndex a G.m, C :=
          Finset.sum_le_sum (fun i _ => (hCharts i).norm_verticalIntegral_le origin)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hError : (k * (∑ i, (J i).verticalIntegral a N origin t x P.u)).re ≤ K := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    have hHeight : H P.u / (Real.pi * t) ≤ T * x ^ (q - 1) := by
      calc
        _ ≤ (G.C₁ * x ^ (q - 1)) / (Real.pi * t) :=
          div_le_div_of_nonneg_right P.height_upper (mul_nonneg Real.pi_pos.le ht.le)
        _ = _ := by dsimp only [T]; ring
    rw [hKern, hNative, Complex.add_re, Complex.ofReal_re]
    refine (add_le_add hHeight hError).trans ?_
    dsimp only [D]
    have hPow := Real.rpow_nonneg hx₀ (q - 1)
    nlinarith only [hK, hT, hPow, mul_nonneg hK hPow]
  intro x hx hxN
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx hxN ⊢
    exact hPos x hx hxN
  · have hn : x < 0 := lt_of_not_ge h
    rw [abs_of_neg hn] at hx hxN ⊢
    rw [← w.diagonal_even_of_denseSaddleNative_naturalData ζ hNat ha origin N hMass ht x]
    exact hPos (-x) hx hxN

/-- The finite interior density estimate in the exact input format of
the dense Markov proof. In particular the optional origin case is checked. -/
theorem denseInteriorContourInput : DenseInteriorContourInput := by
  intro ξ a origin q C c₀ C₀ U₀ ha hξ hq hq₂ hC hc₀ hC₀ _hU₀ hUpper hLower t ht
  obtain ⟨G⟩ := exists_denseSaddleSourceGeometry ha hξ hq hq₂ hC hC₀ hc₀ ht hUpper hLower
  have hB : 0 < 2 * C := by positivity
  have hRank (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ≤ (2 * C) * (1 + (a N) ^ 2) :=
    denseRootRank_le_square_growth ha hξ (by linarith only [hq]) hq₂.le hC hUpper hN
  obtain ⟨D, hD, hBound⟩ := exists_denseSaddle_diagonal_bound_of_geometry ha ht hB G hRank
  exact ⟨D, G.Rₜ, hD, G.Rₜ_one, fun N ζ b w => hBound N origin ζ b w⟩



theorem theoremA_of_wegner (hWegner : DenseWegnerIntervalInput) : TheoremA :=
  theoremA_of_dense_region_inputs hWegner denseInteriorContourInput

end InfiniteDyson
