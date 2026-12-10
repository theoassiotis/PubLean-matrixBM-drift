module

public import InfiniteDyson.DenseSaddleInversion
public import InfiniteDyson.DenseSaddleOuterPhase

/-! Uniform local graph data needed by the two-contour estimate in
Proposition 5.12. Close-root counts, slope and horizontal phase gap are
derived from the source lower and upper counts. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem exists_denseSaddle_regular_graph_control {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hC : 0 < C) (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ r → r ≤ u / 4 →
      c₀ * r * u ^ (q - 1) ≤ (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal) :
    ∃ U l r K c L : ℝ, 1 ≤ U ∧ 0 < l ∧ l < r ∧ 0 < K ∧ 0 < c ∧ 0 < L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ u ∈ Icc U (a N / 4),
        let H := denseSaddleHeight a N t
        0 < H u ∧ l * u ^ (q - 1) ≤ H u ∧ H u ≤ r * u ^ (q - 1) ∧ H u ≤ u ∧
        |denseSaddleCurveMap a N t u - u| ≤ K * u ^ (q - 1) * Real.log (2 + u) ∧
        c * H u ^ 2 ≤ (densePairRoots a N (Icc (u - H u) (u + H u))).toReal ∧
        |deriv H u| ≤ L := by
  obtain ⟨U₁, l, r, K, _, hl, hlr, hK, hCtrl⟩ := exists_denseSaddleCurve_interior_control
    ha hξ hq hq₂ hC hc₀ ht hUpper hLower
  let c := c₀ / r
  have hc : 0 < c := div_pos hc₀ (hl.trans hlr)
  obtain ⟨U₂, hCt⟩ := eventually_atTop.mp
    (eventually_denseSaddle_window_count ha hξ hq hq₂ hc₀ hl (hl.trans hlr) hLower)
  let L := Real.sqrt (1 / (t * (c / 4)))
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hH : ∀ᶠ u in atTop, r * u ^ (q - 1) ≤ u := by
    have hDecay : Tendsto (fun u : ℝ => r * u ^ (q - 2)) atTop (nhds 0) := by
      simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq₂)).const_mul r
    filter_upwards [hDecay.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℝ)] with u hu hu₀
    have h := mul_le_mul_of_nonneg_right hu.le hu₀.le
    have he : u ^ (q - 2) * u = u ^ (q - 1) := by
      calc
        _ = u ^ (q - 2) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hu₀]; congr 1; ring
    rw [mul_assoc, he, one_mul] at h
    exact h
  obtain ⟨U₃, hU₃⟩ := eventually_atTop.mp hH
  let U := max 1 (max U₁ (max U₂ U₃))
  refine ⟨U, l, r, K, c, L, le_max_left _ _, hl, hlr, hK, hc, hL, ?_⟩
  intro N hN u hu
  have h₁ : U₁ ≤ u := (le_max_left U₁ (max U₂ U₃)).trans ((le_max_right _ _).trans hu.1)
  have h₂ : U₂ ≤ u := (le_max_left U₂ U₃).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu.1))
  have h₃ : U₃ ≤ u := (le_max_right U₂ U₃).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu.1))
  obtain ⟨hv, hlo, hhi, hMap, _⟩ := hCtrl N hN u h₁ hu.2
  have hcount := (hCt u h₂ N hN hu.2 _ hlo hhi).2
  have hCount' : 4 * (c / 4) * denseSaddleHeight a N t u ^ 2 ≤
      (densePairRoots a N (Icc (u - denseSaddleHeight a N t u)
        (u + denseSaddleHeight a N t u))).toReal := by
    rw [show 4 * (c / 4) = c by ring]
    exact hcount
  have hDeriv := denseSaddleCurve_derivative_bounds_of_count a hN ht
    (show 0 < c / 4 by positivity) hv hCount'
  exact ⟨hv, hlo, hhi, hhi.trans (hU₃ u h₃), hMap, hcount, hDeriv.2.2⟩

theorem denseSaddle_regular_graph_gap_and_shear {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x u A B c L : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hU : u ∈ Icc A B)
    (hPos : ∀ r ∈ Icc A B, 0 < denseSaddleHeight a N t r)
    (hCount : ∀ r ∈ Icc A B,
      let H := denseSaddleHeight a N t
      c * H r ^ 2 ≤ (densePairRoots a N (Icc (r - H r) (r + H r))).toReal)
    (hSlope : ∀ r ∈ Icc A B, |deriv (denseSaddleHeight a N t) r| ≤ L)
    (hx : denseSaddleCurveMap a N t u = x) :
    ∀ r ∈ Icc A B, let H := denseSaddleHeight a N t
      |H r - H u| ≤ L * |r - u| ∧
      (c / 24) * (r - u) ^ 2 ≤
        denseSaddleBoundaryPhase a N t x r - denseSaddleBoundaryPhase a N t x u := by
  intro r hr
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v hv => differentiableAt_denseSaddleHeight a hN ht (hPos v hv))
      (fun v hv => by simpa only [Real.norm_eq_abs] using hSlope v hv) (convex_Icc _ _) hU hr
  · apply denseSaddleBoundaryPhase_quadratic_gap_of_count ha hN ht (by positivity)
      (convex_Icc _ _) hPos _ hU hr hx
    intro s hs
    have hFact : (4 : ℝ) * (c / 24) ≤ c := by linarith only [hc]
    exact (mul_le_mul_of_nonneg_right hFact (sq_nonneg _)).trans (hCount s hs)

end InfiniteDyson
