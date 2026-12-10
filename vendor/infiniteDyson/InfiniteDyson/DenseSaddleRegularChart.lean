module

public import InfiniteDyson.DenseSaddleTailChart
public import InfiniteDyson.DenseSaddleLocalChartBound

/-! Both regular tails in (5.36)–(5.38), including the optional origin
comparison. The positive graph uses the two-dimensional crossing bound.
The negative graph has uniformly separated real coordinates. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

theorem exists_denseSaddle_regularChart_L1 {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℕ → ℝ} {N : ℕ} (ha : PositiveRootSequence a)
      {t x u U r₀ : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hU : 1 ≤ U) (hu : u ∈ Icc U r₀)
      (H : ℝ → ℝ) (hH : Continuous H) (hPos : ∀ r ∈ Icc U r₀, 0 < H r)
      (hcritical : t * denseSaddleResolvent a N 2 u (H u) = 1)
      (hcount : c * H u ^ 2 ≤ (densePairRoots a N (Icc (u - H u) (u + H u))).toReal)
      (hSlope : ∀ r ∈ Icc U r₀, |deriv H r| ≤ L)
      (hLip : ∀ r ∈ Icc U r₀, |H r - H u| ≤ L * |r - u|)
      (hgap : ∀ r ∈ Icc U r₀,
        (c / 24) * (r - u) ^ 2 ≤ denseSaddleVerticalPhase a N t r x (H r) -
          denseSaddleVerticalPhase a N t u x (H u))
      (reflect : Bool) (sign : ℝ) (hsign : |sign| = 1) (ε : Bool),
      let f := denseVerticalChartIntegrand a N ε t x (denseTailGraphPoint reflect H sign)
        (denseTailGraphTangent reflect (deriv H) sign) u
      IntegrableOn f (Icc U r₀ ×ˢ (univ : Set ℝ)) ∧
        (∫ p in Icc U r₀ ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C := by
  let κ := c / 24
  let V := 2 * Real.sqrt (Real.pi / κ)
  let G := 1 + L
  let W := G * Real.sqrt (Real.pi / κ)
  let C₀ := G * (1 + L) * (2 * Real.pi * Real.sqrt (Real.pi / κ))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀, G]; positivity
  refine ⟨C₀ + 2 * W * V, by positivity, ?_⟩
  intro a N ha t x u U r₀ ht hx hU hu H hH hPos hcritical hcount hSlope hLip hgap reflect sign hsign ε
  dsimp only
  let Z := denseTailGraphPoint reflect H sign
  let g := denseTailGraphTangent reflect (deriv H) sign
  let p := fun r => κ * (r - u) ^ 2
  let A := Icc U r₀
  have hA : MeasurableSet A := measurableSet_Icc
  have hv : 0 < H u := hPos u hu
  have hRoots (j : ℕ) (_ : j < N) : a (j + 1) ≠ 0 := (ha.1 _ (by omega)).ne'
  have hZ := (continuous_denseTailGraphPoint reflect hH sign).measurable
  have hg := measurable_denseTailGraphTangent reflect (measurable_deriv H) sign
  have hp : Measurable p := by unfold p; fun_prop
  have hgBd (r : ℝ) (hr : r ∈ A) : ‖g r‖ ≤ G :=
    (denseTailGraphTangent_norm_le reflect (deriv H) hsign r).trans (by
      dsimp only [G]
      linarith only [hSlope r hr])
  have hZNorm (r : ℝ) (hr : r ∈ A) : 1 ≤ ‖Z r‖ :=
    hU.trans (hr.1.trans ((le_abs_self r).trans (denseTailGraphPoint_norm_ge reflect H sign r)))
  have hZ₀ (r : ℝ) (hr : r ∈ A) : Z r ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hZNorm r hr))
  have hOr (r : ℝ) (hr : r ∈ A) : ‖Z r‖⁻¹ ≤ 1 :=
    (inv_le_inv₀ (zero_lt_one.trans_le (hZNorm r hr)) zero_lt_one).mpr (hZNorm r hr)
      |>.trans_eq inv_one
  have hQ (r : ℝ) (hr : r ∈ A) : denseSaddlePairedPolynomial a N (Z r) ≠ 0 :=
    denseTailGraphPoint_poly_ne_zero ha reflect hsign (Or.inl (hPos r hr))
  have hGain (r : ℝ) (hr : r ∈ A) : p r ≤ denseSaddleRealPhase a N t x (Z r) -
      denseSaddleVerticalPhase a N t u x (H u) := by
    rw [denseSaddleRealPhase_denseTailGraphPoint a N ht.ne' x H reflect hsign]
    have hRx : 0 ≤ 2 * r * x / t := by
      have hR := zero_le_one.trans (hU.trans hr.1)
      positivity
    have h0 : p r ≤ denseSaddleVerticalPhase a N t r x (H r) -
        denseSaddleVerticalPhase a N t u x (H u) := hgap r hr
    cases reflect <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, add_zero] <;>
      linarith only [h0, hRx]
  obtain ⟨hiW, hbW⟩ := denseSaddle_weight_bound_of_quadratic hA hg hG hκ hgBd (u := u)
  cases reflect
  · have hGap' (r : ℝ) (hr : r ∈ A) : κ * (r - u) ^ 2 ≤
        denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (H r : ℂ)) -
          denseSaddleVerticalPhase a N t u x (H u) := by
      rw [denseSaddleRealPhase_vertical]
      exact hgap r hr
    have heZ : Z = denseSaddleGraphPoint H sign := rfl
    obtain ⟨hi, hb⟩ := integrableOn_and_integral_norm_denseSaddleLocalChart_le hRoots ht hv hc hL hG
      hcritical hcount hH.continuousOn hPos hLip hGap' hg.aestronglyMeasurable hgBd hsign
    rw [← heZ] at hi hb
    cases ε
    · exact ⟨hi, hb.trans (le_add_of_nonneg_right (by positivity))⟩
    · obtain ⟨hic, hbc⟩ := denseVerticalChart_origin_correction_bound hRoots ht hv hc zero_le_one hcritical
        hcount hA hZ hg hp hQ hGain hiW hOr
      obtain ⟨hit, hbt⟩ := denseVerticalChart_true_integrable_and_norm_integral_le a N t x u hA hZ hZ₀ hi hic
      have hbc' : _ ≤ W * V := hbc.trans (by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hbW hV)
      have hb₀ : _ ≤ C₀ := hb
      refine ⟨hit, hbt.trans ((add_le_add hb₀ hbc').trans ?_)⟩
      rw [show 2 * W * V = W * V + W * V by ring]
      exact add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg hW hV))
  · have hPole (r : ℝ) (hr : r ∈ A) (s : ℝ) : ‖denseVerticalLinePoint u s - Z r‖⁻¹ ≤ 1 := by
      have he : (Z r).re = -r := denseTailGraphPoint_re true H sign r
      have hSep : 1 ≤ |u - (Z r).re| := by
        rw [he]
        exact (show 1 ≤ u - -r by linarith only [hU, hu.1, hr.1]).trans (le_abs_self _)
      simpa only [inv_one] using inv_norm_le_of_real_separation zero_lt_one hSep s
    obtain ⟨hi, hb⟩ := denseVerticalChart_separated_bound hRoots ht hv hc zero_le_one zero_le_one
      hcritical hcount hA hZ hg hp hQ hZ₀ hGain hiW hbW hPole hOr ε
    refine ⟨hi, hb.trans ?_⟩
    change (1 + 1) * W * V ≤ C₀ + 2 * W * V
    norm_num
    exact hC₀.le

end InfiniteDyson
