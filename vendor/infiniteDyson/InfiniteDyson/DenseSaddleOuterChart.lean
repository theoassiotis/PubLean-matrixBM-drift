module

public import InfiniteDyson.DenseSaddleTailChart

/-! The outer part of the two tail graphs in Proposition 5.12, with
the polynomial length absorbed into the Gaussian phase loss. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

theorem exists_denseSaddle_outerChart_L1 {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (hN : 1 ≤ N)
      {t x u U R r₀ : ℝ} (ht : 0 < t) (hx₀ : 0 ≤ x) (hU : 1 ≤ U) (hu : U ≤ u)
      (hSep : a N / 8 ≤ r₀ - u) (hr₀ : r₀ < R) (hR : a N < R)
      (hEq : t * denseSaddleResolvent a N 2 R 0 = 1)
      (hTail : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R)
      (hx : denseSaddleCurveMap a N t u = x)
      (hGap : (c / 24) * (r₀ - u) ^ 2 ≤ denseSaddleBoundaryPhase a N t x r₀ -
        denseSaddleBoundaryPhase a N t x u)
      (hCount : let H := denseSaddleHeight a N t
        c * H u ^ 2 ≤ (densePairRoots a N (Icc (u - H u) (u + H u))).toReal)
      (hInt : IntervalIntegrable (fun r => 1 + |deriv (denseSaddleHeight a N t) r|) volume U R)
      (hLen : (∫ r in U..R, (1 + |deriv (denseSaddleHeight a N t) r|)) ≤ L * (1 + (a N) ^ 2))
      (reflect : Bool) (sign : ℝ) (hsign : |sign| = 1) (ε : Bool),
      let H := denseSaddleHeight a N t
      let f := denseVerticalChartIntegrand a N ε t x (denseTailGraphPoint reflect H sign)
        (denseTailGraphTangent reflect (deriv H) sign) u
      IntegrableOn f (Ioc r₀ R ×ˢ (univ : Set ℝ)) ∧
        (∫ p in Ioc r₀ R ×ˢ (univ : Set ℝ), ‖f p‖) ≤ C := by
  let κ := c / 24
  let b := κ / 64
  let d := a 1 / 8
  let W := L * (Real.exp b / b)
  have hb : 0 < b := by dsimp only [b, κ]; positivity
  have hd : 0 < d := div_pos (ha.1 1 le_rfl) (by norm_num)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hV : 0 < 2 * Real.sqrt (Real.pi / κ) := by dsimp only [κ]; positivity
  refine ⟨(d⁻¹ + 1) * W * (2 * Real.sqrt (Real.pi / κ)), by positivity, ?_⟩
  intro N hN t x u U R r₀ ht hx₀ hU hu hSep hr₀ hR hEq hTail hx hGap hCount hInt hLen reflect sign hsign ε
  dsimp only
  let H := denseSaddleHeight a N t
  let Z := denseTailGraphPoint reflect H sign
  let g := denseTailGraphTangent reflect (deriv H) sign
  let A := Ioc r₀ R
  let p := b * (a N) ^ 2
  have hA : MeasurableSet A := measurableSet_Ioc
  have haN := ha.1 N hN
  have h₁N := ha.2.1.monotoneOn (show 1 ≤ (1 : ℕ) from le_rfl) hN hN
  have hur : u ≤ r₀ := by linarith only [haN, hSep]
  have hUR : U ≤ R := (hu.trans hur).trans hr₀.le
  have hActualPos (r : ℝ) (hL : U ≤ r) (hR' : r < R) : 0 < H r := by
    have hmem : r ∈ Ico U R := ⟨hL, hR'⟩
    rw [← hTail] at hmem
    exact (denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hmem.1
  have hv : 0 < H u := hActualPos u hu (hur.trans_lt hr₀)
  have hcritical := denseSaddleHeight_spec a N t u hv
  have hRoots (j : ℕ) (_ : j < N) : a (j + 1) ≠ 0 := (ha.1 _ (by omega)).ne'
  have hZ := (continuous_denseTailGraphPoint reflect (continuous_denseSaddleHeight a hN ht) sign).measurable
  have hg := measurable_denseTailGraphTangent reflect (measurable_deriv H) sign
  have hQ (r : ℝ) (hr : r ∈ A) : denseSaddlePairedPolynomial a N (Z r) ≠ 0 := by
    apply denseTailGraphPoint_poly_ne_zero ha reflect hsign
    rcases hr.2.lt_or_eq with hInside | rfl
    · exact Or.inl (hActualPos r (hu.trans (hur.trans hr.1.le)) hInside)
    · exact Or.inr hR
  have hZNorm (r : ℝ) (hr : r ∈ A) : 1 ≤ ‖Z r‖ :=
    (hU.trans (hu.trans (hur.trans hr.1.le))).trans
      ((le_abs_self r).trans (denseTailGraphPoint_norm_ge reflect H sign r))
  have hZ₀ (r : ℝ) (hr : r ∈ A) : Z r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hZNorm r hr))
  have hOr (r : ℝ) (hr : r ∈ A) : ‖Z r‖⁻¹ ≤ 1 :=
    ((inv_le_inv₀ (zero_lt_one.trans_le (hZNorm r hr)) zero_lt_one).mpr (hZNorm r hr)).trans_eq inv_one
  have hGain (r : ℝ) (hr : r ∈ A) : p ≤ denseSaddleRealPhase a N t x (Z r) -
      denseSaddleVerticalPhase a N t u x (H u) := by
    have h₁ := denseSaddleBoundaryPhase_outer_gap ha hN ht hR hEq hTail hu hur hr₀ hx hGap r
      ⟨hr.1.le, hr.2⟩
    have h₂ : p ≤ κ * (r₀ - u) ^ 2 := by
      have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ a N / 8) hSep 2
      dsimp only [p, b]
      nlinarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ κ by dsimp only [κ]; positivity)]
    rw [denseSaddleRealPhase_denseTailGraphPoint a N ht.ne' x H reflect hsign]
    change p ≤ denseSaddleBoundaryPhase a N t x r + _ - denseSaddleBoundaryPhase a N t x u
    have hRx : 0 ≤ 2 * r * x / t := by
      have hR' := zero_le_one.trans (hU.trans (hu.trans (hur.trans hr.1.le)))
      positivity
    have h₃ : p ≤ denseSaddleBoundaryPhase a N t x r - denseSaddleBoundaryPhase a N t x u :=
      h₂.trans h₁
    cases reflect <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, add_zero] <;>
      linarith only [h₃, hRx]
  have hPole (r : ℝ) (hr : r ∈ A) (s : ℝ) : ‖denseVerticalLinePoint u s - Z r‖⁻¹ ≤ d⁻¹ := by
    apply inv_norm_le_of_real_separation hd ?_ s
    rw [denseTailGraphPoint_re]
    have hDist : d ≤ r - u := by
      dsimp only [d]
      linarith only [h₁N, hSep, hr.1]
    cases reflect
    · change d ≤ |u - r|
      exact hDist.trans (by simpa only [neg_sub] using neg_le_abs (u - r))
    · change d ≤ |u - -r|
      refine hDist.trans (le_trans ?_ (le_abs_self (u - -r)))
      have hU₀ := zero_le_one.trans (hU.trans hu)
      linarith
  have hIntAll : IntegrableOn (fun r => 1 + |deriv H r|) (Ioc U R) := hInt.1
  have hSub : A ⊆ Ioc U R := fun _ hr => ⟨(hu.trans hur).trans_lt hr.1, hr.2⟩
  have hgInt : IntegrableOn g A := (hIntAll.mono_set hSub).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun r => denseTailGraphTangent_norm_le reflect (deriv H) hsign r)
  have hNorm : (∫ r in A, ‖g r‖) ≤ L * (1 + (a N) ^ 2) := by
    have hDom := integral_mono_ae hgInt.norm (hIntAll.mono_set hSub)
      (Eventually.of_forall fun r => denseTailGraphTangent_norm_le reflect (deriv H) hsign r)
    refine hDom.trans ((setIntegral_mono_set hIntAll (Eventually.of_forall fun r => by positivity)
      (Eventually.of_forall fun _ hr => hSub hr)).trans ?_)
    rwa [← intervalIntegral.integral_of_le hUR]
  obtain ⟨hi, hbL⟩ := denseSaddle_weight_bound_of_constant hgInt hNorm (p := p)
  have hWeighted : (∫ r in A, ‖g r‖ * Real.exp (-p)) ≤ W := by
    refine hbL.trans ?_
    dsimp only [W, p]
    have h := dense_polynomial_gaussian_absorption hb 1 (a N)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
    rw [mul_assoc, show -(b * a N ^ 2) = -b * a N ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h hL.le
  exact denseVerticalChart_separated_bound hRoots ht hv hc (inv_nonneg.mpr hd.le) zero_le_one
    hcritical hCount hA hZ hg measurable_const hQ hZ₀ hGain hi hWeighted hPole hOr ε

end InfiniteDyson
