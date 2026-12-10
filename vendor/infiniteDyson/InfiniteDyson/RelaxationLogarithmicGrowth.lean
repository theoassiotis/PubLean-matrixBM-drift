module
public import InfiniteDyson.RelaxationSaddleCurvatureLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The uniform imaginary-axis logarithmic growth (7.26), Assiotis–Li
arXiv:2609.26386v1, Lemma 7.8(i), HTML lines 2499–2519.

The source's root comparison and counting/tail consequences (7.15),
(7.17) are already checked. We first split the actual resolvent integral
at its own scale, giving `K*r^(q-2)`, and then integrate the checked
logarithmic series derivative from zero to `r`. This is a real-axis
implementation of the same summation/integration estimate in the source,
with no additional growth assumption. The exact central factor is
retained and bounded using `n_T≥1` and `log r≤r^q/q`.

`relaxationLogPart` is exactly `F_T-z^2/2`, so (7.26) refers to the actual
phase from (7.13). The quadratic vertical-tail corollary uses only `q<2`;
it makes no local saddle or horizontal-contour assertion. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal Classical
namespace InfiniteDyson

/-- The logarithmic part of the literal finite-time phase (7.13). -/
def relaxationLogPart (a : ℕ → ℝ) (ε : Bool) (T : ℝ) (z : ℂ) : ℂ :=
  relaxationLogPhase a ε T z - z^2/2

/-- The real logarithmic root series on the imaginary axis. -/
def realRootLogSeries (b : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' j, Real.log (1+r^2/(b j)^2)

theorem reciprocalRootLogSeries_imaginary_eq (b : ℕ → ℝ) (r : ℝ) :
    reciprocalRootLogSeries b (Complex.I*(r:ℂ)) = (realRootLogSeries b r : ℂ) := by
  unfold reciprocalRootLogSeries realRootLogSeries
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  have hp : 0 ≤ 1+r^2/(b j)^2 := by positivity
  rw [Complex.ofReal_log hp]
  congr 1
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

theorem hasDerivAt_realRootLogSeries {b : ℕ → ℝ} (hb : ∀ j, 0 < b j)
    (hs : Summable (fun j => (b j)⁻¹^2)) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (realRootLogSeries b) (2*r*reciprocalSquareSaddleSeries b r) r := by
  have hc := hasDerivAt_reciprocalRootLogSeries_imaginary hb hs hr
  have hd := (hc.comp (r:ℂ) ((hasDerivAt_id (r:ℂ)).const_mul Complex.I)).real_of_complex
  have he : (fun x : ℝ => ((reciprocalRootLogSeries b ∘ HMul.hMul Complex.I) (x:ℂ)).re) =
      realRootLogSeries b := by
    funext x
    simp only [Function.comp_apply, reciprocalRootLogSeries_imaginary_eq, Complex.ofReal_re]
  rw [he] at hd
  convert hd using 1
  simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem continuousOn_realRootLogSeries_Icc {b : ℕ → ℝ}
    (hs : Summable (fun j => (b j)⁻¹^2)) {R : ℝ} (_hR : 0 ≤ R) :
    ContinuousOn (realRootLogSeries b) (Icc 0 R) := by
  apply continuousOn_tsum (u := fun j => R^2*(b j)⁻¹^2) ?_ (hs.mul_left (R^2)) ?_
  · intro j
    exact ((continuous_const.add ((continuous_id.pow 2).div_const ((b j)^2))).log
      (fun r => ne_of_gt (by change 0 < 1+r^2/(b j)^2; positivity))).continuousOn
  · intro j r hr
    have hpos : 0 < 1+r^2/(b j)^2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have hl := Real.log_le_sub_one_of_pos hpos
    calc
      _ ≤ r^2/(b j)^2 := by linarith
      _ ≤ R^2/(b j)^2 := by gcongr; exact hr.1; exact hr.2
      _ = _ := by rw [div_eq_mul_inv, inv_pow]

/-- Splitting the resolvent integral at its own scale yields a uniform
power-law estimate from (7.15) and (7.17). -/
theorem integral_saddleKernel_le_of_count_tail (μ : Measure ℝ) {q C D r : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hr : 0 < r)
    (hi : Integrable (empiricalSaddleKernel r) μ) (hzero : μ (Iic 0) = 0)
    (hcount : μ (Ioc 0 r) ≤ ENNReal.ofReal (C*r^q))
    (htail : (∫⁻ u in Ici r, ENNReal.ofReal (u⁻¹^2) ∂μ) ≤ ENNReal.ofReal (D*r^(q-2))) :
    (∫ u, empiricalSaddleKernel r u ∂μ) ≤ (C+D)*r^(q-2) := by
  have hnon (u : ℝ) : 0 ≤ empiricalSaddleKernel r u := by unfold empiricalSaddleKernel; positivity
  have hlow : (∫ u in Ioc 0 r, empiricalSaddleKernel r u ∂μ) ≤ (r^2)⁻¹*C*r^q := by
    have hf : μ (Ioc 0 r) < ∞ := hcount.trans_lt ENNReal.ofReal_lt_top
    have hh := norm_setIntegral_le_of_norm_le_const hf (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon u)]
      unfold empiricalSaddleKernel
      exact (inv_le_inv₀ (by positivity) (sq_pos_of_pos hr)).2 (by nlinarith [sq_nonneg u]))
    have hm : (μ (Ioc 0 r)).toReal ≤ C*r^q := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*r^q)] using hh
    have hh' := hh.trans (by simpa only [Measure.real_def, mul_assoc] using
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (sq_nonneg r)))
    rw [Real.norm_eq_abs] at hh'
    exact (le_abs_self _).trans (by simpa only [mul_assoc] using hh')
  have hhigh : (∫ u in Ioi r, empiricalSaddleKernel r u ∂μ) ≤ D*r^(q-2) := by
    have hb : (∫⁻ u in Ioi r, ENNReal.ofReal (empiricalSaddleKernel r u) ∂μ) ≤ ENNReal.ofReal (D*r^(q-2)) := by
      calc
        _ ≤ ∫⁻ u in Ioi r, ENNReal.ofReal (u⁻¹^2) ∂μ := setLIntegral_mono' measurableSet_Ioi (fun u hu => by
          apply ENNReal.ofReal_le_ofReal
          unfold empiricalSaddleKernel
          rw [inv_pow]
          exact (inv_le_inv₀ (by positivity) (sq_pos_of_pos (hr.trans hu))).2 (by nlinarith [sq_nonneg r]))
        _ ≤ ∫⁻ u in Ici r, ENNReal.ofReal (u⁻¹^2) ∂μ := lintegral_mono_set Ioi_subset_Ici_self
        _ ≤ _ := htail
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := Ioi r)) (Eventually.of_forall hnon)] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D*r^(q-2))).mp hb
  have hwhole : (∫ u, empiricalSaddleKernel r u ∂μ) = ∫ u in Ioi 0, empiricalSaddleKernel r u ∂μ := by
    apply integral_eq_setIntegral
    rw [ae_iff]
    convert hzero using 1
    congr 1
    ext u
    simp
  have he := intervalIntegral.integral_interval_add_Ioi
    (hi.integrableOn (s := Ioi (0:ℝ))) (hi.integrableOn (s := Ioi r))
  rw [intervalIntegral.integral_of_le hr.le, ← hwhole] at he
  have hp : (r^2)⁻¹*r^q = r^(q-2) := by
    rw [Real.rpow_sub hr, Real.rpow_two]
    ring
  calc
    _ = (∫ u in Ioc 0 r, empiricalSaddleKernel r u ∂μ) + ∫ u in Ioi r, empiricalSaddleKernel r u ∂μ := he.symm
    _ ≤ (r^2)⁻¹*C*r^q + D*r^(q-2) := add_le_add hlow hhigh
    _ = _ := by rw [mul_right_comm _ C, hp]; ring

/-- A checked uniform resolvent bound at every positive scale. -/
theorem PowerCounting.eventually_integral_saddleKernel_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in atTop, ∀ r > 0,
      (∫ u, empiricalSaddleKernel r u ∂empiricalPositiveRootMeasure a T) ≤ K*r^(q-2) := by
  obtain ⟨C,hC,hc⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  obtain ⟨D,hD,hd⟩ := h.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
  refine ⟨C+D, add_pos hC hD, ?_⟩
  filter_upwards [hc,hd,h.eventually_relaxationLength_bounds] with T hcT hdT hT r hr
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  exact integral_saddleKernel_le_of_count_tail _ hC hD hr
    (h.integrable_empiricalPositiveRootMeasure_saddle hL hT.2.1 r)
    (empiricalPositiveRootMeasure_Iic_zero h.1 hL) (hcT _ hr) (hdT _ hr)

/-- Integrating the resolvent bound from zero gives the source's pure
`r^q` growth, without an extra logarithm at small radii. -/
theorem realRootLogSeries_div_le_of_resolvent_bound {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹^2))
    {q n K R : ℝ} (hq : 0 < q) (hR : 0 < R)
    (hbound : ∀ r > 0, n⁻¹*reciprocalSquareSaddleSeries b r ≤ K*r^(q-2)) :
    realRootLogSeries b R/n ≤ (2*K/q)*R^q := by
  let F (r : ℝ) := (2*K/q)*r^q-realRootLogSeries b r/n
  have hcont : ContinuousOn F (Icc 0 R) :=
    ((Real.continuous_rpow_const hq.le).const_mul (2*K/q)).continuousOn.sub
      ((continuousOn_realRootLogSeries_Icc hs hR.le).div_const n)
  have hder (r : ℝ) (hr : 0 < r) :
      HasDerivAt F ((2*K/q)*(q*r^(q-1))-(2*r*reciprocalSquareSaddleSeries b r)/n) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (2*K/q)).sub
      ((hasDerivAt_realRootLogSeries hb hs hr.ne').div_const n)
  have hmono : MonotoneOn F (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro r hr
      rw [interior_Icc] at hr
      exact (hder r hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hder r hr.1).deriv]
      have hh := mul_le_mul_of_nonneg_left (hbound r hr.1) (show 0 ≤ 2*r from mul_nonneg (by norm_num) hr.1.le)
      have hp : r*r^(q-2) = r^(q-1) := by
        calc
          _ = r^(1:ℝ)*r^(q-2) := by rw [Real.rpow_one]
          _ = r^(1+(q-2)) := (Real.rpow_add hr.1 _ _).symm
          _ = _ := by congr 1; ring
      have he : (2*K/q)*(q*r^(q-1)) = 2*K*r^(q-1) := by field_simp [hq.ne']
      rw [he]
      have he' : 2*r*(n⁻¹*reciprocalSquareSaddleSeries b r) =
          (2*r*reciprocalSquareSaddleSeries b r)/n := by ring
      have he'' : 2*r*(K*r^(q-2)) = 2*K*r^(q-1) := by calc
        _ = 2*K*(r*r^(q-2)) := by ring
        _ = _ := by rw [hp]
      rw [he',he''] at hh
      linarith
  have hh := hmono (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hR.le⟩)
    (show R ∈ Icc 0 R from ⟨hR.le,le_rfl⟩) hR.le
  have h0 : F 0 = 0 := by simp [F,realRootLogSeries,Real.zero_rpow hq.ne']
  rw [h0] at hh
  dsimp [F] at hh
  linarith

/-- The imaginary-axis logarithmic part, including the exact central
factor, agrees with the real series used in the growth estimate. -/
theorem relaxationLogPart_imaginary_re (a : ℕ → ℝ) (ε : Bool) (T r : ℝ) :
    (relaxationLogPart a ε T (Complex.I*(r:ℂ))).re =
      ((if ε then (1:ℝ) else 0)*Real.log |r| +
        realRootLogSeries (fun j => a (j+1)/relaxationLength a T) r)/(criticalIndex a T:ℝ) := by
  unfold relaxationLogPart relaxationLogPhase
  rw [add_sub_cancel_left, reciprocalRootLogSeries_imaginary_eq]
  have hn : (criticalIndex a T:ℂ) = ((criticalIndex a T:ℝ):ℂ) := by simp
  rw [hn,Complex.div_ofReal_re]
  cases ε <;> simp [Complex.log_re,Complex.norm_real,Real.norm_eq_abs]

/-- Equation (7.26), for the literal logarithmic part of the actual phase,
with a single constant for all large times and all nonzero imaginary radii. -/
theorem PowerCounting.eventually_relaxationLogPart_imaginary_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (r : ℝ), r ≠ 0 →
      (relaxationLogPart a ε T (Complex.I*(r:ℂ))).re ≤ C*|r|^q := by
  obtain ⟨K,hK,hbound⟩ := h.eventually_integral_saddleKernel_le
  have hq := h.2.1
  refine ⟨2*K/q+1/q, by positivity, ?_⟩
  filter_upwards [hbound,h.eventually_relaxationLength_bounds] with T hbT hT ε r hr
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hn : (1:ℝ) ≤ (criticalIndex a T:ℝ) := by exact_mod_cast hT.2.1
  have hnr : 0 < (criticalIndex a T:ℝ) := lt_of_lt_of_le zero_lt_one hn
  have habs : 0 < |r| := abs_pos.mpr hr
  have hs := realRootLogSeries_div_le_of_resolvent_bound (n := (criticalIndex a T:ℝ)) (K := K)
    (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL) (h.summable_inverseSquare_rescaledRoots T)
    h.2.1 habs (fun s hs => by
      simpa only [empiricalSaddleKernel, integral_empiricalPositiveRootMeasure_saddle] using hbT s hs)
  have heven : realRootLogSeries (fun j => a (j+1)/relaxationLength a T) |r| =
      realRootLogSeries (fun j => a (j+1)/relaxationLength a T) r := by simp [realRootLogSeries,sq_abs]
  rw [heven] at hs
  have hcentral : ((if ε then (1:ℝ) else 0)*Real.log |r|)/(criticalIndex a T:ℝ) ≤ |r|^q/q := by
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_div]
      positivity
    · simp only [↓reduceIte, one_mul]
      by_cases hl : 0 ≤ Real.log |r|
      · exact (div_le_self hl hn).trans (Real.log_le_rpow_div habs.le h.2.1)
      · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl) hnr.le).trans (by positivity)
  rw [relaxationLogPart_imaginary_re, add_div]
  exact (add_le_add hcentral hs).trans_eq (by ring)

/-- The corresponding upper bound for the full finite-time vertical phase. -/
theorem PowerCounting.eventually_relaxationLogPhase_imaginary_re_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (r : ℝ), r ≠ 0 →
      (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re ≤ -r^2/2+C*|r|^q := by
  obtain ⟨C,hC,hb⟩ := h.eventually_relaxationLogPart_imaginary_le
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with T hT ε r hr
  have hh := hT ε r hr
  have he : (relaxationLogPart a ε T (Complex.I*(r:ℂ))).re =
      (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re+r^2/2 := by
    have hz : (Complex.I*(r:ℂ))^2/2 = ((-r^2/2:ℝ):ℂ) := by
      push_cast
      rw [mul_pow,Complex.I_sq]
      ring
    rw [relaxationLogPart,Complex.sub_re,hz,Complex.ofReal_re]
    ring
  rw [he] at hh
  linarith

/-- The quadratic term dominates the source's `q<2` logarithmic growth
on the unbounded vertical tails, uniformly over all large times. -/
theorem PowerCounting.eventually_relaxationLogPhase_vertical_quadratic_tail
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (r : ℝ), R ≤ |r| →
      (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re ≤ -r^2/4 := by
  obtain ⟨C,hC,hb⟩ := h.eventually_relaxationLogPhase_imaginary_re_le
  have hp : Tendsto (fun s : ℝ => C*s^(q-2)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr h.2.2.1)).const_mul C
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hp.eventually_lt_const (by norm_num : (0:ℝ)<1/4))
  let R : ℝ := max A 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with T hT ε r hr
  have habs : 0 < |r| := hR.trans_le hr
  have hs : C*|r|^(q-2) < 1/4 := hA _ ((le_max_left _ _).trans hr)
  have hpow : |r|^q = |r|^(q-2)*r^2 := by
    rw [← sq_abs r, ← Real.rpow_two |r|, ← Real.rpow_add habs]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_right hs.le (sq_nonneg r)
  have hh := hT ε r (abs_pos.mp habs)
  rw [hpow] at hh
  nlinarith only [hh,hm]

end InfiniteDyson
