module

public import InfiniteDyson.SymmetricNaturalData
public import InfiniteDyson.RelaxationVerticalPhase
public import InfiniteDyson.RelaxationEmpiricalMeasure
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Order.IntermediateValue

/-! The actual finite-time reciprocal-square saddle equation in
Assiotis–Li v1, Lemma 7.6. The phase derivative and asymptotic integral
evaluation are kept separate from the elementary crossing argument. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators Classical ENNReal

namespace InfiniteDyson

def reciprocalSquareSaddleSeries (b : ℕ → ℝ) (w : ℝ) : ℝ :=
  ∑' j, (b j ^ 2 + w ^ 2)⁻¹

private theorem reciprocalSquareSaddleTerm_le {b w : ℝ} (hb : 0 < b) :
    (b ^ 2 + w ^ 2)⁻¹ ≤ b⁻¹ ^ 2 := by
  have hp : 0 < b ^ 2 := sq_pos_of_pos hb
  simpa only [inv_pow] using
    (inv_le_inv₀ (hp.trans_le (le_add_of_nonneg_right (sq_nonneg w))) hp).2
      (le_add_of_nonneg_right (sq_nonneg w))

theorem summable_reciprocalSquareSaddleSeries {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) (w : ℝ) :
    Summable (fun j => (b j ^ 2 + w ^ 2)⁻¹) :=
  hs.of_nonneg_of_le (fun j => inv_nonneg.mpr (by positivity))
    (fun j => reciprocalSquareSaddleTerm_le (hb j))

/-- The summable inverse-square root bound is a common majorant on the
whole real axis, so the actual infinite sum is continuous. -/
theorem continuous_reciprocalSquareSaddleSeries {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) :
    Continuous (reciprocalSquareSaddleSeries b) := by
  apply continuous_tsum (u := fun j => (b j)⁻¹ ^ 2) ?_ hs ?_
  · intro j
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun w => by
        change b j ^ 2 + w ^ 2 ≠ 0
        exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hb j)) (sq_nonneg w)))
  · intro j w
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact reciprocalSquareSaddleTerm_le (hb j)

theorem strictAntiOn_reciprocalSquareSaddleSeries {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2)) :
    StrictAntiOn (reciprocalSquareSaddleSeries b) (Ioi 0) := by
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hterm (j : ℕ) : (b j ^ 2 + v ^ 2)⁻¹ < (b j ^ 2 + u ^ 2)⁻¹ := by
    apply (inv_lt_inv₀ (by positivity : 0 < b j ^ 2 + v ^ 2)
      (by positivity : 0 < b j ^ 2 + u ^ 2)).2
    nlinarith
  exact Summable.tsum_lt_tsum_of_nonneg (fun j => inv_nonneg.mpr (by positivity))
    (fun j => (hterm j).le) (hterm 0) (summable_reciprocalSquareSaddleSeries hb hs u)

/-- The scalar equation with the optional central atom retained exactly. -/
def positiveSaddleQ (ε : Bool) (n : ℝ) (b : ℕ → ℝ) (w : ℝ) : ℝ :=
  (if ε then (1 : ℝ) else 0) / (n * w ^ 2) +
    (2 / n) * reciprocalSquareSaddleSeries b w

theorem continuousOn_positiveSaddleQ {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2))
    (ε : Bool) {n : ℝ} (hn : 0 < n) : ContinuousOn (positiveSaddleQ ε n b) (Ioi 0) := by
  apply ContinuousOn.add
  · exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun w hw => ne_of_gt (mul_pos hn (sq_pos_of_pos hw)))
  · exact (continuous_reciprocalSquareSaddleSeries hb hs).continuousOn.const_mul _

theorem strictAntiOn_positiveSaddleQ {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹ ^ 2))
    (ε : Bool) {n : ℝ} (hn : 0 < n) : StrictAntiOn (positiveSaddleQ ε n b) (Ioi 0) := by
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hε : 0 ≤ (if ε then (1 : ℝ) else 0) := by split <;> norm_num
  have hc : (if ε then (1 : ℝ) else 0) / (n * v ^ 2) ≤
      (if ε then (1 : ℝ) else 0) / (n * u ^ 2) := by
    exact div_le_div_of_nonneg_left hε (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith : u ^ 2 ≤ v ^ 2) hn.le)
  exact add_lt_add_of_le_of_lt hc (mul_lt_mul_of_pos_left
    (strictAntiOn_reciprocalSquareSaddleSeries hb hs hu hv huv) (by positivity : 0 < 2 / n))

/-- The literal function Q_T in Lemma 7.6; the root index `j+1` starts
at the first positive particle and L_T is the existing canonical scale. -/
def relaxationSaddleQ (a : ℕ → ℝ) (ε : Bool) (T w : ℝ) : ℝ :=
  positiveSaddleQ ε (criticalIndex a T : ℝ)
    (fun j => a (j + 1) / relaxationLength a T) w

theorem PowerCounting.summable_inverseSquare_rescaledRoots {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (T : ℝ) :
    Summable (fun j => (a (j + 1) / relaxationLength a T)⁻¹ ^ 2) := by
  simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow] using
    h.summable_inv_square_positiveRoots.mul_left (relaxationLength a T ^ 2)

theorem PowerCounting.continuousOn_relaxationSaddleQ {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) {T : ℝ}
    (hL : 0 < relaxationLength a T) (hn : 0 < criticalIndex a T) :
    ContinuousOn (relaxationSaddleQ a ε T) (Ioi 0) :=
  continuousOn_positiveSaddleQ (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL)
    (h.summable_inverseSquare_rescaledRoots T) ε (by exact_mod_cast hn)

theorem PowerCounting.strictAntiOn_relaxationSaddleQ {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) {T : ℝ}
    (hL : 0 < relaxationLength a T) (hn : 0 < criticalIndex a T) :
    StrictAntiOn (relaxationSaddleQ a ε T) (Ioi 0) :=
  strictAntiOn_positiveSaddleQ (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL)
    (h.summable_inverseSquare_rescaledRoots T) ε (by exact_mod_cast hn)

/-- A strict crossing of a continuous decreasing function produces the
unique positive solution. No endpoint divergence assumption is needed. -/
theorem existsUnique_positive_crossing_of_bracket {Q : ℝ → ℝ}
    (hc : ContinuousOn Q (Ioi 0)) (ha : StrictAntiOn Q (Ioi 0))
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hleft : 1 < Q l) (hright : Q r < 1) :
    ∃! w : ℝ, 0 < w ∧ Q w = 1 := by
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc' hlr
    (hc.mono (fun z hz => hl.trans_le hz.1)) ⟨hright.le, hleft.le⟩
  refine ⟨w, ⟨hl.trans_le hw.1, he⟩, ?_⟩
  intro z hz
  exact ha.injOn hz.1 (hl.trans_le hw.1) (hz.2.trans he.symm)

def limitingSaddleQ (q w : ℝ) : ℝ := limitingSaddleAmplitude q * w ^ (q - 2 : ℝ)

theorem strictAntiOn_limitingSaddleQ {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    StrictAntiOn (limitingSaddleQ q) (Ioi 0) := by
  intro u hu v hv huv
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hu huv (sub_neg.mpr hq₂)) (limitingSaddleAmplitude_pos hq hq₂)

theorem limitingSaddleQ_at_height {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    limitingSaddleQ q (limitingSaddleHeight q) = 1 :=
  limitingSaddleAmplitude_mul_height_rpow hq hq₂

/-- The pointwise part of (7.23), isolated from empirical-measure convergence
and the beta-integral evaluation. It assumes no rate or derivative convergence. -/
def RelaxationSaddlePointwiseLimit (a : ℕ → ℝ) (ε : Bool) (q : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → Tendsto (fun T => relaxationSaddleQ a ε T w) atTop (𝓝 (limitingSaddleQ q w))

/-- The actual empirical Stieltjes integral is the normalized reciprocal
square sum. This identity uses the existing empirical measure, not a new
surrogate measure or a formal integral. -/
theorem integral_empiricalPositiveRootMeasure_saddle (a : ℕ → ℝ) (T w : ℝ) :
    (∫ u : ℝ, (u ^ 2 + w ^ 2)⁻¹ ∂empiricalPositiveRootMeasure a T) =
      (criticalIndex a T : ℝ)⁻¹ *
        reciprocalSquareSaddleSeries (fun j => a (j + 1) / relaxationLength a T) w := by
  have he : (∫ u : ℝ, (u ^ 2 + w ^ 2)⁻¹
      ∂MeasureTheory.Measure.sum (fun j : ℕ =>
        MeasureTheory.Measure.dirac (a (j + 1) / relaxationLength a T))) =
      reciprocalSquareSaddleSeries (fun j => a (j + 1) / relaxationLength a T) w := by
    simpa only [one_smul, ENNReal.toReal_one, smul_eq_mul, one_mul, reciprocalSquareSaddleSeries] using
      (MeasureTheory.integral_sum_dirac (f := fun u : ℝ => (u ^ 2 + w ^ 2)⁻¹)
        (x := fun j : ℕ => a (j + 1) / relaxationLength a T) (c := fun _ => 1)
        (fun _ => by norm_num))
  unfold empiricalPositiveRootMeasure
  rw [MeasureTheory.integral_smul_measure, he]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

theorem PowerCounting.integrable_empiricalPositiveRootMeasure_saddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {T : ℝ}
    (hL : 0 < relaxationLength a T) (hn : 0 < criticalIndex a T) (w : ℝ) :
    Integrable (fun u : ℝ => (u ^ 2 + w ^ 2)⁻¹) (empiricalPositiveRootMeasure a T) := by
  have hs := (summable_reciprocalSquareSaddleSeries
    (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL)
    (h.summable_inverseSquare_rescaledRoots T) w).norm
  have hi : Integrable (fun u : ℝ => (u ^ 2 + w ^ 2)⁻¹)
      (Measure.sum (fun j : ℕ => Measure.dirac (a (j + 1) / relaxationLength a T))) := by
    simpa only [one_smul, ENNReal.toReal_one, one_mul] using
      (integrable_sum_dirac (f := fun u : ℝ => (u ^ 2 + w ^ 2)⁻¹)
        (x := fun j : ℕ => a (j + 1) / relaxationLength a T) (c := fun _ => 1)
        (fun _ => by norm_num) (by simpa only [ENNReal.toReal_one, one_mul] using hs))
  apply hi.smul_measure
  simp only [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
  exact ne_of_gt hn

theorem relaxationSaddleQ_eq_empirical_integral (a : ℕ → ℝ) (ε : Bool) (T w : ℝ) :
    relaxationSaddleQ a ε T w =
      (if ε then (1 : ℝ) else 0) / ((criticalIndex a T : ℝ) * w ^ 2) +
        2 * ∫ u : ℝ, (u ^ 2 + w ^ 2)⁻¹ ∂empiricalPositiveRootMeasure a T := by
  rw [integral_empiricalPositiveRootMeasure_saddle]
  unfold relaxationSaddleQ positiveSaddleQ
  ring

/-- The remaining full empirical integral limit, including its scalar
evaluation. Compact empirical convergence and the zero/infinity tail bounds
are the analytic inputs to this assertion. -/
def RelaxationSaddleIntegralLimit (a : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ w : ℝ, 0 < w →
    Tendsto (fun T => ∫ u : ℝ, (u ^ 2 + w ^ 2)⁻¹ ∂empiricalPositiveRootMeasure a T)
      atTop (𝓝 (limitingSaddleQ q w / 2))

/-- The central atom vanishes because n_T → ∞. Thus a full empirical
integral limit supplies the pointwise saddle limit for either origin choice. -/
theorem PowerCounting.saddlePointwiseLimit_of_empiricalIntegralLimit
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c)
    (hlim : RelaxationSaddleIntegralLimit a q) (ε : Bool) :
    RelaxationSaddlePointwiseLimit a ε q := by
  intro w hw
  have hn : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop)
  have hc : Tendsto (fun T : ℝ => (if ε then (1 : ℝ) else 0) /
      ((criticalIndex a T : ℝ) * w ^ 2)) atTop (𝓝 0) := by
    convert! hn.const_mul ((if ε then (1 : ℝ) else 0) / w ^ 2) using 1
    · ext T
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  have hs := (hlim w hw).const_mul 2
  have hh := hc.add hs
  have he : 0 + 2 * (limitingSaddleQ q w / 2) = limitingSaddleQ q w := by ring
  rw [he] at hh
  exact hh.congr (fun T => (relaxationSaddleQ_eq_empirical_integral a ε T w).symm)

theorem PowerCounting.eventually_relaxationSaddleQ_regular {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop, ContinuousOn (relaxationSaddleQ a ε T) (Ioi 0) ∧
      StrictAntiOn (relaxationSaddleQ a ε T) (Ioi 0) := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  have hn : 0 < criticalIndex a T := hT.2.1
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  exact ⟨h.continuousOn_relaxationSaddleQ ε hL hn, h.strictAntiOn_relaxationSaddleQ ε hL hn⟩

/-- The source's sufficiently-large-time exact saddle exists uniquely.
Pointwise convergence at just two fixed points supplies its crossing. -/
theorem PowerCounting.eventually_existsUnique_exactSaddle {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) (hlim : RelaxationSaddlePointwiseLimit a ε q) :
    ∀ᶠ T : ℝ in atTop, ∃! w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1 := by
  let u := limitingSaddleHeight q
  have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hanti := strictAntiOn_limitingSaddleQ h.2.1 h.2.2.1
  have hunit : limitingSaddleQ q u = 1 := limitingSaddleQ_at_height h.2.1 h.2.2.1
  have hl : 0 < u / 2 := half_pos hu
  have hr : 0 < 3 * u / 2 := by positivity
  have hleft : 1 < limitingSaddleQ q (u / 2) := by
    rw [← hunit]
    exact hanti hl hu (half_lt_self hu)
  have hright : limitingSaddleQ q (3 * u / 2) < 1 := by
    rw [← hunit]
    exact hanti hu hr (by linarith)
  filter_upwards [h.eventually_relaxationSaddleQ_regular ε,
    (hlim _ hl).eventually_const_lt hleft, (hlim _ hr).eventually_lt_const hright] with T hT hTl hTr
  exact existsUnique_positive_crossing_of_bracket hT.1 hT.2 hl (by linarith) hTl hTr

/-- A total choice of the exact saddle, with value zero outside the times
at which a positive solution exists. All assertions below are eventual. -/
def relaxationExactSaddle (a : ℕ → ℝ) (ε : Bool) (T : ℝ) : ℝ :=
  if h : ∃ w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1 then Classical.choose h else 0

theorem relaxationExactSaddle_spec_of_exists {a : ℕ → ℝ} {ε : Bool} {T : ℝ}
    (h : ∃ w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1) :
    0 < relaxationExactSaddle a ε T ∧
      relaxationSaddleQ a ε T (relaxationExactSaddle a ε T) = 1 := by
  simp only [relaxationExactSaddle, dite_eq_left h]
  exact Classical.choose_spec h

theorem PowerCounting.eventually_exactSaddle_spec {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) (hlim : RelaxationSaddlePointwiseLimit a ε q) :
    ∀ᶠ T : ℝ in atTop, 0 < relaxationExactSaddle a ε T ∧
      relaxationSaddleQ a ε T (relaxationExactSaddle a ε T) = 1 ∧
      ∀ z : ℝ, 0 < z → relaxationSaddleQ a ε T z = 1 → z = relaxationExactSaddle a ε T := by
  filter_upwards [h.eventually_existsUnique_exactSaddle ε hlim] with T hT
  have hw := relaxationExactSaddle_spec_of_exists hT.exists
  exact ⟨hw.1, hw.2, fun z hz he => hT.unique ⟨hz, he⟩ hw⟩

/-- Monotone squeezing gives w_T → u_q from pointwise (7.23); local uniform
or differentiated phase convergence is not needed for this conclusion. -/
theorem PowerCounting.tendsto_exactSaddle {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) (hlim : RelaxationSaddlePointwiseLimit a ε q) :
    Tendsto (relaxationExactSaddle a ε) atTop (𝓝 (limitingSaddleHeight q)) := by
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hanti := strictAntiOn_limitingSaddleQ h.2.1 h.2.2.1
  have hunit := limitingSaddleQ_at_height h.2.1 h.2.2.1
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    by_cases hl0 : 0 < l
    · have hleft : 1 < limitingSaddleQ q l := by
        rw [← hunit]
        exact hanti hl0 hu hl
      filter_upwards [h.eventually_relaxationSaddleQ_regular ε, h.eventually_exactSaddle_spec ε hlim,
        (hlim l hl0).eventually_const_lt hleft] with T hT hw hTl
      exact (hT.2.lt_iff_gt hw.1 hl0).mp (by simpa only [hw.2.1] using hTl)
    · filter_upwards [h.eventually_exactSaddle_spec ε hlim] with T hw
      exact (le_of_not_gt hl0).trans_lt hw.1
  · intro r hr
    have hr0 : 0 < r := hu.trans hr
    have hright : limitingSaddleQ q r < 1 := by
      rw [← hunit]
      exact hanti hu hr0 hr
    filter_upwards [h.eventually_relaxationSaddleQ_regular ε, h.eventually_exactSaddle_spec ε hlim,
      (hlim r hr0).eventually_lt_const hright] with T hT hw hTr
    exact (hT.2.lt_iff_gt hr0 hw.1).mp (by simpa only [hw.2.1] using hTr)

theorem PowerCounting.eventually_exactSaddle_bounds {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) (hlim : RelaxationSaddlePointwiseLimit a ε q) :
    ∀ᶠ T : ℝ in atTop, limitingSaddleHeight q / 2 < relaxationExactSaddle a ε T ∧
      relaxationExactSaddle a ε T < 3 * limitingSaddleHeight q / 2 := by
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  exact (h.tendsto_exactSaddle ε hlim).eventually
    (Ioo_mem_nhds (half_lt_self hu) (by linarith))

/-- The critical-point assertion follows from the literal phase derivative
formula (7.22). That analytic formula is an explicit premise here. -/
theorem exactSaddle_critical_of_derivative_formula (a : ℕ → ℝ) (ε : Bool) (T : ℝ)
    (F : ℂ → ℂ) {w : ℝ} (_hw : 0 < w) (hroot : relaxationSaddleQ a ε T w = 1)
    (hderiv : ∀ sign : ℝ, sign ∈ ({-1, 1} : Finset ℝ) →
      deriv F ((sign : ℂ) * Complex.I * (w : ℂ)) =
        ((sign : ℂ) * Complex.I * (w : ℂ)) * (1 - (relaxationSaddleQ a ε T w : ℂ))) :
    ∀ sign : ℝ, sign ∈ ({-1, 1} : Finset ℝ) →
      deriv F ((sign : ℂ) * Complex.I * (w : ℂ)) = 0 := by
  intro sign hsign
  rw [hderiv sign hsign, hroot]
  simp

end InfiniteDyson
