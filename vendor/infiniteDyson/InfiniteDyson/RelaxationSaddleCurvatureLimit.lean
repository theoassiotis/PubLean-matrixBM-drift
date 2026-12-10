module
public import InfiniteDyson.RelaxationSaddleEmpiricalLimit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import InfiniteDyson.RelaxationSaddleBetaCurvature

/-! Actual logarithmic phase derivatives and the finite saddle of
Assiotis–Li arXiv:2609.26386v1, Lemma 7.6, (7.21)–(7.23).

Source map: HTML lines 2373–2378 define the literal phase and logarithm
branches. Lines 2427–2452 define the exact saddle equation, differentiate
the phase, and assert the curvature limit. The complex root-log series is
differentiated locally using Mathlib's summable-derivative theorem. Its
imaginary-axis derivative is exactly (7.22), and holomorphicity converts
the real derivative along that axis into the actual second complex
derivative in (7.21). For curvature convergence we use the source's
zero/compact/infinity decomposition (lines 2410–2412), the separately
checked squared beta integral, and monotone squeezing at the moving
saddle. This avoids assuming a complex phase convergence theorem.

The principal logarithms in `relaxationLogPhase` are real on the root
factors at ±i*w and conjugate on the two half-planes, exactly as in (7.13).
The total definitions also assign values outside the sufficiently-large
positive-time range; every source-facing conclusion is eventual. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology Classical
namespace InfiniteDyson

def reciprocalRootLogSeries (b : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j, Complex.log (1-z^2/(b j : ℂ)^2)

def relaxationLogPhase (a : ℕ → ℝ) (ε : Bool) (T : ℝ) (z : ℂ) : ℂ :=
  z^2/2 + ((if ε then (1:ℂ) else 0)*Complex.log z +
    reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z) /
      (criticalIndex a T : ℂ)

private theorem rootLogTerm_hasDerivAt {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun z : ℂ => Complex.log (1-z^2/(b:ℂ)^2))
      (-2*z/((b:ℂ)^2-z^2)) z := by
  have hb0 : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have harg := rootLogArgument_mem_slitPlane hz hb
  have ha0 := Complex.slitPlane_ne_zero harg
  have hd := ((hasDerivAt_const z (1:ℂ)).sub (((hasDerivAt_id z).pow 2).div_const ((b:ℂ)^2))).clog harg
  apply hd.congr_deriv
  dsimp
  have he : 1-z^2/(b:ℂ)^2 = ((b:ℂ)^2-z^2)/(b:ℂ)^2 := by field_simp
  rw [he] at ha0 ⊢
  have hn : (b:ℂ)^2-z^2 ≠ 0 := (div_ne_zero_iff).mp ha0 |>.1
  field_simp [hb0, hn]
  ring

private theorem rootLogDerivative_norm_bound {b d M : ℝ} (hb : 0 < b) (hd : 0 < d)
    {z : ℂ} (hi : d ≤ |z.im|) (hz : ‖z‖ ≤ M) :
    ‖-2*z/((b:ℂ)^2-z^2)‖ ≤ (2*M*(1+M^2/d^2))*b⁻¹^2 := by
  have hm : 0 ≤ M := (norm_nonneg z).trans hz
  have h1 : d ≤ ‖(b:ℂ)-z‖ := by
    have := Complex.abs_im_le_norm ((b:ℂ)-z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
    exact hi.trans this
  have h2 : d ≤ ‖(b:ℂ)+z‖ := by
    have := Complex.abs_im_le_norm ((b:ℂ)+z)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at this
    exact hi.trans this
  have hden : d^2 ≤ ‖(b:ℂ)^2-z^2‖ := by
    rw [sq_sub_sq, norm_mul, pow_two]
    exact mul_le_mul h2 h1 hd.le (norm_nonneg _)
  have hdenp : 0 < ‖(b:ℂ)^2-z^2‖ := (sq_pos_of_pos hd).trans_le hden
  have htri : b^2 ≤ ‖(b:ℂ)^2-z^2‖ + M^2 := by
    calc
      b^2 = ‖(b:ℂ)^2‖ := by simp [norm_pow, abs_of_pos hb]
      _ ≤ ‖(b:ℂ)^2-z^2‖ + ‖z^2‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [norm_pow]; gcongr
  have hmul : b^2*d^2 ≤ ‖(b:ℂ)^2-z^2‖*(d^2+M^2) := by
    nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hden),
      mul_le_mul_of_nonneg_right htri (sq_nonneg d)]
  rw [norm_div, norm_mul, norm_neg, inv_pow]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ hdenp).2
  rw [← div_eq_mul_inv, div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  have hh : 2*‖z‖*b^2*d^2 ≤ 2*M*‖(b:ℂ)^2-z^2‖*(d^2+M^2) := by
    calc
      _ ≤ 2*M*(b^2*d^2) := by nlinarith [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 2*b^2*d^2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2*M)]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp
  convert hh using 1 <;> field_simp

private theorem summable_rootLogSeries_imaginary {b : ℕ → ℝ}
    (_hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹^2)) (w : ℝ) :
    Summable (fun j => Complex.log (1-(Complex.I*(w:ℂ))^2/(b j:ℂ)^2)) := by
  apply (hs.mul_left (w^2)).of_norm_bounded
  intro j
  have hp : 0 < 1+w^2/(b j)^2 := by positivity
  have he : 1-(Complex.I*(w:ℂ))^2/(b j:ℂ)^2 = ((1+w^2/(b j)^2:ℝ):ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [he, ← Complex.ofReal_log hp.le, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
  have hh := Real.log_le_sub_one_of_pos hp
  simp only [add_sub_cancel_left] at hh
  simpa only [div_eq_mul_inv, inv_pow] using hh

/-- Termwise differentiation of the actual logarithmic root series at
both imaginary half-axes. The bound is local in the complex plane. -/
theorem hasDerivAt_reciprocalRootLogSeries_near_imaginary {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹^2))
    {w : ℝ} (hw : w ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (Complex.I*(w:ℂ)) (|w|/2)) :
    HasDerivAt (reciprocalRootLogSeries b)
      (∑' j, -2*z/((b j:ℂ)^2-z^2)) z := by
  let z₀ : ℂ := Complex.I*(w:ℂ)
  let d : ℝ := |w|/2
  let M : ℝ := 2*|w|
  have hwabs : 0 < |w| := abs_pos.mpr hw
  have hd : 0 < d := half_pos hwabs
  have hz₀ : ‖z₀‖ = |w| := by simp [z₀, Complex.norm_real, Real.norm_eq_abs]
  have hbounds (z : ℂ) (hz : z ∈ Metric.ball z₀ d) : d ≤ |z.im| ∧ ‖z‖ ≤ M := by
    have hdist : ‖z-z₀‖ < d := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hi : |z.im-w| ≤ ‖z-z₀‖ := by
      simpa only [z₀, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] using Complex.abs_im_le_norm (z-z₀)
    have ha := abs_sub_abs_le_abs_sub w z.im
    rw [abs_sub_comm] at ha
    have hn := norm_le_norm_sub_add z z₀
    constructor <;> dsimp [d, M] at * <;> linarith
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (hs.mul_left (2*M*(1+M^2/d^2))) Metric.isOpen_ball
    (convex_ball z₀ d).isPreconnected
    (fun j z hz => rootLogTerm_hasDerivAt (hb j) (by
      have hh := (hbounds z hz).1
      intro he
      rw [he, abs_zero] at hh
      linarith))
    (fun j z hz => rootLogDerivative_norm_bound (hb j) hd (hbounds z hz).1 (hbounds z hz).2)
    (Metric.mem_ball_self hd) (summable_rootLogSeries_imaginary hb hs w) hz
  exact hsum

/-- The imaginary-axis form of the actual logarithmic series derivative. -/
theorem hasDerivAt_reciprocalRootLogSeries_imaginary {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹^2))
    {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (reciprocalRootLogSeries b)
      (-2*(Complex.I*(w:ℂ))*(reciprocalSquareSaddleSeries b w : ℂ)) (Complex.I*(w:ℂ)) := by
  have hsum := hasDerivAt_reciprocalRootLogSeries_near_imaginary hb hs hw
    (Metric.mem_ball_self (half_pos (abs_pos.mpr hw)))
  apply hsum.congr_deriv
  rw [reciprocalSquareSaddleSeries, Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- The literal complex phase derivative (7.22), before imposing the saddle
equation, for either sign of the imaginary coordinate. -/
theorem PowerCounting.hasDerivAt_relaxationLogPhase_imaginary
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : w ≠ 0) :
    HasDerivAt (relaxationLogPhase a ε T)
      ((Complex.I*(w:ℂ))*(1-(relaxationSaddleQ a ε T w : ℂ))) (Complex.I*(w:ℂ)) := by
  have hh := hasDerivAt_reciprocalRootLogSeries_imaginary
    (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL) (h.summable_inverseSquare_rescaledRoots T) hw
  have hz : Complex.I*(w:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simpa using hw
  have hp := ((hasDerivAt_id (Complex.I*(w:ℂ))).pow 2).div_const 2
  have hl := (Complex.hasDerivAt_log hz).const_mul (if ε then (1:ℂ) else 0)
  have hd := hp.add ((hl.add hh).div_const (criticalIndex a T : ℂ))
  apply hd.congr_deriv
  dsimp
  simp only [relaxationSaddleQ, positiveSaddleQ]
  have hwc : (w:ℂ) ≠ 0 := by exact_mod_cast hw
  cases ε <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_natCast]
  all_goals
    generalize (reciprocalSquareSaddleSeries (fun j => a (j+1)/relaxationLength a T) w : ℂ) = S
    field_simp [hwc, Complex.I_sq]
    simp only [Complex.I_sq]
    ring

/-- At the exact positive saddle, both actual complex derivatives vanish. -/
theorem PowerCounting.eventually_relaxationLogPhase_critical
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop,
      deriv (relaxationLogPhase a ε T) (Complex.I*(relaxationExactSaddle a ε T : ℂ)) = 0 ∧
      deriv (relaxationLogPhase a ε T) (-Complex.I*(relaxationExactSaddle a ε T : ℂ)) = 0 := by
  filter_upwards [h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_spec ε (h.saddlePointwiseLimit ε)] with T hT hw
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hp := h.hasDerivAt_relaxationLogPhase_imaginary ε hL hw.1.ne'
  have hm := h.hasDerivAt_relaxationLogPhase_imaginary ε hL (neg_ne_zero.mpr hw.1.ne')
  have heven : relaxationSaddleQ a ε T (-relaxationExactSaddle a ε T) =
      relaxationSaddleQ a ε T (relaxationExactSaddle a ε T) := by
    simp [relaxationSaddleQ, positiveSaddleQ, reciprocalSquareSaddleSeries]
  constructor
  · rw [hp.deriv, hw.2.1]
    simp
  · have he : Complex.I*((-relaxationExactSaddle a ε T : ℝ):ℂ) =
        -Complex.I*(relaxationExactSaddle a ε T : ℂ) := by push_cast; ring
    rw [he] at hm
    rw [hm.deriv, heven, hw.2.1]
    simp

private theorem reciprocalSquareDerivative_bound {b d M r : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hr : d ≤ r) (hM : r ≤ M) :
    ‖-2*r/(b^2+r^2)^2‖ ≤ (2*M/d^2)*b⁻¹^2 := by
  have hrp : 0 < r := hd.trans_le hr
  have hm : 0 ≤ M := hrp.le.trans hM
  have hden : 0 < b^2+r^2 := by positivity
  have hmul : b^2*d^2 ≤ (b^2+r^2)^2 := by
    have hrd : d^2 ≤ r^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hrd),
      sq_nonneg (b^2), sq_nonneg (r^2)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hrp, abs_of_pos (sq_pos_of_pos hden)]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [inv_pow, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hden) (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos hb))).2
  nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2*M),
    mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*b^2*d^2)]

/-- The actual derivative of the infinite resolvent sum on the positive axis. -/
theorem hasDerivAt_reciprocalSquareSaddleSeries {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (hs : Summable (fun j => (b j)⁻¹^2)) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (reciprocalSquareSaddleSeries b)
      (-2*w*(∑' j, ((b j)^2+w^2)⁻¹^2)) w := by
  have hterm (j : ℕ) (r : ℝ) : HasDerivAt (fun r : ℝ => ((b j)^2+r^2)⁻¹)
      (-2*r/((b j)^2+r^2)^2) r := by
    have hn : (b j)^2+r^2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hb j)) (sq_nonneg r))
    convert (((hasDerivAt_const r ((b j)^2)).add ((hasDerivAt_id r).pow 2)).inv hn) using 1 <;> (first | rfl | simp)
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (hs.mul_left (2*(2*w)/(w/2)^2)) isOpen_Ioo (convex_Ioo (w/2) (2*w)).isPreconnected
    (fun j r _ => hterm j r)
    (fun j r hr => reciprocalSquareDerivative_bound (hb j) (half_pos hw) hr.1.le hr.2.le)
    (show w ∈ Ioo (w/2) (2*w) by constructor <;> linarith)
    (summable_reciprocalSquareSaddleSeries hb hs w)
    (show w ∈ Ioo (w/2) (2*w) by constructor <;> linarith)
  apply hsum.congr_deriv
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => by simp only [div_eq_mul_inv, inv_pow])

/-- The squared-resolvent series in the exact curvature (7.21). -/
def relaxationSaddleCurvature (a : ℕ → ℝ) (ε : Bool) (T w : ℝ) : ℝ :=
  2*(if ε then (1:ℝ) else 0)/((criticalIndex a T:ℝ)*w^2) +
    (4*w^2/(criticalIndex a T:ℝ))*
      ∑' j, ((a (j+1)/relaxationLength a T)^2+w^2)⁻¹^2

/-- Differentiation of the actual finite-time saddle equation. -/
theorem PowerCounting.hasDerivAt_relaxationSaddleQ {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : 0 < w) :
    HasDerivAt (relaxationSaddleQ a ε T)
      (-(relaxationSaddleCurvature a ε T w)/w) w := by
  have hs := hasDerivAt_reciprocalSquareSaddleSeries
    (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL) (h.summable_inverseSquare_rescaledRoots T) hw
  by_cases hn : criticalIndex a T = 0
  · convert (hasDerivAt_const w (0:ℝ)) using 1
    · funext r
      simp [relaxationSaddleQ, positiveSaddleQ, hn]
    · simp [relaxationSaddleCurvature, hn]
  · have hnR : (criticalIndex a T : ℝ) ≠ 0 := by exact_mod_cast hn
    have hc := (hasDerivAt_const w (if ε then (1:ℝ) else 0)).div
      (((hasDerivAt_id w).pow 2).const_mul (criticalIndex a T : ℝ)) (mul_ne_zero hnR (pow_ne_zero 2 hw.ne'))
    have hd := hc.add (hs.const_mul (2/(criticalIndex a T:ℝ)))
    apply hd.congr_deriv
    dsimp
    unfold relaxationSaddleCurvature
    field_simp [hw.ne', hnR]
    ring

private theorem imaginary_ball_im_ne_zero {w : ℝ} (hw : w ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (Complex.I*(w:ℂ)) (|w|/2)) : z.im ≠ 0 := by
  have hh : |z.im-w| < |w|/2 := by
    calc
      _ ≤ ‖z-Complex.I*(w:ℂ)‖ := by simpa using Complex.abs_im_le_norm (z-Complex.I*(w:ℂ))
      _ < _ := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  intro he
  rw [he, zero_sub, abs_neg] at hh
  have hp := abs_pos.mpr hw
  linarith

/-- Holomorphicity near both imaginary half-axes supplies the actual second
complex derivative used in (7.21). -/
theorem PowerCounting.differentiableAt_deriv_relaxationLogPhase_imaginary
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : w ≠ 0) :
    DifferentiableAt ℂ (deriv (relaxationLogPhase a ε T)) (Complex.I*(w:ℂ)) := by
  have hd : DifferentiableOn ℂ (relaxationLogPhase a ε T)
      (Metric.ball (Complex.I*(w:ℂ)) (|w|/2)) := by
    intro z hz
    have hlog := Complex.differentiableAt_log (show z ∈ Complex.slitPlane by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inr (imaginary_ball_im_ne_zero hw hz))
    have hs := (hasDerivAt_reciprocalRootLogSeries_near_imaginary
      (fun j => div_pos (h.1.1 _ (Nat.succ_pos j)) hL)
      (h.summable_inverseSquare_rescaledRoots T) hw hz).differentiableAt
    exact (((differentiableAt_id.pow 2).div_const 2).add
      (((hlog.const_mul (if ε then (1:ℂ) else 0)).add hs).div_const (criticalIndex a T:ℂ))).differentiableWithinAt
  exact (hd.analyticAt (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hw)))).deriv.differentiableAt

/-- The actual second phase derivative is exactly the positive squared-
resolvent expression at a positive root of the exact saddle equation. -/
theorem PowerCounting.deriv_deriv_relaxationLogPhase_at_saddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : 0 < w)
    (hroot : relaxationSaddleQ a ε T w = 1) :
    deriv (deriv (relaxationLogPhase a ε T)) (Complex.I*(w:ℂ)) =
      (relaxationSaddleCurvature a ε T w : ℂ) := by
  have hd := (h.differentiableAt_deriv_relaxationLogPhase_imaginary ε hL hw.ne').hasDerivAt
  have hchain := (hd.comp (w:ℂ) ((hasDerivAt_id (w:ℂ)).const_mul Complex.I)).comp_ofReal
  have hQ := h.hasDerivAt_relaxationSaddleQ ε hL hw
  have hprod := ((hasDerivAt_id w).ofReal_comp.const_mul Complex.I).mul
    ((hasDerivAt_const w (1:ℂ)).sub hQ.ofReal_comp)
  have heq : (fun r : ℝ => deriv (relaxationLogPhase a ε T) (Complex.I*(r:ℂ))) =ᶠ[𝓝 w]
      (fun r : ℝ => (Complex.I*(r:ℂ))*(1-(relaxationSaddleQ a ε T r:ℂ))) := by
    filter_upwards [Ioi_mem_nhds hw] with r hr
    exact (h.hasDerivAt_relaxationLogPhase_imaginary ε hL hr.ne').deriv
  have hu := hchain.unique (hprod.congr_of_eventuallyEq (by
    filter_upwards [heq] with r hr
    exact hr))
  dsimp at hu
  rw [hroot] at hu
  push_cast at hu
  have hwc : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp [hwc] at hu
  simpa using hu

private theorem saddleDominated_truncation_error (μ : Measure ℝ) {w q C D δ R A : ℝ}
    (hw : 0 < w) (hC : 0 < C) (hD : 0 < D) (hδ : 0 < δ) (hδR : δ < R)
    (hA : 0 ≤ A) (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ u, ‖f u‖ ≤ A*empiricalSaddleKernel w u)
    (hi : Integrable (empiricalSaddleKernel w) μ) (hzero : μ (Iic 0) = 0)
    (hcount : μ (Ioc 0 δ) ≤ ENNReal.ofReal (C*δ^q))
    (htail : (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹^2) ∂μ) ≤ ENNReal.ofReal (D*R^(q-2))) :
    ‖(∫ u, f u ∂μ) - ∫ u in Ioc δ R, f u ∂μ‖ ≤
      A*((w^2)⁻¹*C*δ^q + D*R^(q-2)) := by
  have hfi : Integrable f μ := (hi.const_mul A).mono' hf.aestronglyMeasurable (Eventually.of_forall hbound)
  have hker : 0 ≤ ∫ u in (Ioc δ R)ᶜ, empiricalSaddleKernel w u ∂μ :=
    integral_nonneg (fun u => by unfold empiricalSaddleKernel; positivity)
  rw [← setIntegral_compl measurableSet_Ioc hfi]
  calc
    _ ≤ ∫ u in (Ioc δ R)ᶜ, A*empiricalSaddleKernel w u ∂μ :=
      norm_integral_le_of_norm_le ((hi.const_mul A).integrableOn) (Eventually.of_forall hbound)
    _ = A*‖(∫ u, empiricalSaddleKernel w u ∂μ) - ∫ u in Ioc δ R, empiricalSaddleKernel w u ∂μ‖ := by
      rw [integral_const_mul, ← setIntegral_compl measurableSet_Ioc hi, Real.norm_eq_abs, abs_of_nonneg hker]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (saddleIntegral_truncation_error μ hw hC hD hδ hδR hi hzero hcount htail) hA

private def curvatureCutoffLow (N : ℕ) : ℝ := ((N+1 : ℕ) : ℝ)⁻¹
private def curvatureCutoffHigh (N : ℕ) : ℝ := ((N+2 : ℕ) : ℝ)

private theorem curvatureCutoffLow_pos (N : ℕ) : 0 < curvatureCutoffLow N := by
  unfold curvatureCutoffLow
  positivity

private theorem curvatureCutoffHigh_gt (N : ℕ) : curvatureCutoffLow N < curvatureCutoffHigh N := by
  have hn : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hi : ((N+1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hh : (1 : ℝ) < ((N+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < N+2 by omega)
  exact hi.trans_lt hh

private theorem curvatureCutoffHigh_tendsto : Tendsto curvatureCutoffHigh atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

private theorem curvatureCutoffLow_tendsto : Tendsto curvatureCutoffLow atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private theorem curvatureCutoff_sets_mono : Monotone (fun N => Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N)) := by
  intro n m hnm u hu
  refine ⟨lt_of_le_of_lt ?_ hu.1, hu.2.trans ?_⟩
  · unfold curvatureCutoffLow
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · unfold curvatureCutoffHigh
    exact_mod_cast Nat.add_le_add_right hnm 2

private theorem curvatureCutoff_sets_union : (⋃ N, Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N)) = Ioi (0:ℝ) := by
  ext u
  constructor
  · intro hu
    obtain ⟨N, hN⟩ := mem_iUnion.mp hu
    exact (curvatureCutoffLow_pos N).trans hN.1
  · intro hu
    have hl := (tendsto_order.1 curvatureCutoffLow_tendsto).2 u hu
    have hh := curvatureCutoffHigh_tendsto.eventually (eventually_ge_atTop u)
    obtain ⟨N, hN, hN'⟩ := (hl.and hh).exists
    exact mem_iUnion.mpr ⟨N, hN, hN'⟩

private theorem curvatureCutoff_error_tendsto {w q C D : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    Tendsto (fun N => (w^2)⁻¹*C*(curvatureCutoffLow N)^q + D*(curvatureCutoffHigh N)^(q-2)) atTop (𝓝 0) := by
  have hl : Tendsto (fun N => (curvatureCutoffLow N)^q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, curvatureCutoffLow, ← Real.rpow_neg_eq_inv_rpow] using
      (tendsto_rpow_neg_atTop hq).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hh : Tendsto (fun N => (curvatureCutoffHigh N)^(q-2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq₂)).comp curvatureCutoffHigh_tendsto
  simpa using (hl.const_mul ((w^2)⁻¹*C)).add (hh.const_mul D)

theorem PowerCounting.tendsto_integral_empirical_of_saddleDominated
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {w : ℝ} (hw : 0 < w)
    {A : ℝ} (hA : 0 ≤ A) (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ u, ‖f u‖ ≤ A*empiricalSaddleKernel w u)
    (hrefInt : IntegrableOn (fun u => (q*u^(q-1))*f u) (Ioi 0)) :
    Tendsto (fun T => ∫ u, f u ∂empiricalPositiveRootMeasure a T)
      atTop (𝓝 (∫ u in Ioi 0, (q*u^(q-1))*f u)) := by
  obtain ⟨C, hC, hc⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  obtain ⟨D, hD, hd⟩ := h.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
  have href : Tendsto (fun N => ∫ u in Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N),
      (q*u^(q-1))*f u) atTop
      (𝓝 (∫ u in Ioi 0, (q*u^(q-1))*f u)) := by
    have hi := hrefInt
    rw [← curvatureCutoff_sets_union] at hi ⊢
    exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) curvatureCutoff_sets_mono hi
  have herr := (curvatureCutoff_error_tendsto (w := w) (C := C) (D := D) h.2.1 h.2.2.1).const_mul A
  simp only [mul_zero] at herr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he3 : 0 < ε/3 := by positivity
  have hre := (Metric.tendsto_nhds.mp href) (ε/3) he3
  have hee := (tendsto_order.mp herr).2 (ε/3) he3
  obtain ⟨N, hNr, hNe⟩ := (hre.and hee).exists
  have hδ := curvatureCutoffLow_pos N
  have hδR := curvatureCutoffHigh_gt N
  have hmid := h.tendsto_setIntegral_empirical_compact_density hδ hδR f hf.continuousOn
  have hmide := (Metric.tendsto_nhds.mp hmid) (ε/3) he3
  filter_upwards [hc, hd, h.eventually_relaxationLength_bounds, hmide] with T hcT hdT hT hmT
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have htr := saddleDominated_truncation_error (empiricalPositiveRootMeasure a T) hw hC hD hδ hδR hA f hf hbound
    (h.integrable_empiricalPositiveRootMeasure_saddle hL hT.2.1 w)
    (empiricalPositiveRootMeasure_Iic_zero h.1 hL) (hcT _ hδ)
    (hdT _ (hδ.trans hδR))
  simp only [dist_eq_norm, smul_eq_mul] at hmT hNr ⊢
  have ht := norm_add_le
    ((∫ u, f u ∂empiricalPositiveRootMeasure a T) -
      ∫ u in Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N), f u ∂empiricalPositiveRootMeasure a T)
    ((∫ u in Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N), f u ∂empiricalPositiveRootMeasure a T) -
      ∫ u in Ioi 0, (q*u^(q-1))*f u)
  have ht' := norm_sub_le_norm_sub_add_norm_sub
    (∫ u in Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N), f u ∂empiricalPositiveRootMeasure a T)
    (∫ u in Ioc (curvatureCutoffLow N) (curvatureCutoffHigh N), (q*u^(q-1))*f u)
    (∫ u in Ioi 0, (q*u^(q-1))*f u)
  rw [sub_add_sub_cancel] at ht
  linarith only [ht, ht', htr, hmT, hNr, hNe]


private theorem saddleSquareKernel_bound {w : ℝ} (hw : 0 < w) (u : ℝ) :
    ‖(empiricalSaddleKernel w u)^2‖ ≤ (w^2)⁻¹*empiricalSaddleKernel w u := by
  have hp : 0 ≤ empiricalSaddleKernel w u := by unfold empiricalSaddleKernel; positivity
  have hb : empiricalSaddleKernel w u ≤ (w^2)⁻¹ := by
    unfold empiricalSaddleKernel
    exact (inv_le_inv₀ (by positivity) (sq_pos_of_pos hw)).2 (by nlinarith [sq_nonneg u])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right hb hp

def limitingSaddleSquareIntegral (q w : ℝ) : ℝ :=
  (2-q)*limitingSaddleQ q w/(4*w^2)

/-- The actual squared-resolvent empirical integral, with its beta value. -/
theorem PowerCounting.tendsto_integral_empirical_saddleSquare
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun T => ∫ u, (empiricalSaddleKernel w u)^2 ∂empiricalPositiveRootMeasure a T)
      atTop (𝓝 (limitingSaddleSquareIntegral q w)) := by
  have hf : Continuous (fun u => (empiricalSaddleKernel w u)^2) := by
    unfold empiricalSaddleKernel
    fun_prop (disch := intro u; positivity)
  have hh := h.tendsto_integral_empirical_of_saddleDominated hw (by positivity : 0 ≤ (w^2)⁻¹)
    (fun u => (empiricalSaddleKernel w u)^2) hf (saddleSquareKernel_bound hw)
    (integrableOn_powerCounting_saddleCurvature h.2.1 h.2.2.1 hw)
  have he := integral_powerCounting_saddleCurvature h.2.1 h.2.2.1 hw
  have hv : (∫ u in Ioi 0, (q*u^(q-1))*(empiricalSaddleKernel w u)^2) =
      limitingSaddleSquareIntegral q w := by
    unfold limitingSaddleSquareIntegral limitingSaddleQ
    apply (eq_div_iff (by positivity : 4*w^2 ≠ 0)).2
    change _ = (2-q)*(limitingSaddleAmplitude q*w^(q-2))
    change (∫ u in Ioi 0, (q*u^(q-1))*((u^2+w^2)⁻¹)^2)*(4*w^2) = _
    nlinarith only [he]
  rwa [hv] at hh

/-- Pointwise limits of monotone functions can be evaluated along a moving
argument when their limiting function is continuous. -/
theorem tendsto_moving_argument_of_eventually_antitoneOn
    {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {v : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hF : ∀ w > 0, Tendsto (fun T => F T w) atTop (𝓝 (G w)))
    (hmono : ∀ᶠ T in atTop, AntitoneOn (F T) (Ioi 0))
    (hv : Tendsto v atTop (𝓝 u)) (hG : ContinuousAt G u) :
    Tendsto (fun T => F T (v T)) atTop (𝓝 (G u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he2 : 0 < ε/2 := half_pos hε
  obtain ⟨δ, hδ, hGc⟩ := Metric.continuousAt_iff.mp hG (ε/2) he2
  let η := min (u/2) (δ/2)
  have hη : 0 < η := lt_min (half_pos hu) (half_pos hδ)
  have hηu : η ≤ u/2 := min_le_left _ _
  have hηδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hlu : 0 < u-η := by linarith
  have hru : 0 < u+η := by linarith
  have hlow : |G (u-η)-G u| < ε/2 := by
    have hh := hGc (show dist (u-η) u < δ by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hηδ)
    simpa only [Real.dist_eq] using hh
  have hhigh : |G (u+η)-G u| < ε/2 := by
    have hh := hGc (show dist (u+η) u < δ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; exact hηδ)
    simpa only [Real.dist_eq] using hh
  have hvl := (tendsto_order.mp hv).1 (u-η) (by linarith)
  have hvr := (tendsto_order.mp hv).2 (u+η) (by linarith)
  have hFl := Metric.tendsto_nhds.mp (hF (u-η) hlu) (ε/2) he2
  have hFr := Metric.tendsto_nhds.mp (hF (u+η) hru) (ε/2) he2
  filter_upwards [hmono, hvl, hvr, hFl, hFr] with T hT hl hr hTl hTr
  have hvp : 0 < v T := hlu.trans hl
  have hb1 := hT hlu hvp hl.le
  have hb2 := hT hvp hru hr.le
  rw [Real.dist_eq] at hTl hTr ⊢
  obtain ⟨hl1,hl2⟩ := abs_lt.mp hlow
  obtain ⟨hr1,hr2⟩ := abs_lt.mp hhigh
  obtain ⟨htl1,htl2⟩ := abs_lt.mp hTl
  obtain ⟨htr1,htr2⟩ := abs_lt.mp hTr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem PowerCounting.eventually_integrable_saddleSquare
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∀ᶠ T in atTop, ∀ w > 0,
      Integrable (fun u => (empiricalSaddleKernel w u)^2) (empiricalPositiveRootMeasure a T) := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT w hw
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hk := h.integrable_empiricalPositiveRootMeasure_saddle hL hT.2.1 w
  apply (hk.const_mul (w^2)⁻¹).mono'
  · have hf : Continuous (fun u => (empiricalSaddleKernel w u)^2) := by
      unfold empiricalSaddleKernel
      fun_prop (disch := intro u; positivity)
    exact hf.aestronglyMeasurable
  · exact Eventually.of_forall (saddleSquareKernel_bound hw)

/-- Squared-resolvent convergence remains valid at the actual moving saddle. -/
theorem PowerCounting.tendsto_integral_empirical_saddleSquare_at_exactSaddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    Tendsto (fun T => ∫ u, (empiricalSaddleKernel (relaxationExactSaddle a ε T) u)^2
      ∂empiricalPositiveRootMeasure a T) atTop
      (𝓝 (limitingSaddleSquareIntegral q (limitingSaddleHeight q))) := by
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  apply tendsto_moving_argument_of_eventually_antitoneOn hu
    (fun w hw => h.tendsto_integral_empirical_saddleSquare hw) ?_
    (h.tendsto_exactSaddle_unconditional ε) ?_
  · filter_upwards [h.eventually_integrable_saddleSquare] with T hT
    intro u hu v hv huv
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    apply integral_mono (hT _ hv) (hT _ hu)
    intro r
    have hkv : 0 ≤ empiricalSaddleKernel v r := by unfold empiricalSaddleKernel; positivity
    have hku : empiricalSaddleKernel v r ≤ empiricalSaddleKernel u r := by
      unfold empiricalSaddleKernel
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)
    exact pow_le_pow_left₀ hkv hku 2
  · unfold limitingSaddleSquareIntegral limitingSaddleQ
    have hr : ContinuousAt (fun w : ℝ => w^(q-2)) (limitingSaddleHeight q) :=
      Real.continuousAt_rpow_const _ (q-2) (Or.inl hu.ne')
    fun_prop (disch := positivity)

/-- The squared empirical integral is the literal normalized positive-root
series, with precisely the source's `j≥1` indexing. -/
theorem integral_empiricalPositiveRootMeasure_saddleSquare (a : ℕ → ℝ) (T w : ℝ) :
    (∫ u, (empiricalSaddleKernel w u)^2 ∂empiricalPositiveRootMeasure a T) =
      (criticalIndex a T : ℝ)⁻¹ *
        ∑' j, ((a (j+1)/relaxationLength a T)^2+w^2)⁻¹^2 := by
  have he : (∫ u, (empiricalSaddleKernel w u)^2
      ∂Measure.sum (fun j : ℕ => Measure.dirac (a (j+1)/relaxationLength a T))) =
      ∑' j, ((a (j+1)/relaxationLength a T)^2+w^2)⁻¹^2 := by
    simpa only [one_smul, ENNReal.toReal_one, one_mul, empiricalSaddleKernel] using
      (integral_sum_dirac (f := fun u => (empiricalSaddleKernel w u)^2)
        (x := fun j : ℕ => a (j+1)/relaxationLength a T) (c := fun _ => 1) (fun _ => by norm_num))
  unfold empiricalPositiveRootMeasure
  rw [integral_smul_measure, he]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

theorem relaxationSaddleCurvature_eq_empirical_integral (a : ℕ → ℝ) (ε : Bool) (T w : ℝ) :
    relaxationSaddleCurvature a ε T w =
      2*(if ε then (1:ℝ) else 0)/((criticalIndex a T:ℝ)*w^2) +
        4*w^2*(∫ u, (empiricalSaddleKernel w u)^2 ∂empiricalPositiveRootMeasure a T) := by
  rw [integral_empiricalPositiveRootMeasure_saddleSquare]
  unfold relaxationSaddleCurvature
  ring

/-- The exact positive-saddle curvature in (7.21) converges to `2-q`. -/
theorem PowerCounting.tendsto_relaxationSaddleCurvature_at_exactSaddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    Tendsto (fun T => relaxationSaddleCurvature a ε T (relaxationExactSaddle a ε T))
      atTop (𝓝 (2-q)) := by
  have hw := h.tendsto_exactSaddle_unconditional ε
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hn : Tendsto (fun T : ℝ => (criticalIndex a T:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop)
  have hc := ((hn.const_mul (2*(if ε then (1:ℝ) else 0))).div (hw.pow 2) (pow_ne_zero 2 hu.ne'))
  have hg := ((hw.pow 2).const_mul 4).mul (h.tendsto_integral_empirical_saddleSquare_at_exactSaddle ε)
  have hv : 0 + 4*(limitingSaddleHeight q)^2*
      limitingSaddleSquareIntegral q (limitingSaddleHeight q) = 2-q := by
    unfold limitingSaddleSquareIntegral
    rw [limitingSaddleQ_at_height h.2.1 h.2.2.1]
    field_simp [hu.ne']
    simp
  have hh := hc.add hg
  simp only [mul_zero, zero_div] at hh
  rw [hv] at hh
  apply hh.congr
  intro T
  rw [relaxationSaddleCurvature_eq_empirical_integral]
  congr 1
  change (2*(if ε then (1:ℝ) else 0)*(criticalIndex a T:ℝ)⁻¹)/(relaxationExactSaddle a ε T)^2 =
    2*(if ε then (1:ℝ) else 0)/((criticalIndex a T:ℝ)*(relaxationExactSaddle a ε T)^2)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The literal second complex derivative at the positive exact saddle has
the curvature limit in Lemma 7.6. -/
theorem PowerCounting.tendsto_deriv_deriv_relaxationLogPhase_at_exactSaddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    Tendsto (fun T => deriv (deriv (relaxationLogPhase a ε T))
      (Complex.I*(relaxationExactSaddle a ε T:ℂ))) atTop (𝓝 ((2-q:ℝ):ℂ)) := by
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (h.tendsto_relaxationSaddleCurvature_at_exactSaddle ε)
  apply hh.congr'
  filter_upwards [h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_spec ε (h.saddlePointwiseLimit ε)] with T hT hw
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  exact (h.deriv_deriv_relaxationLogPhase_at_saddle ε hL hw.1 hw.2.1).symm

/-- The same literal second derivative at the negative imaginary saddle. -/
theorem PowerCounting.deriv_deriv_relaxationLogPhase_at_negative_saddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : 0 < w)
    (hroot : relaxationSaddleQ a ε T w = 1) :
    deriv (deriv (relaxationLogPhase a ε T)) (-Complex.I*(w:ℂ)) =
      (relaxationSaddleCurvature a ε T w : ℂ) := by
  have hd : HasDerivAt (deriv (relaxationLogPhase a ε T))
      (deriv (deriv (relaxationLogPhase a ε T)) (-Complex.I*(w:ℂ))) (-Complex.I*(w:ℂ)) := by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      (h.differentiableAt_deriv_relaxationLogPhase_imaginary ε hL (neg_ne_zero.mpr hw.ne')).hasDerivAt
  have hchain := (hd.comp (w:ℂ) ((hasDerivAt_id (w:ℂ)).const_mul (-Complex.I))).comp_ofReal
  have hQ := h.hasDerivAt_relaxationSaddleQ ε hL hw
  have hprod := ((hasDerivAt_id w).ofReal_comp.const_mul (-Complex.I)).mul
    ((hasDerivAt_const w (1:ℂ)).sub hQ.ofReal_comp)
  have heq : (fun r : ℝ => deriv (relaxationLogPhase a ε T) (-Complex.I*(r:ℂ))) =ᶠ[𝓝 w]
      (fun r : ℝ => (-Complex.I*(r:ℂ))*(1-(relaxationSaddleQ a ε T r:ℂ))) := by
    filter_upwards [Ioi_mem_nhds hw] with r hr
    have hh := (h.hasDerivAt_relaxationLogPhase_imaginary ε hL (neg_ne_zero.mpr hr.ne')).deriv
    have heven : relaxationSaddleQ a ε T (-r) = relaxationSaddleQ a ε T r := by
      simp [relaxationSaddleQ, positiveSaddleQ, reciprocalSquareSaddleSeries]
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul, heven] using hh
  have hu := hchain.unique (hprod.congr_of_eventuallyEq (by
    filter_upwards [heq] with r hr
    exact hr))
  dsimp at hu
  rw [hroot] at hu
  push_cast at hu
  have hwc : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp [hwc] at hu
  simpa using hu
/-- Both complex saddle curvatures have the limit `2-q`. -/
theorem PowerCounting.tendsto_deriv_deriv_relaxationLogPhase_at_negative_exactSaddle
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    Tendsto (fun T => deriv (deriv (relaxationLogPhase a ε T))
      (-Complex.I*(relaxationExactSaddle a ε T:ℂ))) atTop (𝓝 ((2-q:ℝ):ℂ)) := by
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (h.tendsto_relaxationSaddleCurvature_at_exactSaddle ε)
  apply hh.congr'
  filter_upwards [h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_spec ε (h.saddlePointwiseLimit ε)] with T hT hw
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  exact (h.deriv_deriv_relaxationLogPhase_at_negative_saddle ε hL hw.1 hw.2.1).symm

/-- The positive quantity `-w Q'_T(w)` in (7.21) equals the literal
squared-resolvent curvature. -/
theorem PowerCounting.neg_mul_deriv_relaxationSaddleQ {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) {T w : ℝ}
    (hL : 0 < relaxationLength a T) (hw : 0 < w) :
    -w*deriv (relaxationSaddleQ a ε T) w = relaxationSaddleCurvature a ε T w := by
  rw [(h.hasDerivAt_relaxationSaddleQ ε hL hw).deriv]
  field_simp [hw.ne']

/-- Eventual strict positivity at the actual saddle follows also from its
strictly positive limiting curvature. -/
theorem PowerCounting.eventually_exactSaddle_curvature_pos
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T in atTop, 0 < relaxationSaddleCurvature a ε T (relaxationExactSaddle a ε T) :=
  (h.tendsto_relaxationSaddleCurvature_at_exactSaddle ε).eventually_const_lt (sub_pos.mpr h.2.2.1)

end InfiniteDyson
