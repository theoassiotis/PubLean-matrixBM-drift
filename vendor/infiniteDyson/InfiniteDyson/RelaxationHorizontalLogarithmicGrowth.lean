module
public import InfiniteDyson.RelaxationLogarithmicGrowth

/-! The root-factor estimates behind Lemma 7.8(ii)–(iii), Assiotis–Li
arXiv:2609.26386v1, HTML lines 2522–2529.

The source splits the root product at a constant times its spatial
scale. This module follows that split exactly: the imaginary part gives
a lower bound for each head factor, while the logarithmic Taylor bound
and the checked inverse-square tail control the far factors. Integrals
are against the existing empirical root measure and are proved equal to
the real part of the actual logarithmic phase series.

The resulting norm bound is specialized to the source's horizontal
strips (ii) and closing wedge (iii). Since `q<2`, the power-logarithmic
cost is dominated by the actual quadratic part. The final corollary is
only the horizontal-tail part of (7.28); it does not assert a local
near-saddle estimate or the complete global contour inequality. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal Classical
namespace InfiniteDyson

def rootLogReal (z : ℂ) (u : ℝ) : ℝ := (Complex.log (1-z^2/(u:ℂ)^2)).re

theorem summable_reciprocalRootLogSeries {b : ℕ → ℝ}
    (hs : Summable (fun j => (b j)⁻¹^2)) (z : ℂ) :
    Summable (fun j => Complex.log (1-z^2/(b j:ℂ)^2)) := by
  have hc := (Complex.summable_ofReal.mpr hs).mul_left (-z^2)
  have he : (fun j => -z^2*((b j)⁻¹^2:ℝ)) = (fun j => -z^2/(b j:ℂ)^2) := by
    funext j
    push_cast
    simp only [div_eq_mul_inv,inv_pow]
  rw [he] at hc
  simpa only [sub_eq_add_neg,neg_div] using Complex.summable_log_one_add_of_summable hc

/-- Imaginary separation bounds each factor in the head of the product. -/
theorem rootLogReal_head_lower {d u R : ℝ} (hd : 0 < d) (hu : 0 < u)
    (huR : u ≤ R) {z : ℂ} (hz : d ≤ |z.im|) :
    -2*(|Real.log d|+Real.log R) ≤ rootLogReal z u := by
  have hR : 0 < R := hu.trans_le huR
  have h1 : d ≤ ‖(u:ℂ)-z‖ := by
    have hh := Complex.abs_im_le_norm ((u:ℂ)-z)
    simp only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] at hh
    exact hz.trans hh
  have h2 : d ≤ ‖(u:ℂ)+z‖ := by
    have hh := Complex.abs_im_le_norm ((u:ℂ)+z)
    simp only [Complex.add_im,Complex.ofReal_im,zero_add] at hh
    exact hz.trans hh
  have he : 1-z^2/(u:ℂ)^2 = ((u:ℂ)-z)*((u:ℂ)+z)/(u:ℂ)^2 := by
    have huC : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    field_simp [huC]
    ring
  have hn : d^2/u^2 ≤ ‖1-z^2/(u:ℂ)^2‖ := by
    rw [he,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    apply div_le_div_of_nonneg_right _ (sq_nonneg u)
    rw [pow_two]
    exact mul_le_mul h1 h2 hd.le (norm_nonneg _)
  have hl := Real.log_le_log (div_pos (sq_pos_of_pos hd) (sq_pos_of_pos hu)) hn
  rw [Real.log_div (pow_ne_zero 2 hd.ne') (pow_ne_zero 2 hu.ne'),Real.log_pow,Real.log_pow] at hl
  have huL := Real.log_le_log hu huR
  have hdL := neg_abs_le (Real.log d)
  unfold rootLogReal
  rw [Complex.log_re]
  nlinarith only [hl,huL,hdL]

/-- The far factors have inverse-square logarithmic cost. -/
theorem rootLogReal_tail_lower {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : 2*‖z‖ ≤ u) :
    -2*‖z‖^2*u⁻¹^2 ≤ rootLogReal z u := by
  have hsmall : ‖-(z^2/(u:ℂ)^2)‖ ≤ 1/2 := by
    rw [norm_neg,norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    apply (div_le_iff₀ (sq_pos_of_pos hu)).2
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖z‖) hz 2
    nlinarith
  have hh := Complex.norm_log_one_add_half_le_self hsmall
  simp only [norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at hh
  have hr := Complex.abs_re_le_norm (Complex.log (1-z^2/(u:ℂ)^2))
  have hrl := neg_abs_le (Complex.log (1-z^2/(u:ℂ)^2)).re
  have he : 1+ -(z^2/(u:ℂ)^2) = 1-z^2/(u:ℂ)^2 := by ring
  rw [he] at hh
  unfold rootLogReal
  rw [inv_pow]
  have hp : 0 ≤ ‖z‖^2/(u^2) := by positivity
  simp only [div_eq_mul_inv] at hh hp hr hrl ⊢
  nlinarith only [hh,hr,hrl,hp]

/-- The real logarithmic phase is an actual integral against the checked
empirical root measure. -/
theorem integral_empiricalPositiveRootMeasure_rootLogReal (a : ℕ → ℝ) (T : ℝ) (z : ℂ)
    (hs : Summable (fun j => (a (j+1)/relaxationLength a T)⁻¹^2)) :
    (∫ u, rootLogReal z u ∂empiricalPositiveRootMeasure a T) =
      (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re/(criticalIndex a T:ℝ) := by
  have hlog := summable_reciprocalRootLogSeries hs z
  have he : (∫ u, rootLogReal z u ∂Measure.sum
      (fun j : ℕ => Measure.dirac (a (j+1)/relaxationLength a T))) =
      (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re := by
    rw [show (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re =
      ∑' j, rootLogReal z (a (j+1)/relaxationLength a T) from (Complex.hasSum_re hlog.hasSum).tsum_eq.symm]
    simpa only [one_smul,ENNReal.toReal_one,one_mul] using
      (integral_sum_dirac (f := rootLogReal z) (x := fun j : ℕ => a (j+1)/relaxationLength a T)
        (c := fun _ => 1) (fun _ => by norm_num))
  unfold empiricalPositiveRootMeasure
  rw [integral_smul_measure,he]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_mul_inv]
  ring

theorem PowerCounting.integrable_empiricalPositiveRootMeasure_rootLogReal
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {T : ℝ}
    (hn : 0 < criticalIndex a T) (z : ℂ) :
    Integrable (rootLogReal z) (empiricalPositiveRootMeasure a T) := by
  have hs := summable_reciprocalRootLogSeries (h.summable_inverseSquare_rescaledRoots T) z
  have hi : Integrable (rootLogReal z) (Measure.sum
      (fun j : ℕ => Measure.dirac (a (j+1)/relaxationLength a T))) := by
    simpa only [one_smul,ENNReal.toReal_one,one_mul] using
      (integrable_sum_dirac (f := rootLogReal z) (x := fun j : ℕ => a (j+1)/relaxationLength a T)
        (c := fun _ => 1) (fun _ => by norm_num) (by simpa only [ENNReal.toReal_one,one_mul,rootLogReal] using (Complex.hasSum_re hs.hasSum).summable.norm))
  apply hi.smul_measure
  simp only [ne_eq,ENNReal.inv_eq_top,Nat.cast_eq_zero]
  exact ne_of_gt hn

/-- The literal head/tail lower estimate (7.8's proof), retaining explicit
cutoff costs before absorbing them into a power-logarithmic constant. -/
theorem integral_rootLogReal_lower_of_count_tail (μ : Measure ℝ)
    {q C D d R : ℝ} (hC : 0 < C) (hD : 0 < D) (hd : 0 < d) (hR : 1 ≤ R)
    {z : ℂ} (hz : d ≤ |z.im|) (hzR : 2*‖z‖ ≤ R)
    (hi : Integrable (rootLogReal z) μ) (hzero : μ (Iic 0) = 0)
    (hcount : μ (Ioc 0 R) ≤ ENNReal.ofReal (C*R^q))
    (htail : (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹^2) ∂μ) ≤ ENNReal.ofReal (D*R^(q-2))) :
    -2*(|Real.log d|+Real.log R)*C*R^q-2*‖z‖^2*D*R^(q-2) ≤
      ∫ u, rootLogReal z u ∂μ := by
  let H := 2*(|Real.log d|+Real.log R)
  have hHp : 0 ≤ H := by dsimp [H]; exact mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (Real.log_nonneg hR))
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hfin : μ (Ioc 0 R) ≠ ∞ := ne_of_lt (hcount.trans_lt ENNReal.ofReal_lt_top)
  have hmass : (μ (Ioc 0 R)).toReal ≤ C*R^q := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*R^q)] using hh
  have hhead : -H*C*R^q ≤ ∫ u in Ioc 0 R, rootLogReal z u ∂μ := by
    have hh := setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn measurableSet_Ioc
      (fun u hu => rootLogReal_head_lower hd hu.1 hu.2 hz)
    rw [setIntegral_const,smul_eq_mul,Measure.real_def] at hh
    have hm := mul_le_mul_of_nonpos_right hmass (neg_nonpos.mpr hHp)
    dsimp only [H] at *
    nlinarith only [hh,hm]
  have hlin : (∫⁻ u in Ioi R, ENNReal.ofReal (u⁻¹^2) ∂μ) ≤ ENNReal.ofReal (D*R^(q-2)) :=
    (lintegral_mono_set Ioi_subset_Ici_self).trans htail
  have hinv : IntegrableOn (fun u : ℝ => u⁻¹^2) (Ioi R) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (show AEStronglyMeasurable (fun u : ℝ => u⁻¹^2) (μ.restrict (Ioi R)) by fun_prop)
      (Eventually.of_forall (fun u => sq_nonneg u⁻¹))).mp
    exact ne_of_lt (hlin.trans_lt ENNReal.ofReal_lt_top)
  have hinvb : (∫ u in Ioi R, u⁻¹^2 ∂μ) ≤ D*R^(q-2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hinv (Eventually.of_forall (fun u => sq_nonneg u⁻¹))] at hlin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D*R^(q-2))).mp hlin
  have htailb : -2*‖z‖^2*D*R^(q-2) ≤ ∫ u in Ioi R, rootLogReal z u ∂μ := by
    have hh := setIntegral_mono_on (hinv.const_mul (-2*‖z‖^2)) hi.integrableOn measurableSet_Ioi
      (fun u hu => rootLogReal_tail_lower (hRp.trans hu) (hzR.trans hu.le))
    rw [integral_const_mul] at hh
    have hm := mul_le_mul_of_nonpos_left hinvb (by nlinarith [sq_nonneg ‖z‖] : -2*‖z‖^2 ≤ 0)
    nlinarith only [hh,hm]
  have hwhole : (∫ u, rootLogReal z u ∂μ) = ∫ u in Ioi 0, rootLogReal z u ∂μ := by
    apply integral_eq_setIntegral
    rw [ae_iff]
    convert hzero using 1
    congr 1
    ext u
    simp
  have he := intervalIntegral.integral_interval_add_Ioi
    (hi.integrableOn (s := Ioi (0:ℝ))) (hi.integrableOn (s := Ioi R))
  rw [intervalIntegral.integral_of_le hRp.le,←hwhole] at he
  dsimp only [H] at hhead
  linarith only [he,hhead,htailb]

/-- The source's explicit head/tail estimate for the actual root-log
series, uniform at all nonreal points and all sufficiently large times. -/
theorem PowerCounting.eventually_rootLogSeries_re_lower
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ T in atTop, ∀ d > 0, ∀ R ≥ 1,
      ∀ z : ℂ, d ≤ |z.im| → 2*‖z‖ ≤ R →
      -2*(|Real.log d|+Real.log R)*C*R^q-2*‖z‖^2*D*R^(q-2) ≤
        (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re/(criticalIndex a T:ℝ) := by
  obtain ⟨C,hC,hc⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  obtain ⟨D,hD,hd⟩ := h.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hc,hd,h.eventually_relaxationLength_bounds] with T hcT hdT hT d hdp R hR z hz hzR
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  rw [← integral_empiricalPositiveRootMeasure_rootLogReal a T z (h.summable_inverseSquare_rescaledRoots T)]
  exact integral_rootLogReal_lower_of_count_tail _ hC hD hdp hR hz hzR
    (h.integrable_empiricalPositiveRootMeasure_rootLogReal hT.2.1 z)
    (empiricalPositiveRootMeasure_Iic_zero h.1 hL) (hcT _ (zero_lt_one.trans_le hR))
    (hdT _ (zero_lt_one.trans_le hR))

private theorem horizontal_head_tail_absorb {q C D d Z N : ℝ}
    (_hq : 0 < q) (hq₂ : q < 2) (hC : 0 < C) (hD : 0 < D)
    (hZ : 2 ≤ Z) (hN : 0 ≤ N) (hNZ : N ≤ Z) :
    2*(|Real.log d|+Real.log (4*Z))*C*(4*Z)^q + 2*N^2*D*(4*Z)^(q-2) ≤
      (((4*|Real.log d|+18)*C*(4:ℝ)^q)+4*D)*Z^q*Real.log Z := by
  have hZp : 0 < Z := (by norm_num : (0:ℝ)<2).trans_le hZ
  have hL : (1:ℝ)/2 ≤ Real.log Z := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hh' := Real.log_le_log (by norm_num : (0:ℝ)<2) hZ
    norm_num at hh
    linarith
  have hLp : 0 ≤ Real.log Z := (by norm_num : (0:ℝ)≤1/2).trans hL
  have h4 : Real.log (4:ℝ) ≤ 4 := Real.log_le_self (by norm_num)
  have hlog : Real.log (4*Z) = Real.log 4+Real.log Z := Real.log_mul (by norm_num) hZp.ne'
  have hH : 2*(|Real.log d|+Real.log (4*Z)) ≤ (4*|Real.log d|+18)*Real.log Z := by
    rw [hlog]
    nlinarith [mul_nonneg (abs_nonneg (Real.log d)) (sub_nonneg.mpr hL)]
  have hhead : 2*(|Real.log d|+Real.log (4*Z))*C*(4*Z)^q ≤
      ((4*|Real.log d|+18)*C*(4:ℝ)^q)*Z^q*Real.log Z := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hZp.le]
    have hh := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ C*((4:ℝ)^q*Z^q))
    nlinarith only [hh]
  have hp : N^2*(4*Z)^(q-2) ≤ Z^q := by
    calc
      _ ≤ Z^2*Z^(q-2) := mul_le_mul
        (pow_le_pow_left₀ hN hNZ 2)
        (Real.rpow_le_rpow_of_nonpos hZp (by linarith) (sub_nonpos.mpr hq₂.le))
        (Real.rpow_nonneg (by positivity) _) (sq_nonneg Z)
      _ = _ := by
        rw [← Real.rpow_two Z,←Real.rpow_add hZp]
        congr 1
        ring
  have htail : 2*N^2*D*(4*Z)^(q-2) ≤ 4*D*Z^q*Real.log Z := by
    have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*D)
    have hh' := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4*D*Z^q)
    nlinarith only [hh,hh']
  exact (add_le_add hhead htail).trans_eq (by ring)

theorem relaxationLogPart_re (a : ℕ → ℝ) (ε : Bool) (T : ℝ) (z : ℂ) :
    (relaxationLogPart a ε T z).re =
      ((if ε then (1:ℝ) else 0)*Real.log ‖z‖+
        (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re)/(criticalIndex a T:ℝ) := by
  unfold relaxationLogPart relaxationLogPhase
  rw [add_sub_cancel_left]
  have hn : (criticalIndex a T:ℂ) = ((criticalIndex a T:ℝ):ℂ) := by simp
  rw [hn,Complex.div_ofReal_re]
  cases ε <;> simp [Complex.log_re]

/-- A uniform lower power-logarithmic bound for the literal phase away
from the real axis. It implies the horizontal and closing-wedge forms
of Lemma 7.8(ii)–(iii) after the elementary norm comparison. -/
theorem PowerCounting.eventually_relaxationLogPart_re_lower_norm
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (z : ℂ), d ≤ |z.im| →
      -K*(2+‖z‖)^q*Real.log (2+‖z‖) ≤ (relaxationLogPart a ε T z).re := by
  obtain ⟨C,D,hC,hD,hb⟩ := h.eventually_rootLogSeries_re_lower
  let B := ((4*|Real.log d|+18)*C*(4:ℝ)^q)+4*D
  refine ⟨B+2*|Real.log d|, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hb,h.eventually_relaxationLength_bounds] with T hT hnT ε z hz
  let Z := 2+‖z‖
  have hZ : 2 ≤ Z := by dsimp [Z]; linarith [norm_nonneg z]
  have hZp : 0 < Z := (by norm_num : (0:ℝ)<2).trans_le hZ
  have hR : 1 ≤ 4*Z := by linarith
  have hzR : 2*‖z‖ ≤ 4*Z := by dsimp [Z]; linarith [norm_nonneg z]
  have hh := hT d hd (4*Z) hR z hz hzR
  have ha := horizontal_head_tail_absorb (d := d) h.2.1 h.2.2.1 hC hD hZ (norm_nonneg z)
    (show ‖z‖ ≤ Z by dsimp [Z]; linarith)
  have hroot : -B*Z^q*Real.log Z ≤
      (reciprocalRootLogSeries (fun j => a (j+1)/relaxationLength a T) z).re/(criticalIndex a T:ℝ) := by
    dsimp only [B]
    linarith only [hh,ha]
  have hlogZ : (1:ℝ)/2 ≤ Real.log Z := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hh' := Real.log_le_log (by norm_num : (0:ℝ)<2) hZ
    norm_num at hh
    linarith
  have hpowZ : 1 ≤ Z^q := Real.one_le_rpow (by linarith) h.2.1.le
  have hP : (1:ℝ)/2 ≤ Z^q*Real.log Z := by nlinarith [mul_nonneg (sub_nonneg.mpr hpowZ) (sub_nonneg.mpr hlogZ)]
  have hn : (1:ℝ) ≤ (criticalIndex a T:ℝ) := by exact_mod_cast hnT.2.1
  have hnp : 0 < (criticalIndex a T:ℝ) := zero_lt_one.trans_le hn
  have hnorm : d ≤ ‖z‖ := hz.trans (Complex.abs_im_le_norm z)
  have hlog : -|Real.log d| ≤ Real.log ‖z‖ :=
    (neg_abs_le _).trans (Real.log_le_log hd hnorm)
  have hcentral : -|Real.log d| ≤
      ((if ε then (1:ℝ) else 0)*Real.log ‖z‖)/(criticalIndex a T:ℝ) := by
    cases ε
    · simp
    · simp only [↓reduceIte,one_mul]
      apply (le_div_iff₀ hnp).2
      nlinarith [mul_nonneg (abs_nonneg (Real.log d)) (sub_nonneg.mpr hn)]
  have hc : -2*|Real.log d| *Z^q*Real.log Z ≤
      ((if ε then (1:ℝ) else 0)*Real.log ‖z‖)/(criticalIndex a T:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hP (abs_nonneg (Real.log d))
    nlinarith only [hh,hcentral]
  rw [relaxationLogPart_re,add_div]
  dsimp only [Z] at hroot hc ⊢
  convert (add_le_add hc hroot) using 1
  ring

private theorem powerLog_le_scaled {q U Z A : ℝ} (hq : 0 < q)
    (hU : 2 ≤ U) (hZ : 2 ≤ Z) (hA : 1 ≤ A) (hZA : Z ≤ A*U) :
    Z^q*Real.log Z ≤ (A^q*(1+2*Real.log A))*U^q*Real.log U := by
  have hUp : 0 < U := (by norm_num : (0:ℝ)<2).trans_le hU
  have hZp : 0 < Z := (by norm_num : (0:ℝ)<2).trans_le hZ
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hlogU : (1:ℝ)/2 ≤ Real.log U := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hh' := Real.log_le_log (by norm_num : (0:ℝ)<2) hU
    norm_num at hh
    linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hpow : Z^q ≤ A^q*U^q := by
    rw [← Real.mul_rpow hAp.le hUp.le]
    exact Real.rpow_le_rpow hZp.le hZA hq.le
  have hl : Real.log Z ≤ (1+2*Real.log A)*Real.log U := by
    have hh := Real.log_le_log hZp hZA
    rw [Real.log_mul hAp.ne' hUp.ne'] at hh
    nlinarith [mul_nonneg hlogA (sub_nonneg.mpr hlogU)]
  have hh := mul_le_mul hpow hl (Real.log_nonneg (by linarith)) (by positivity : 0 ≤ A^q*U^q)
  nlinarith only [hh]

/-- The exact horizontal-strip form of Lemma 7.8(ii), with uniformity in
all central-atom choices and all imaginary heights in the fixed strip. -/
theorem PowerCounting.eventually_relaxationLogPart_re_lower_horizontal
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d W : ℝ}
    (hd : 0 < d) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (x v : ℝ), d ≤ |v| → |v| ≤ W →
      -C*(2+|x|)^q*Real.log (2+|x|) ≤ (relaxationLogPart a ε T ((x:ℂ)+Complex.I*(v:ℂ))).re := by
  obtain ⟨K,hK,hb⟩ := h.eventually_relaxationLogPart_re_lower_norm hd
  let A := 2+W
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAp : 0 < A := zero_lt_one.trans_le hA
  refine ⟨K*(A^q*(1+2*Real.log A)), mul_pos hK (mul_pos (Real.rpow_pos_of_pos hAp _)
    (by have := Real.log_nonneg hA; linarith)), ?_⟩
  filter_upwards [hb] with T hT ε x v hdv hvW
  let z : ℂ := (x:ℂ)+Complex.I*(v:ℂ)
  have hz : d ≤ |z.im| := by simpa [z] using hdv
  have hn : ‖z‖ ≤ |x|+W := by
    have hh : ‖z‖ ≤ |x|+|v| := by simpa [z] using Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hscale : 2+‖z‖ ≤ A*(2+|x|) := by
    dsimp [A]
    nlinarith [mul_nonneg hW (abs_nonneg x)]
  have hp := powerLog_le_scaled h.2.1 (show 2 ≤ 2+|x| by linarith [abs_nonneg x])
    (show 2 ≤ 2+‖z‖ by linarith [norm_nonneg z]) hA hscale
  have hm := mul_le_mul_of_nonneg_left hp hK.le
  have hh := hT ε z hz
  dsimp [z] at hh hm ⊢
  nlinarith only [hh,hm]

/-- The full horizontal phase has its exact positive quadratic term. -/
theorem PowerCounting.eventually_relaxationLogPhase_re_lower_horizontal
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d W : ℝ}
    (hd : 0 < d) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (x v : ℝ), d ≤ |v| → |v| ≤ W →
      (x^2-W^2)/2-C*(2+|x|)^q*Real.log (2+|x|) ≤
        (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*(v:ℂ))).re := by
  obtain ⟨C,hC,hb⟩ := h.eventually_relaxationLogPart_re_lower_horizontal hd hW
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with T hT ε x v hdv hvW
  have hh := hT ε x v hdv hvW
  have hv2 : v^2 ≤ W^2 := by nlinarith [sq_abs v, pow_le_pow_left₀ (abs_nonneg v) hvW 2]
  have hz : ((((x:ℂ)+Complex.I*(v:ℂ))^2)/2).re = (x^2-v^2)/2 := by
    simp only [pow_two,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  unfold relaxationLogPart at hh
  rw [Complex.sub_re,hz] at hh
  nlinarith only [hh,hv2]

/-- On any fixed horizontal strip separated from the real axis, the full
finite-time phase has a uniform positive quadratic lower bound in the tails. -/
theorem PowerCounting.eventually_relaxationLogPhase_horizontal_quadratic_tail
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d W : ℝ}
    (hd : 0 < d) (hW : 0 ≤ W) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (x v : ℝ),
      d ≤ |v| → |v| ≤ W → R ≤ |x| →
      x^2/4 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*(v:ℂ))).re := by
  obtain ⟨C,hC,hb⟩ := h.eventually_relaxationLogPhase_re_lower_horizontal hd hW
  have hl : Tendsto (fun s : ℝ => C*(Real.log s/s^(2-q))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (isLittleO_log_rpow_atTop (sub_pos.mpr h.2.2.1)).tendsto_div_nhds_zero.const_mul C
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hl.eventually_lt_const (by norm_num : (0:ℝ)<1/32))
  let R := max A (max 2 (2*W))
  have hR : 0 < R := (by norm_num : (0:ℝ)<2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with T hT ε x v hdv hvW hx
  have hx2 : 2 ≤ |x| := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxW : 2*W ≤ |x| := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  let U := 2+|x|
  have hUp : 0 < U := by dsimp [U]; positivity
  have hAU : A ≤ U := (le_max_left _ _).trans (hx.trans (by dsimp [U]; linarith))
  have hs := hA U hAU
  have hpow : U^q*U^(2-q) = U^2 := by
    rw [←Real.rpow_add hUp]
    norm_num
  have hcost : C*U^q*Real.log U ≤ U^2/32 := by
    have hh : C*Real.log U < (1/32)*U^(2-q) := by
      have hh : (C*Real.log U)/U^(2-q) < 1/32 := by simpa only [mul_div_assoc] using hs
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hUp _)).mp hh
    have hh' := mul_le_mul_of_nonneg_left hh.le (Real.rpow_nonneg hUp.le q)
    nlinarith only [hh',hpow]
  have hUx : U^2 ≤ 4*x^2 := by
    have hle : U ≤ 2*|x| := by dsimp [U]; linarith
    have hh := pow_le_pow_left₀ hUp.le hle 2
    nlinarith [sq_abs x]
  have hWx : W^2 ≤ x^2/4 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*W) hxW 2
    nlinarith [sq_abs x]
  have hh := hT ε x v hdv hvW
  change (x^2-W^2)/2-C*U^q*Real.log U ≤ _ at hh
  nlinarith only [hh,hcost,hUx,hWx]

private theorem norm_le_two_abs_re_of_wedge {x v : ℝ}
    (hv : |v| ≤ |x|/Real.sqrt 3) : ‖(x:ℂ)+Complex.I*(v:ℂ)‖ ≤ 2*|x| := by
  have hsq : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  have hvx : |v| ≤ |x| := hv.trans (div_le_self (abs_nonneg x) hsq)
  have hn : ‖(x:ℂ)+Complex.I*(v:ℂ)‖ ≤ |x|+|v| := by
    simpa using Complex.norm_le_abs_re_add_abs_im ((x:ℂ)+Complex.I*(v:ℂ))
  linarith

/-- The exact closing-wedge logarithmic bound of Lemma 7.8(iii), with
`|x|` in place of `2+|x|` for large real part. -/
theorem PowerCounting.eventually_relaxationLogPart_re_lower_wedge
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (x v : ℝ),
      d ≤ |v| → |v| ≤ |x|/Real.sqrt 3 → 2 ≤ |x| →
      -C*|x|^q*Real.log |x| ≤ (relaxationLogPart a ε T ((x:ℂ)+Complex.I*(v:ℂ))).re := by
  obtain ⟨K,hK,hb⟩ := h.eventually_relaxationLogPart_re_lower_norm hd
  let A : ℝ := 4
  have hA : 1 ≤ A := by norm_num [A]
  have hAp : 0 < A := by norm_num [A]
  refine ⟨K*(A^q*(1+2*Real.log A)), mul_pos hK (mul_pos (Real.rpow_pos_of_pos hAp _)
    (by have := Real.log_nonneg hA; linarith)), ?_⟩
  filter_upwards [hb] with T hT ε x v hdv hv hx
  let z : ℂ := (x:ℂ)+Complex.I*(v:ℂ)
  have hz : d ≤ |z.im| := by simpa [z] using hdv
  have hn : ‖z‖ ≤ 2*|x| := norm_le_two_abs_re_of_wedge hv
  have hscale : 2+‖z‖ ≤ A*|x| := by dsimp [A]; linarith
  have hp := powerLog_le_scaled h.2.1 hx
    (show 2 ≤ 2+‖z‖ by linarith [norm_nonneg z]) hA hscale
  have hm := mul_le_mul_of_nonneg_left hp hK.le
  have hh := hT ε z hz
  dsimp [z] at hh hm ⊢
  nlinarith only [hh,hm]

/-- The closing vertical segments also see a positive quadratic phase
in the exact wedge used by the source contour deformation. -/
theorem PowerCounting.eventually_relaxationLogPhase_wedge_quadratic_tail
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {d : ℝ} (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop, ∀ (ε : Bool) (x v : ℝ),
      d ≤ |v| → |v| ≤ |x|/Real.sqrt 3 → R ≤ |x| →
      x^2/4 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*(v:ℂ))).re := by
  obtain ⟨C,hC,hb⟩ := h.eventually_relaxationLogPart_re_lower_wedge hd
  have hl : Tendsto (fun s : ℝ => C*(Real.log s/s^(2-q))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (isLittleO_log_rpow_atTop (sub_pos.mpr h.2.2.1)).tendsto_div_nhds_zero.const_mul C
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hl.eventually_lt_const (by norm_num : (0:ℝ)<1/12))
  let R := max A 2
  have hR : 0 < R := (by norm_num : (0:ℝ)<2).trans_le (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with T hT ε x v hdv hv hx
  have hx2 : 2 ≤ |x| := (le_max_right _ _).trans hx
  have hxp : 0 < |x| := (by norm_num : (0:ℝ)<2).trans_le hx2
  have hs := hA |x| ((le_max_left _ _).trans hx)
  have hpow : |x|^q*|x|^(2-q) = x^2 := by
    rw [←Real.rpow_add hxp]
    norm_num [sq_abs]
  have hcost : C*|x|^q*Real.log |x| ≤ x^2/12 := by
    have hh : C*Real.log |x| < (1/12)*|x|^(2-q) := by
      have hh : (C*Real.log |x|)/|x|^(2-q) < 1/12 := by simpa only [mul_div_assoc] using hs
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hxp _)).mp hh
    have hh' := mul_le_mul_of_nonneg_left hh.le (Real.rpow_nonneg hxp.le q)
    nlinarith only [hh',hpow]
  have hv2 : v^2 ≤ x^2/3 := by
    have hh := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at hh
    exact hh
  have hh := hT ε x v hdv hv hx2
  have hz : ((((x:ℂ)+Complex.I*(v:ℂ))^2)/2).re = (x^2-v^2)/2 := by
    simp only [pow_two,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  unfold relaxationLogPart at hh
  rw [Complex.sub_re,hz] at hh
  nlinarith only [hh,hcost,hv2]

/-- The tail part of the actual dominant-saddle inequality (7.28): both
horizontal contours have a quadratic gap above their own saddle value. -/
theorem PowerCounting.eventually_exactSaddle_horizontal_tail_gap
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop, ∀ x : ℝ, R ≤ |x| →
      x^2/8 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*(relaxationExactSaddle a ε T:ℂ))).re-
        (relaxationLogPhase a ε T (Complex.I*(relaxationExactSaddle a ε T:ℂ))).re ∧
      x^2/8 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*((-relaxationExactSaddle a ε T:ℝ):ℂ))).re-
        (relaxationLogPhase a ε T (Complex.I*((-relaxationExactSaddle a ε T:ℝ):ℂ))).re := by
  let d := limitingSaddleHeight q/2
  let W := 3*limitingSaddleHeight q/2
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hd : 0 < d := half_pos hu
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨R₀,hR₀,hb⟩ := h.eventually_relaxationLogPhase_horizontal_quadratic_tail hd hW.le
  obtain ⟨C,hC,hc⟩ := h.eventually_relaxationLogPhase_imaginary_re_le
  let B := C*W^q
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos hW _)
  let R := max R₀ (Real.sqrt (8*B))
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [hb,hc,h.eventually_exactSaddle_bounds_unconditional ε] with T hT hcT hw x hx
  have hwlo : d < relaxationExactSaddle a ε T := hw.1
  have hwhi : relaxationExactSaddle a ε T < W := hw.2
  have hwp : 0 < relaxationExactSaddle a ε T := hd.trans hwlo
  have hpw : (relaxationExactSaddle a ε T)^q ≤ W^q :=
    Real.rpow_le_rpow hwp.le hwhi.le h.2.1.le
  have hcenter (r : ℝ) (hr : |r| = relaxationExactSaddle a ε T) :
      (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re ≤ B := by
    have hrp : r ≠ 0 := abs_pos.mp (hr ▸ hwp)
    have hh := hcT ε r hrp
    rw [hr] at hh
    have hm := mul_le_mul_of_nonneg_left hpw hC.le
    dsimp only [B]
    nlinarith only [hh,hm,sq_nonneg r]
  have hcpos := hcenter (relaxationExactSaddle a ε T) (abs_of_pos hwp)
  have hcneg := hcenter (-relaxationExactSaddle a ε T) (by rw [abs_neg,abs_of_pos hwp])
  have hxx : R₀ ≤ |x| := (le_max_left _ _).trans hx
  have hpp := hT ε x (relaxationExactSaddle a ε T) (by rw [abs_of_pos hwp]; exact hwlo.le)
    (by rw [abs_of_pos hwp]; exact hwhi.le) hxx
  have hpm := hT ε x (-relaxationExactSaddle a ε T) (by rw [abs_neg,abs_of_pos hwp]; exact hwlo.le)
    (by rw [abs_neg,abs_of_pos hwp]; exact hwhi.le) hxx
  have hsqrt : Real.sqrt (8*B) ≤ |x| := (le_max_right _ _).trans hx
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (8*B)) hsqrt 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ 8*B),sq_abs] at hs
  constructor <;> nlinarith only [hpp,hpm,hcpos,hcneg,hs]

/-- The actual vertical phase has the source's literal real series form. -/
theorem relaxationLogPhase_imaginary_re (a : ℕ → ℝ) (ε : Bool) (T r : ℝ) :
    (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re = -r^2/2+
      ((if ε then (1:ℝ) else 0)*Real.log |r|+
        realRootLogSeries (fun j => a (j+1)/relaxationLength a T) r)/(criticalIndex a T:ℝ) := by
  have hh := relaxationLogPart_imaginary_re a ε T r
  unfold relaxationLogPart at hh
  have hz : (Complex.I*(r:ℂ))^2/2 = ((-r^2/2:ℝ):ℂ) := by
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  rw [Complex.sub_re,hz,Complex.ofReal_re] at hh
  linarith only [hh]

/-- Both imaginary saddles have the same actual real phase value `M_T`. -/
theorem relaxationLogPhase_imaginary_re_even (a : ℕ → ℝ) (ε : Bool) (T r : ℝ) :
    (relaxationLogPhase a ε T (Complex.I*((-r:ℝ):ℂ))).re =
      (relaxationLogPhase a ε T (Complex.I*(r:ℂ))).re := by
  rw [relaxationLogPhase_imaginary_re,relaxationLogPhase_imaginary_re]
  simp [realRootLogSeries]

/-- The tail part of (7.28), expressed with the common saddle value `M_T`
on the two source contours. No local near-saddle estimate is assumed. -/
theorem PowerCounting.eventually_exactSaddle_horizontal_common_tail_gap
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ T in atTop, ∀ x : ℝ, R ≤ |x| →
      x^2/8 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*(relaxationExactSaddle a ε T:ℂ))).re-
        (relaxationLogPhase a ε T (Complex.I*(relaxationExactSaddle a ε T:ℂ))).re ∧
      x^2/8 ≤ (relaxationLogPhase a ε T ((x:ℂ)+Complex.I*((-relaxationExactSaddle a ε T:ℝ):ℂ))).re-
        (relaxationLogPhase a ε T (Complex.I*(relaxationExactSaddle a ε T:ℂ))).re := by
  obtain ⟨R,hR,hb⟩ := h.eventually_exactSaddle_horizontal_tail_gap ε
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with T hT x hx
  have hh := hT x hx
  rwa [relaxationLogPhase_imaginary_re_even] at hh

end InfiniteDyson
