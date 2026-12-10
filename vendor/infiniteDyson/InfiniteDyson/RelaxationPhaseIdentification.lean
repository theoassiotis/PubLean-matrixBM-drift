module

public import InfiniteDyson.RelaxationPhaseLocalLimit
public import InfiniteDyson.RelaxationHorizontalPhase
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Identification of the actual finite-time phase with the explicit phase in
Assiotis–Li v1, Lemma 7.5 and (7.19)–(7.20). The imaginary-axis derivative comes
from the beta integral. The origin bound fixes its additive constant. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

private noncomputable def phaseLimit (a : ℕ → ℝ) (origin : Bool) (z : ℂ) : ℂ :=
  limUnder atTop fun T => relaxationLogPhase a origin T z

private theorem isOpen_offReal : IsOpen {z : ℂ | z.im ≠ 0} :=
  isOpen_ne_fun Complex.continuous_im continuous_const

private theorem imaginary_mem_offReal {r : ℝ} (hr : r ≠ 0) :
    Complex.I * (r : ℂ) ∈ {z : ℂ | z.im ≠ 0} := by simpa using hr

private theorem phaseLimit_differentiableOn {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) :
    DifferentiableOn ℂ (phaseLimit a origin) {z : ℂ | z.im ≠ 0} := by
  apply (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit origin).differentiableOn
    _ isOpen_offReal
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  exact h.differentiableOn_relaxationLogPhase origin
    ((h.1.1 _ hT.2.1).trans_le hT.2.2.1)

private theorem phaseLimit_origin_independent {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) {z : ℂ} (hz : z.im ≠ 0) :
    phaseLimit a origin z = phaseLimit a false z := by
  have hCentral := (h.tendstoUniformlyOn_centralLog origin (isCompact_singleton (x := z))
    (by intro y hy; rwa [mem_singleton_iff.mp hy])).tendsto_at (mem_singleton z)
  have hBase := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit false).tendsto_at hz
  have hActual := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit origin).tendsto_at hz
  apply tendsto_nhds_unique hActual
  have hEq (T : ℝ) : relaxationLogPhase a origin T z = relaxationLogPhase a false T z +
      ((if origin then (1 : ℂ) else 0) * Complex.log z) / (criticalIndex a T : ℂ) := by
    unfold relaxationLogPhase
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_div]
    ring
  simpa only [← hEq, add_zero, phaseLimit] using hBase.add hCentral

private theorem phaseLimit_even {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) {z : ℂ} (hz : z.im ≠ 0) :
    phaseLimit a false (-z) = phaseLimit a false z := by
  have h₁ := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit false).tendsto_at
    (a := -z) (by simpa using hz)
  have h₂ := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit false).tendsto_at hz
  have hEven (T : ℝ) : relaxationLogPhase a false T (-z) = relaxationLogPhase a false T z := by
    simp only [relaxationLogPhase, Bool.false_eq_true, ↓reduceIte,
      zero_mul, zero_add, reciprocalRootLogSeries, neg_sq]
  exact tendsto_nhds_unique (h₁.congr fun T => hEven T) h₂

private theorem limitingComplexPhase_imaginary_eq (q r : ℝ) :
    limitingComplexPhase q (Complex.I * (r : ℂ)) = (limitingVerticalPhase q r : ℂ) := by
  have hsq : (Complex.I * (r : ℂ)) ^ 2 = -(↑(r ^ 2) : ℂ) := by
    rw [mul_pow, Complex.I_sq, Complex.ofReal_pow]
    ring
  have hpow : (r ^ 2) ^ (q / 2 : ℝ) = |r| ^ q := by
    rw [show q / 2 = (1 / 2 : ℝ) * q by ring, Real.rpow_mul (sq_nonneg r),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  unfold limitingComplexPhase limitingVerticalPhase
  rw [hsq, neg_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (sq_nonneg r), hpow]
  push_cast
  ring

private theorem phaseLimit_imaginary_im {a : ℕ → ℝ} {q c r : ℝ}
    (h : PowerCounting a q c) (hr : r ≠ 0) :
    (phaseLimit a false (Complex.I * (r : ℂ))).im = 0 := by
  have hb := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit false).tendsto_at
    (imaginary_mem_offReal hr)
  have he (T : ℝ) : (relaxationLogPhase a false T (Complex.I * (r : ℂ))).im = 0 := by
    have hsq : (Complex.I * (r : ℂ)) ^ 2 = -(↑(r ^ 2) : ℂ) := by
      rw [mul_pow, Complex.I_sq, Complex.ofReal_pow]
      ring
    have hIm : ((r : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    unfold relaxationLogPhase
    rw [hsq, reciprocalRootLogSeries_imaginary_eq]
    simp [Complex.add_im, Complex.div_ofReal_im, ← Complex.ofReal_natCast, hIm]
  have ht := (Complex.continuous_im.tendsto _).comp hb
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun T => (he T).symm)

private theorem phaseLimit_vertical_origin {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun r : ℝ => (phaseLimit a false (Complex.I * (r : ℂ))).re) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h.eventually_relaxationLogPhase_imaginary_re_le
  have hBound (r : ℝ) (hr : 0 < r) :
      -r ^ 2 / 2 ≤ (phaseLimit a false (Complex.I * (r : ℂ))).re ∧
      (phaseLimit a false (Complex.I * (r : ℂ))).re ≤ -r ^ 2 / 2 + C * r ^ q := by
    have hLocal := (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit false).tendsto_at
      (imaginary_mem_offReal hr.ne')
    have hRe := (Complex.continuous_re.tendsto _).comp hLocal
    constructor
    · apply ge_of_tendsto hRe
      refine Eventually.of_forall fun T => ?_
      have hn : 0 ≤ realRootLogSeries (fun j => a (j + 1) / relaxationLength a T) r := by
        apply tsum_nonneg
        intro j
        exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      simp only [Function.comp_apply, relaxationLogPhase_imaginary_re, Bool.false_eq_true,
        ↓reduceIte, zero_mul, zero_add]
      exact le_add_of_nonneg_right (div_nonneg hn (Nat.cast_nonneg _))
    · apply le_of_tendsto hRe
      filter_upwards [hC] with T hT
      simpa only [Function.comp_apply, abs_of_pos hr] using hT false r hr.ne'
  have hlo : Continuous fun r : ℝ => -r ^ 2 / 2 := by fun_prop
  have hhi : Continuous fun r : ℝ => -r ^ 2 / 2 + C * r ^ q :=
    hlo.add ((Real.continuous_rpow_const h.2.1.le).const_mul C)
  have hlo' : Tendsto (fun r : ℝ => -r ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have ht := hlo.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    simpa [ContinuousWithinAt] using ht
  have hhi' : Tendsto (fun r : ℝ => -r ^ 2 / 2 + C * r ^ q) (𝓝[>] 0) (𝓝 0) := by
    have ht := hhi.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    simpa [ContinuousWithinAt, Real.zero_rpow h.2.1.ne'] using ht
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi'
    (hPos.mono fun r hr => (hBound r hr).1)
    (hPos.mono fun r hr => (hBound r hr).2)

private theorem phaseLimit_imaginary_eq_of_pos {a : ℕ → ℝ} {q c r : ℝ}
    (h : PowerCounting a q c) (hr : 0 < r) :
    phaseLimit a false (Complex.I * (r : ℂ)) = limitingComplexPhase q (Complex.I * (r : ℂ)) := by
  let g (r : ℝ) := (phaseLimit a false (Complex.I * (r : ℂ))).re
  let V := limitingVerticalPhase q
  have hDeriv (w : ℝ) (hw : 0 < w) : HasDerivAt g (w * (limitingSaddleQ q w - 1)) w := by
    have hd := (phaseLimit_differentiableOn h false).differentiableAt
      (isOpen_offReal.mem_nhds (imaginary_mem_offReal hw.ne'))
    have hD := hd.hasDerivAt
    change HasDerivAt (phaseLimit a false) (deriv (phaseLimit a false) (Complex.I * (w : ℂ))) _ at hD
    have he := h.deriv_relaxationLogPhase_limit_imaginary false hw.ne'
    change deriv (phaseLimit a false) _ = _ at he
    rw [he, abs_of_pos hw] at hD
    have hComp := (hD.comp (w : ℂ) ((hasDerivAt_id (w : ℂ)).const_mul Complex.I)).real_of_complex
    convert hComp using 1 <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  let C := g 1 - V 1
  have heq : EqOn g (fun w => V w + C) (Ioi 0) := by
    refine isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPreconnected
      (fun w hw => (hDeriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => ((hasDerivAt_limitingVerticalPhase h.2.1 hw).add_const C).differentiableAt.differentiableWithinAt)
      ?_ (x := 1) (by exact zero_lt_one) ?_
    · intro w hw
      rw [(hDeriv w hw).deriv, ((hasDerivAt_limitingVerticalPhase h.2.1 hw).add_const C).deriv]
      rfl
    · dsimp [C]
      ring
  have hV : Tendsto V (𝓝[>] 0) (𝓝 0) := by
    simpa [V, ContinuousWithinAt, limitingVerticalPhase, Real.zero_rpow h.2.1.ne'] using
      (continuous_limitingVerticalPhase h.2.1.le).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
  have hConst : Tendsto g (𝓝[>] 0) (𝓝 C) := by
    have hPos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    simpa only [zero_add] using (hV.add tendsto_const_nhds).congr'
      (hPos.mono fun w hw => (heq hw).symm)
  have hC : C = 0 := tendsto_nhds_unique hConst (phaseLimit_vertical_origin h)
  rw [limitingComplexPhase_imaginary_eq]
  apply Complex.ext
  · simpa only [hC, add_zero, Complex.ofReal_re] using heq hr
  · simpa only [Complex.ofReal_im] using phaseLimit_imaginary_im h hr.ne'

theorem limitingComplexPhase_differentiableOn (q : ℝ) :
    DifferentiableOn ℂ (limitingComplexPhase q) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  have hslit : -z ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hRe : z.re = 0
    · left
      have hIm : z.im ≠ 0 := hz
      simp only [pow_two, Complex.neg_re, Complex.mul_re, hRe, zero_mul, zero_sub, neg_neg]
      exact mul_self_pos.mpr hIm
    · right
      have hIm : z.im ≠ 0 := hz
      simp only [pow_two, Complex.neg_im, Complex.mul_im, neg_ne_zero]
      intro hzero
      exact mul_ne_zero hRe hIm (by nlinarith only [hzero])
  have hpoly : DifferentiableAt ℂ (fun w : ℂ => -w ^ 2) z := by fun_prop
  have hbase : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 / 2) z := by fun_prop
  exact (hbase.add ((hpoly.cpow_const hslit).const_mul _)).differentiableWithinAt

private theorem phaseLimit_eqOn_upper {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    EqOn (phaseLimit a false) (limitingComplexPhase q) {z : ℂ | 0 < z.im} := by
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsub : U ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => ne_of_gt hz
  have hConvex : Convex ℝ U := convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0
  apply ((phaseLimit_differentiableOn h false).mono hsub).analyticOnNhd hU
    |>.eqOn_of_preconnected_of_mem_closure (((limitingComplexPhase_differentiableOn q).mono hsub).analyticOnNhd hU)
      hConvex.isPreconnected (z₀ := Complex.I) (by simp [U])
  have hT : Tendsto (fun r : ℝ => Complex.I * (r : ℂ)) (𝓝[>] 1) (𝓝 Complex.I) := by
    have hcont : Continuous (fun r : ℝ => Complex.I * (r : ℂ)) := by fun_prop
    simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Ioi (1 : ℝ)) (x := 1)
  apply mem_closure_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h₁ : 0 < r := zero_lt_one.trans hr
  refine ⟨phaseLimit_imaginary_eq_of_pos h h₁, ?_⟩
  simp only [mem_singleton_iff]
  intro he
  have : r = 1 := by simpa using congrArg Complex.im he
  exact hr.ne' this

private theorem phaseLimit_eqOn_offReal {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c)
    (origin : Bool) : EqOn (phaseLimit a origin) (limitingComplexPhase q) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  rw [phaseLimit_origin_independent h origin hz]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hneg : -z ∈ {w : ℂ | 0 < w.im} := by simpa using neg_pos.mpr hn
    rw [← phaseLimit_even h hz, ← limitingComplexPhase_neg]
    exact phaseLimit_eqOn_upper h hneg
  · exact phaseLimit_eqOn_upper h hp

/-- The exact finite-time phases converge to the explicit phase of §7.6 on
every compact set off the real axis. -/
theorem PowerCounting.tendstoLocallyUniformlyOn_relaxationLogPhase
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) :
    TendstoLocallyUniformlyOn (relaxationLogPhase a origin) (limitingComplexPhase q) atTop
      {z : ℂ | z.im ≠ 0} :=
  (h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit origin).congr_right
    (phaseLimit_eqOn_offReal h origin)

/-- The finite complex derivatives converge to the corresponding derivatives
of the explicit phase on the exact open off-real domain. -/
theorem PowerCounting.tendstoLocallyUniformlyOn_deriv_relaxationLogPhase
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun T => deriv^[k] (relaxationLogPhase a origin T))
      (deriv^[k] (limitingComplexPhase q)) atTop {z : ℂ | z.im ≠ 0} := by
  apply (h.tendstoLocallyUniformlyOn_deriv_relaxationLogPhase_limit origin k).congr_right
  induction k with
  | zero => exact phaseLimit_eqOn_offReal h origin
  | succ k hk =>
    simpa only [Function.iterate_succ_apply'] using hk.deriv isOpen_offReal

/-- The explicit logarithmic part `g_q` in (7.19). -/
noncomputable def limitingLogPart (q : ℝ) (z : ℂ) : ℂ :=
  (↑(limitingSaddleAmplitude q / q) : ℂ) * (-z ^ 2) ^ (↑q / 2 : ℂ)

/-- Lemma 7.5 for the source logarithmic phase and all its stated derivative
orders. The exact finite logarithmic part excludes the common quadratic. -/
theorem PowerCounting.tendstoLocallyUniformlyOn_deriv_relaxationLogPart
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun T => deriv^[k] (relaxationLogPart a origin T))
      (deriv^[k] (limitingLogPart q)) atTop {z : ℂ | z.im ≠ 0} := by
  have hDiff : ∀ᶠ T in atTop, DifferentiableOn ℂ (relaxationLogPart a origin T) {z | z.im ≠ 0} := by
    filter_upwards [h.eventually_relaxationLength_bounds] with T hT
    have hp : Differentiable ℂ (fun z : ℂ => z ^ 2 / 2) := by fun_prop
    exact (h.differentiableOn_relaxationLogPhase origin ((h.1.1 _ hT.2.1).trans_le hT.2.2.1)).sub
      hp.differentiableOn
  have hIter : ∀ n : ℕ, ∀ᶠ T in atTop,
      DifferentiableOn ℂ (deriv^[n] (relaxationLogPart a origin T)) {z | z.im ≠ 0} := by
    intro n
    induction n with
    | zero => exact hDiff
    | succ n hn =>
      filter_upwards [hn] with T hT
      simpa only [Function.iterate_succ_apply'] using hT.deriv isOpen_offReal
  induction k with
  | zero =>
    have hPhase := h.tendstoLocallyUniformlyOn_relaxationLogPhase origin
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_offReal] at hPhase ⊢
    intro K hK hCompact
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hPhase K hK hCompact) ε hε] with T hT
    intro z hz
    have hd := hT z hz
    change dist (limitingLogPart q z) (relaxationLogPart a origin T z) < ε
    have he : limitingLogPart q z = limitingComplexPhase q z - z ^ 2 / 2 := by
      unfold limitingLogPart limitingComplexPhase
      ring
    rw [he, relaxationLogPart, dist_sub_right]
    exact hd
  | succ k hk =>
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hk.deriv (hIter k) isOpen_offReal

end InfiniteDyson
