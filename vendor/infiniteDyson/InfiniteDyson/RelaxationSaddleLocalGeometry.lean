module

public import InfiniteDyson.RelaxationPhaseIdentification
public import Mathlib.Analysis.Convex.Deriv

/-! The local quadratic part of Assiotis–Li v1 Lemma 7.9. The center is
the exact moving saddle, so the linear term vanishes there. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

private theorem isOpen_offReal : IsOpen {z : ℂ | z.im ≠ 0} :=
  isOpen_ne_fun Complex.continuous_im continuous_const

private theorem tendsto_moving_complex {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ}
    {z₀ : ℂ} {z : ℝ → ℂ} (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (h : TendstoLocallyUniformlyOn F G atTop U)
    (hG : ContinuousAt G z₀) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun T => F T (z T)) atTop (𝓝 (G z₀)) := by
  obtain ⟨K, ⟨hKmem, hK⟩, hKU⟩ := (compact_basis_nhds z₀).mem_iff.mp (hU.mem_nhds hz₀)
  have hKconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h K hKU hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz hKmem, Metric.tendstoUniformlyOn_iff.mp hKconv (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp (hG.tendsto.comp hz) (ε / 2) (half_pos hε)] with T htz hc hg
  exact (dist_triangle _ (G (z T)) _).trans_lt (by
    have hh := hc (z T) htz
    rw [dist_comm] at hh
    change dist (G (z T)) (G z₀) < ε / 2 at hg
    linarith)

private theorem saddle_coordinate_tendsto {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) (s : ℝ) :
    Tendsto (fun T => Complex.I * (↑(s * relaxationExactSaddle a origin T) : ℂ)) atTop
      (𝓝 (Complex.I * (↑(s * limitingSaddleHeight q) : ℂ))) := by
  have hc : Continuous (fun r : ℝ => Complex.I * (↑(s * r) : ℂ)) := by fun_prop
  exact hc.continuousAt.tendsto.comp (h.tendsto_exactSaddle_unconditional origin)

/-- The common actual value of the real phase at the two exact saddles. -/
noncomputable def relaxationSaddleLevel (a : ℕ → ℝ) (origin : Bool) (T : ℝ) : ℝ :=
  (relaxationLogPhase a origin T (Complex.I * (relaxationExactSaddle a origin T : ℂ))).re

theorem PowerCounting.tendsto_relaxationSaddleLevel {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) :
    Tendsto (relaxationSaddleLevel a origin) atTop
      (𝓝 (limitingVerticalPhase q (limitingSaddleHeight q))) := by
  have hu := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hz : Complex.I * (limitingSaddleHeight q : ℂ) ∈ {z | z.im ≠ 0} := by simpa using hu.ne'
  have hG := (limitingComplexPhase_differentiableOn q).differentiableAt
    (isOpen_offReal.mem_nhds hz) |>.continuousAt
  have hMove := tendsto_moving_complex isOpen_offReal hz
    (h.tendstoLocallyUniformlyOn_relaxationLogPhase origin) hG
    (by simpa only [one_mul] using saddle_coordinate_tendsto h origin 1)
  have hc := (Complex.continuous_re.tendsto _).comp hMove
  have he := limitingComplexPhase_re_imaginary q (limitingSaddleHeight q)
  rw [mul_comm _ Complex.I] at he
  rw [he] at hc
  exact hc

private theorem eventual_curvature_near_saddle {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T in atTop, ∀ z : ℂ,
      ‖z - Complex.I * (↑(s * relaxationExactSaddle a origin T) : ℂ)‖ < δ →
      z.im ≠ 0 ∧ (2 - q) / 2 ≤ (deriv (deriv (relaxationLogPhase a origin T)) z).re := by
  let u := limitingSaddleHeight q
  let z₀ := Complex.I * (↑(s * u) : ℂ)
  let zT (T : ℝ) := Complex.I * (↑(s * relaxationExactSaddle a origin T) : ℂ)
  let J := deriv (deriv (limitingComplexPhase q))
  have hz : z₀ ∈ {z : ℂ | z.im ≠ 0} := by
    have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
    rcases hs with rfl | rfl <;> simp [z₀, hu.ne']
  have hJdiff := ((limitingComplexPhase_differentiableOn q).deriv isOpen_offReal).deriv isOpen_offReal
  have hJ : ContinuousAt J z₀ := (hJdiff.differentiableAt (isOpen_offReal.mem_nhds hz)).continuousAt
  have hCauchy : TendstoLocallyUniformlyOn (fun T => deriv (deriv (relaxationLogPhase a origin T))) J
      atTop {z : ℂ | z.im ≠ 0} := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      h.tendstoLocallyUniformlyOn_deriv_relaxationLogPhase origin 2
  have hT : Tendsto zT atTop (𝓝 z₀) := saddle_coordinate_tendsto h origin s
  have hCurv : Tendsto (fun T => deriv (deriv (relaxationLogPhase a origin T)) (zT T)) atTop
        (𝓝 (↑(2 - q : ℝ) : ℂ)) := by
    rcases hs with rfl | rfl
    · simpa only [zT, one_mul] using h.tendsto_deriv_deriv_relaxationLogPhase_at_exactSaddle origin
    · simpa only [zT, neg_one_mul, one_mul, Complex.ofReal_neg, mul_neg, neg_mul] using
        h.tendsto_deriv_deriv_relaxationLogPhase_at_negative_exactSaddle origin
  have hValue : J z₀ = (↑(2 - q : ℝ) : ℂ) :=
    tendsto_nhds_unique (tendsto_moving_complex isOpen_offReal hz hCauchy hJ hT) hCurv
  have hq : 0 < 2 - q := sub_pos.mpr h.2.2.1
  have hOff : ∀ᶠ z in 𝓝 z₀, z ∈ {z : ℂ | z.im ≠ 0} := isOpen_offReal.mem_nhds hz
  have hE : ∀ᶠ z in 𝓝 z₀, z ∈ {z : ℂ | z.im ≠ 0} ∧ dist (J z) (J z₀) < (2 - q) / 4 :=
    hOff.and (Metric.tendsto_nhds.mp hJ.tendsto _ (by positivity))
  obtain ⟨R, hR, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hE
  let K := Metric.closedBall z₀ (R / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKle (z : ℂ) (hz : z ∈ K) : z ∈ {z : ℂ | z.im ≠ 0} ∧ dist (J z) (J z₀) < (2 - q) / 4 :=
    hBall z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_offReal).mp hCauchy K
    (fun z hz => (hKle z hz).1) hK
  refine ⟨R / 4, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ((2 - q) / 4) (by positivity),
    Metric.tendsto_nhds.mp hT (R / 4) (by positivity)] with T hU hM z hzT
  have hzK : z ∈ K := by
    apply Metric.mem_closedBall.mpr
    have hb := dist_triangle z (zT T) z₀
    change ‖z - zT T‖ < R / 4 at hzT
    have hn : dist z (zT T) < R / 4 := by simpa only [dist_eq_norm] using hzT
    linarith only [hb, hn, hM]
  have h₁ := hU z hzK
  have h₂ := (hKle z hzK).2
  have h₃ : dist (deriv (deriv (relaxationLogPhase a origin T)) z) (J z₀) < (2 - q) / 2 := by
    have ht := dist_triangle (deriv (deriv (relaxationLogPhase a origin T)) z) (J z) (J z₀)
    rw [dist_comm] at h₁
    linarith
  rw [dist_eq_norm, hValue] at h₃
  have hRe := Complex.abs_re_le_norm (deriv (deriv (relaxationLogPhase a origin T)) z - ↑(2 - q : ℝ))
  rw [Complex.sub_re, Complex.ofReal_re] at hRe
  exact ⟨(hKle z hzK).1, by linarith [neg_le_abs ((deriv (deriv (relaxationLogPhase a origin T)) z).re - (2 - q))]⟩

private theorem realTrace_derivatives {F : ℂ → ℂ} {U : Set ℂ} {D : Set ℝ} {z v : ℂ}
    (hU : IsOpen U) (hD : IsOpen D) (hF : DifferentiableOn ℂ F U)
    (htrace : ∀ x ∈ D, z + v * (x : ℂ) ∈ U) :
    let f := fun x : ℝ => (F (z + v * (x : ℂ))).re
    (∀ x ∈ D, HasDerivAt f ((deriv F (z + v * (x : ℂ))) * v).re x) ∧
    (∀ x ∈ D, HasDerivAt (deriv f) ((deriv (deriv F) (z + v * (x : ℂ))) * v * v).re x) := by
  let f := fun x : ℝ => (F (z + v * (x : ℂ))).re
  have hAff (x : ℝ) : HasDerivAt (fun y : ℂ => z + v * y) v (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul v).const_add z
  have hFirst (x : ℝ) (hx : x ∈ D) : HasDerivAt f (deriv F (z + v * (x : ℂ)) * v).re x := by
    have hF' := (hF.differentiableAt (hU.mem_nhds (htrace x hx))).hasDerivAt
    exact (hF'.comp (x : ℂ) (hAff x)).real_of_complex
  refine ⟨hFirst, fun x hx => ?_⟩
  have hF'' := ((hF.deriv hU).differentiableAt (hU.mem_nhds (htrace x hx))).hasDerivAt
  apply (((hF''.comp (x : ℂ) (hAff x)).mul_const v).real_of_complex).congr_of_eventuallyEq
  have hDx : ∀ᶠ y in 𝓝 x, y ∈ D := hD.mem_nhds hx
  exact hDx.mono fun y hy => (hFirst y hy).deriv

private theorem quadratic_growth_of_uniform_curvature {f : ℝ → ℝ} {R c : ℝ}
    (hR : 0 < R)
    (h₁ : ∀ x ∈ Ioo (-R) R, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Ioo (-R) R, DifferentiableAt ℝ (deriv f) x)
    (hCurv : ∀ x ∈ Ioo (-R) R, c ≤ deriv (deriv f) x)
    (hzero : deriv f 0 = 0) {x : ℝ} (hx : |x| < R) :
    (c / 2) * x ^ 2 ≤ f x - f 0 := by
  let D := Ioo (-R) R
  let g (y : ℝ) := f y - (c / 2) * y ^ 2
  have h0 : 0 ∈ D := ⟨neg_neg_of_pos hR, hR⟩
  have hxD : x ∈ D := abs_lt.mp hx
  have hG₁ (y : ℝ) (hy : y ∈ D) : HasDerivAt g (deriv f y - c * y) y := by
    have hPoly : HasDerivAt (fun t : ℝ => (c / 2) * t ^ 2) (c * y) y := by
      convert ((hasDerivAt_id y).pow 2).const_mul (c / 2) using 1 <;> (simp <;> ring)
    exact (h₁ y hy).hasDerivAt.sub hPoly
  have hG₂ (y : ℝ) (hy : y ∈ D) : HasDerivAt (deriv g) (deriv (deriv f) y - c) y := by
    have hLin : HasDerivAt (fun t : ℝ => c * t) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    apply ((h₂ y hy).hasDerivAt.sub hLin).congr_of_eventuallyEq
    have hDy : ∀ᶠ t in 𝓝 y, t ∈ D := isOpen_Ioo.mem_nhds hy
    exact hDy.mono fun t ht => (hG₁ t ht).deriv
  have hConvex : ConvexOn ℝ D g := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _) (fun y hy => (hG₁ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hG₂ y hy).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, (hG₂ y hy).deriv]
    exact sub_nonneg.mpr (hCurv y hy)
  have hDeriv₀ : HasDerivAt g 0 0 := by simpa only [hzero, mul_zero, sub_zero] using hG₁ 0 h0
  have hmin : g 0 ≤ g x := by
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · have hs := hConvex.slope_le_of_hasDerivAt hxD h0 hn hDeriv₀
      rw [slope_def_field] at hs
      have hpos : 0 < 0 - x := sub_pos.mpr hn
      exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ hpos).mp hs)
    · exact le_rfl
    · have hs := hConvex.le_slope_of_hasDerivAt h0 hxD hp hDeriv₀
      rw [slope_def_field] at hs
      have hpos : 0 < x - 0 := sub_pos.mpr hp
      exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hpos).mp hs)
  dsimp only [g] at hmin
  norm_num at hmin
  linarith

/-- Uniform local quadratic decay in the positive vertical and both
horizontal directions through the exact finite-time saddles. -/
theorem PowerCounting.eventually_exactSaddle_local_gaps
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T in atTop,
      (∀ r : ℝ, |r - relaxationExactSaddle a origin T| < δ →
        ((2 - q) / 4) * (r - relaxationExactSaddle a origin T) ^ 2 ≤
          relaxationSaddleLevel a origin T - (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re) ∧
      (∀ (x v : ℝ), |x| < δ → |v| = relaxationExactSaddle a origin T →
        ((2 - q) / 4) * x ^ 2 ≤ (relaxationLogPhase a origin T ((x : ℂ) + Complex.I * (v : ℂ))).re -
          relaxationSaddleLevel a origin T) := by
  obtain ⟨δPlus, hδPlus, hPlus⟩ := eventual_curvature_near_saddle h origin (s := 1) (Or.inl rfl)
  obtain ⟨δMinus, hδMinus, hMinus⟩ := eventual_curvature_near_saddle h origin (s := -1) (Or.inr rfl)
  let δ := min δPlus δMinus
  have hδ : 0 < δ := lt_min hδPlus hδMinus
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hPlus, hMinus, h.eventually_relaxationLength_bounds, h.eventually_relaxationLogPhase_critical origin]
    with T hPlus hMinus hT hcrit
  let w := relaxationExactSaddle a origin T
  let F := relaxationLogPhase a origin T
  let D := Ioo (-δ) δ
  have hF := h.differentiableOn_relaxationLogPhase origin ((h.1.1 _ hT.2.1).trans_le hT.2.2.1)
  have hC (x v : ℝ) (hx : x ∈ D) (hv : v = w ∨ v = -w) {d : ℂ} (hd : ‖d‖ = 1) :
      (Complex.I * (v : ℂ) + d * (x : ℂ)).im ≠ 0 ∧
      (2 - q) / 2 ≤ (deriv (deriv F) (Complex.I * (v : ℂ) + d * (x : ℂ))).re := by
    have hNorm : ‖Complex.I * (v : ℂ) + d * (x : ℂ) - Complex.I * (v : ℂ)‖ < δ := by
      rw [add_sub_cancel_left, norm_mul, hd, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr hx
    rcases hv with rfl | rfl
    · exact hPlus _ (by simpa only [one_mul] using hNorm.trans_le (min_le_left δPlus δMinus))
    · exact hMinus _ (by simpa only [neg_one_mul] using hNorm.trans_le (min_le_right δPlus δMinus))
  constructor
  · intro r hr
    let g (x : ℝ) := -(F (Complex.I * (w : ℂ) + Complex.I * (x : ℂ))).re
    have hg := realTrace_derivatives (z := Complex.I * (w : ℂ)) (v := Complex.I)
      isOpen_offReal isOpen_Ioo hF (fun x hx => (hC x w hx (Or.inl rfl) Complex.norm_I).1)
    have hFirst (x : ℝ) (hx : x ∈ D) :
        HasDerivAt g (-(deriv F (Complex.I * (w : ℂ) + Complex.I * (x : ℂ)) * Complex.I).re) x :=
      (hg.1 x hx).neg
    have hSecond (x : ℝ) (hx : x ∈ D) : HasDerivAt (deriv g)
        (deriv (deriv F) (Complex.I * (w : ℂ) + Complex.I * (x : ℂ))).re x := by
      have hg₂ := (hg.2 x hx).neg
      change HasDerivAt (deriv (-(fun y : ℝ => (F (Complex.I * (w : ℂ) + Complex.I * (y : ℂ))).re))) _ _
      rw [deriv.neg']
      simpa only [Pi.neg_def, mul_assoc, Complex.I_mul_I, mul_neg, mul_one,
        Complex.neg_re, neg_neg] using hg₂
    have hzero : deriv g 0 = 0 := by
      rw [(hFirst 0 ⟨neg_neg_of_pos hδ, hδ⟩).deriv]
      have hc : deriv F (Complex.I * (w : ℂ)) = 0 := hcrit.1
      simp only [Complex.ofReal_zero, mul_zero, add_zero, hc, zero_mul, Complex.zero_re, neg_zero]
    have hh := quadratic_growth_of_uniform_curvature hδ (fun x hx => (hFirst x hx).differentiableAt)
      (fun x hx => (hSecond x hx).differentiableAt)
      (fun x hx => by rw [(hSecond x hx).deriv]; exact (hC x w hx (Or.inl rfl) Complex.norm_I).2)
      hzero hr
    have he : Complex.I * (w : ℂ) + Complex.I * ((r - w : ℝ) : ℂ) = Complex.I * (r : ℂ) := by
      push_cast
      ring
    dsimp only [g] at hh
    rw [he] at hh
    simpa only [div_div, one_mul, show (2 : ℝ) * 2 = 4 by norm_num, Complex.ofReal_zero,
      mul_zero, add_zero, neg_sub_neg, w, F, relaxationSaddleLevel] using hh
  · intro x v hx hv
    have hv' : v = w ∨ v = -w := by
      by_cases hp : 0 ≤ v
      · exact Or.inl (by simpa only [abs_of_nonneg hp] using hv)
      · rw [abs_of_neg (lt_of_not_ge hp)] at hv
        exact Or.inr (by linarith)
    let g (y : ℝ) := (F (Complex.I * (v : ℂ) + (1 : ℂ) * (y : ℂ))).re
    have hg := realTrace_derivatives (z := Complex.I * (v : ℂ)) (v := (1 : ℂ))
      isOpen_offReal isOpen_Ioo hF (fun y hy => (hC y v hy hv' norm_one).1)
    have hzero : deriv g 0 = 0 := by
      rw [(hg.1 0 ⟨neg_neg_of_pos hδ, hδ⟩).deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one]
      rcases hv' with rfl | rfl
      · exact congrArg Complex.re hcrit.1
      · have hc := congrArg Complex.re hcrit.2
        simpa only [Complex.ofReal_neg, mul_neg, neg_mul, Complex.zero_re] using hc
    have hh := quadratic_growth_of_uniform_curvature hδ (fun y hy => (hg.1 y hy).differentiableAt)
      (fun y hy => (hg.2 y hy).differentiableAt)
      (fun y hy => by rw [(hg.2 y hy).deriv, mul_one, mul_one]; exact (hC y v hy hv' norm_one).2)
      hzero hx
    have hlevel : (F (Complex.I * (v : ℂ))).re = relaxationSaddleLevel a origin T := by
      rcases hv' with rfl | rfl
      · rfl
      · exact relaxationLogPhase_imaginary_re_even _ _ _ _
    change ((2 - q) / 2 / 2) * x ^ 2 ≤ g x - g 0 at hh
    simp only [g, Complex.ofReal_zero, mul_zero, add_zero, hlevel] at hh
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num, one_mul, F,
      add_comm (Complex.I * (v : ℂ)) (x : ℂ)] using hh

end InfiniteDyson
