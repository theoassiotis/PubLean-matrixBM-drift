module

public import InfiniteDyson.RelaxationHorizontalPhase
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Local quantitative geometry of the limiting phase in Lemma 7.7 of
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

theorem deriv_limitingVerticalPhase_at_height {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    deriv (limitingVerticalPhase q) (limitingSaddleHeight q) = 0 := by
  rw [(hasDerivAt_limitingVerticalPhase hq (limitingSaddleHeight_pos hq hq₂)).deriv,
    limitingSaddleAmplitude_mul_height_rpow hq hq₂, sub_self, mul_zero]

theorem hasDerivAt_deriv_limitingVerticalPhase_at_height {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    HasDerivAt (deriv (limitingVerticalPhase q)) (q - 2) (limitingSaddleHeight q) := by
  let u := limitingSaddleHeight q
  have hu := limitingSaddleHeight_pos hq hq₂
  have hp : HasDerivAt (fun r : ℝ => r ^ (q - 2 : ℝ))
      ((q - 2) * u ^ (q - 2 - 1 : ℝ)) u :=
    Real.hasDerivAt_rpow_const (.inl hu.ne')
  have hd := (hasDerivAt_id u).mul ((hp.const_mul (limitingSaddleAmplitude q)).sub_const 1)
  have hv : 1 * (limitingSaddleAmplitude q * u ^ (q - 2 : ℝ) - 1) +
      u * (limitingSaddleAmplitude q * ((q - 2) * u ^ (q - 2 - 1 : ℝ))) = q - 2 := by
    have hscale : limitingSaddleAmplitude q * u ^ (q - 2 : ℝ) = 1 :=
      limitingSaddleAmplitude_mul_height_rpow hq hq₂
    rw [hscale, Real.rpow_sub_one hu.ne', sub_self, mul_zero, zero_add]
    calc
      _ = (limitingSaddleAmplitude q * u ^ (q - 2 : ℝ)) * (q - 2) := by
        field_simp [hu.ne']
        ring
      _ = _ := by rw [hscale, one_mul]
  simp only [id_eq] at hd
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with r hr
  exact (hasDerivAt_limitingVerticalPhase hq hr).deriv

theorem deriv_limitingHorizontalPhase_zero {q : ℝ} (hq : 0 < q) :
    deriv (limitingHorizontalPhase q) 0 = 0 := by
  rw [(hasDerivAt_limitingHorizontalPhase (v := 0) hq).deriv]
  simp

theorem hasDerivAt_deriv_limitingHorizontalPhase_zero {q : ℝ} (hq : 0 < q) :
    HasDerivAt (deriv (limitingHorizontalPhase q)) (2 - q) 0 := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
    · funext x
      rfl
    · simp
  have hb : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := hsquare.const_add 1
  have hp : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ ((q - 1) / 2 : ℝ)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := (q - 1) / 2)
      (x := 1 + (0 : ℝ) ^ 2) (.inl (by norm_num))).comp 0 hb
  have ha := (Real.hasDerivAt_arctan 0).const_mul (q - 1)
  have hs : HasDerivAt (fun x : ℝ => Real.sin ((q - 1) * Real.arctan x)) (q - 1) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((q - 1) * Real.arctan 0)).comp 0 ha
  have hd := (hasDerivAt_id (0 : ℝ)).sub (hp.mul hs)
  have he : 1 - (0 * Real.sin ((q - 1) * Real.arctan 0) +
      (1 + (0 : ℝ) ^ 2) ^ ((q - 1) / 2 : ℝ) * (q - 1)) = 2 - q := by
    simp
    ring
  rw [he] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall
    fun v => (hasDerivAt_limitingHorizontalPhase (v := v) hq).deriv)

private theorem quadratic_growth_of_positive_deriv_deriv {f : ℝ → ℝ} {u a R : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hd : HasDerivAt (deriv f) a u) (hzero : deriv f u = 0)
    (hf : ∀ x ∈ Ioo (u - R) (u + R), DifferentiableAt ℝ f x) :
    ∃ δ > 0, ∀ x, |x - u| < δ → (a / 4) * (x - u) ^ 2 ≤ f x - f u := by
  have hslope := hd.tendsto_slope.eventually (Ioi_mem_nhds (show a / 2 < a by linarith))
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hslope
  refine ⟨min r R, lt_min hr hR, ?_⟩
  intro x hx
  have hbox (y : ℝ) (hy : |y - u| ≤ |x - u|) : DifferentiableAt ℝ f y := by
    have hh := abs_lt.mp (hy.trans_lt (hx.trans_le (min_le_right r R)))
    exact hf y ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hfrac (y : ℝ) (hy : |y - u| ≤ |x - u|) (hne : y ≠ u) :
      a / 2 < (deriv f y) / (y - u) := by
    have hball' : y ∈ Metric.ball u r := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hy.trans_lt (hx.trans_le (min_le_left r R))
    have hy' := hball y hball' (show y ∈ ({u} : Set ℝ)ᶜ from hne)
    simpa only [mem_Ioi, slope_def_field, hzero, sub_zero] using hy'
  let g (y : ℝ) := f y - (a / 4) * (y - u) ^ 2
  have hg (y : ℝ) (hy : |y - u| ≤ |x - u|) :
      HasDerivAt g (deriv f y - (a / 2) * (y - u)) y := by
    have hp : HasDerivAt (fun t : ℝ => (t - u) ^ 2) (2 * (y - u)) y := by
      convert ((hasDerivAt_id y).sub_const u).pow 2 using 1
      · funext t
        rfl
      · simp
    have hh := (hbox y hy).hasDerivAt.sub (hp.const_mul (a / 4))
    convert hh using 1
    ring
  have hform (h : g u ≤ g x) : (a / 4) * (x - u) ^ 2 ≤ f x - f u := by
    dsimp [g] at h
    linarith
  rcases lt_trichotomy u x with h | rfl | h
  · apply hform
    have hseg (y : ℝ) (hy : y ∈ Icc u x) : |y - u| ≤ |x - u| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_pos (sub_pos.mpr h)]
      linarith [hy.2]
    have hm : MonotoneOn g (Icc u x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy => (hg y (hseg y hy)).continuousAt.continuousWithinAt)
      · intro y hy
        rw [interior_Icc] at hy
        exact (hg y (hseg y ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hs := hseg y ⟨hy.1.le, hy.2.le⟩
        rw [(hg y hs).deriv, sub_nonneg]
        exact ((lt_div_iff₀ (sub_pos.mpr hy.1)).mp (hfrac y hs hy.1.ne')).le
    exact hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le
  · simp
  · apply hform
    have hseg (y : ℝ) (hy : y ∈ Icc x u) : |y - u| ≤ |x - u| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_neg (sub_neg.mpr h)]
      linarith [hy.1]
    have hm : AntitoneOn g (Icc x u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (hg y (hseg y hy)).continuousAt.continuousWithinAt)
      · intro y hy
        rw [interior_Icc] at hy
        exact (hg y (hseg y ⟨hy.1.le, hy.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hs := hseg y ⟨hy.1.le, hy.2.le⟩
        rw [(hg y hs).deriv, sub_nonpos]
        exact ((lt_div_iff_of_neg (sub_neg.mpr hy.2)).mp (hfrac y hs hy.2.ne)).le
    exact hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le

theorem limitingHorizontalPhase_quadratic_near_zero {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    ∃ δ > 0, ∀ v, |v| < δ → ((2 - q) / 4) * v ^ 2 ≤ limitingHorizontalPhase q v := by
  obtain ⟨δ, hδ, h⟩ := quadratic_growth_of_positive_deriv_deriv (R := 1) zero_lt_one
    (sub_pos.mpr hq₂) (hasDerivAt_deriv_limitingHorizontalPhase_zero hq)
    (deriv_limitingHorizontalPhase_zero hq)
    (fun x _ => (hasDerivAt_limitingHorizontalPhase (v := x) hq).differentiableAt)
  exact ⟨δ, hδ, fun v hv => by simpa only [sub_zero, limitingHorizontalPhase_zero] using h v (by simpa using hv)⟩

theorem limitingVerticalPhase_quadratic_near_height {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    let u := limitingSaddleHeight q
    ∃ δ > 0, ∀ r, |r - u| < δ →
      ((2 - q) / 4) * (r - u) ^ 2 ≤ limitingVerticalPhase q u - limitingVerticalPhase q r := by
  let u := limitingSaddleHeight q
  have hu : 0 < u := limitingSaddleHeight_pos hq hq₂
  have hd : HasDerivAt (deriv (-(limitingVerticalPhase q))) (2 - q) u := by
    have h' := (hasDerivAt_deriv_limitingVerticalPhase_at_height hq hq₂).neg
    convert h' using 1
    · exact deriv.neg'
    · ring
  have hz : deriv (-(limitingVerticalPhase q)) u = 0 := by
    simp only [deriv.neg, u, deriv_limitingVerticalPhase_at_height hq hq₂, neg_zero]
  obtain ⟨δ, hδ, h⟩ := quadratic_growth_of_positive_deriv_deriv hu (sub_pos.mpr hq₂) hd hz
    (fun x hx => (hasDerivAt_limitingVerticalPhase hq (by simpa only [sub_self] using hx.1)).differentiableAt.neg)
  exact ⟨δ, hδ, fun r hr => by simpa only [Pi.neg_apply, neg_sub_neg] using h r hr⟩

private theorem eventually_rpow_abs_le_quarter_square {q : ℝ} (hq₂ : q < 2) (C : ℝ) :
    ∃ R ≥ 1, ∀ x, R ≤ |x| → C * |x| ^ q ≤ x ^ 2 / 4 := by
  have hlim : Tendsto (fun r : ℝ => C * r ^ (q - 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq₂)).const_mul C
  have he := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨r, hr⟩ := eventually_atTop.1 he
  refine ⟨max r 1, le_max_right _ _, fun x hx => ?_⟩
  have h1 : 1 ≤ |x| := (le_max_right _ _).trans hx
  have hpos : 0 < |x| := zero_lt_one.trans_le h1
  have hlt : C * |x| ^ (q - 2 : ℝ) < 1 / 4 := hr _ ((le_max_left _ _).trans hx)
  have hmul := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg |x|)
  have hscale : |x| ^ (q - 2 : ℝ) * |x| ^ 2 = |x| ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add hpos, sub_add_cancel]
  rw [mul_assoc, hscale, sq_abs] at hmul
  linarith

/-- Quadratic decay of the limiting vertical contour away from both saddles. -/
theorem limitingVerticalPhase_quadratic_tails {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    let u := limitingSaddleHeight q
    ∃ R, ∀ r, R ≤ |r| → (|r| - u) ^ 2 / 4 ≤
      limitingVerticalPhase q u - limitingVerticalPhase q r := by
  let u := limitingSaddleHeight q
  have hu := limitingSaddleHeight_pos hq hq₂
  obtain ⟨R, _, hR⟩ := eventually_rpow_abs_le_quarter_square hq₂ (limitingSaddleAmplitude q / q)
  refine ⟨max R u, fun r hr => ?_⟩
  have hU : u ≤ |r| := (le_max_right _ _).trans hr
  have hsq : (|r| - u) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs r]
    exact (sq_le_sq₀ (sub_nonneg.mpr hU) (abs_nonneg _)).mpr (sub_le_self _ hu.le)
  have hm : 0 ≤ limitingVerticalPhase q u := by
    rw [limitingVerticalPhase_at_height hq hq₂]
    positivity
  unfold limitingVerticalPhase at *
  linarith [hR r ((le_max_left _ _).trans hr)]

/-- Quadratic growth on the tails of the normalized limiting horizontal contour. -/
theorem limitingHorizontalPhase_quadratic_tails {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    ∃ R, ∀ v, R ≤ |v| → v ^ 2 / 4 ≤ limitingHorizontalPhase q v := by
  let C := ((2 : ℝ) ^ (q / 2 : ℝ) + 1) / q
  obtain ⟨R, hR, hbound⟩ := eventually_rpow_abs_le_quarter_square hq₂ C
  refine ⟨R, fun v hv => ?_⟩
  have h1 : 1 ≤ |v| := hR.trans hv
  have hvsq : 1 ≤ v ^ 2 := by
    rw [← sq_abs v]
    exact one_le_pow₀ h1
  have hmono : (1 + v ^ 2) ^ (q / 2 : ℝ) ≤ (2 : ℝ) ^ (q / 2 : ℝ) * |v| ^ q := by
    have hle : 1 + v ^ 2 ≤ 2 * |v| ^ 2 := by rw [sq_abs]; linarith
    have he : (2 * |v| ^ 2) ^ (q / 2 : ℝ) = (2 : ℝ) ^ (q / 2 : ℝ) * |v| ^ q := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 2
      ring
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  have hunit := Real.one_le_rpow h1 hq.le
  have hreal : -C * |v| ^ q ≤
      ((1 + v ^ 2) ^ (q / 2 : ℝ) * Real.cos (q * Real.arctan v) - 1) / q := by
    apply (le_div_iff₀ hq).mpr
    have hcos := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (q * Real.arctan v))
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + v ^ 2) (q / 2))
    dsimp [C]
    field_simp [hq.ne']
    linarith
  unfold limitingHorizontalPhase
  linarith [hbound v hv]

end
end InfiniteDyson
