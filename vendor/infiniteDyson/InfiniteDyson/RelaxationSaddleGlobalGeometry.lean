module

public import InfiniteDyson.RelaxationSaddleLocalGeometry

/-! The global quadratic saddle gaps (7.27)–(7.28) of Assiotis–Li v1.
Compact gaps use the strict limiting phase inequalities. The small vertical
interval and the unbounded tails use the finite-time product estimates. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

private theorem isOpen_offReal : IsOpen {z : ℂ | z.im ≠ 0} :=
  isOpen_ne_fun Complex.continuous_im continuous_const

private theorem exists_positive_compact_lower_bound {K : Set ℝ} {f : ℝ → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ K, e ≤ f x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x, hp x hx, fun y hy => hm hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

private theorem abs_re_sub_le_dist (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  rw [dist_eq_norm, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private theorem eventually_exactSaddle_vertical_middle_gap {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) {l R δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ T in atTop, ∀ r ∈ Icc l R,
      δ ≤ |r - relaxationExactSaddle a origin T| → e ≤
        relaxationSaddleLevel a origin T - (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re := by
  let u := limitingSaddleHeight q
  let m := limitingVerticalPhase q u
  let K := Icc l R ∩ {r : ℝ | δ / 2 ≤ |r - u|}
  have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hPos (r : ℝ) (hr : r ∈ K) : 0 < m - limitingVerticalPhase q r := by
    apply sub_pos.mpr
    apply limitingVerticalPhase_strict_maxima h.2.1 h.2.2.1 r
    · intro he
      have hsep := hr.2
      change δ / 2 ≤ |r - u| at hsep
      rw [show r = u from he, sub_self, abs_zero] at hsep
      linarith
    · have hrp : 0 < r := hl.trans_le hr.1.1
      exact ne_of_gt (lt_trans (neg_neg_of_pos hu) hrp)
  obtain ⟨e, he, hMin⟩ := exists_positive_compact_lower_bound hK
    (continuous_const.sub (continuous_limitingVerticalPhase h.2.1.le)).continuousOn hPos
  let f (r : ℝ) := Complex.I * (r : ℂ)
  have hf : Continuous f := by fun_prop
  have hImage : f '' K ⊆ {z : ℂ | z.im ≠ 0} := by
    rintro _ ⟨r, hr, rfl⟩
    have hrp := hl.trans_le hr.1.1
    simpa [f] using hrp.ne'
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_offReal).mp
    (h.tendstoLocallyUniformlyOn_relaxationLogPhase origin) _ hImage (hK.image hf)
  refine ⟨e / 2, half_pos he, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform (e / 4) (by positivity),
    Metric.tendsto_nhds.mp (h.tendsto_relaxationSaddleLevel origin) (e / 4) (by positivity),
    Metric.tendsto_nhds.mp (h.tendsto_exactSaddle_unconditional origin) (δ / 2) (half_pos hδ)]
    with T hUV hM hw r hr hAway
  rw [Real.dist_eq] at hw hM
  have hw' : |u - relaxationExactSaddle a origin T| < δ / 2 := by rwa [abs_sub_comm]
  have hrK : r ∈ K := ⟨hr, by
    change δ / 2 ≤ |r - u|
    have ht := abs_sub_le r u (relaxationExactSaddle a origin T)
    linarith only [hAway, hw', ht]⟩
  have hd := hUV (f r) (mem_image_of_mem f hrK)
  have hre := (abs_re_sub_le_dist _ _).trans_lt hd
  have hp := limitingComplexPhase_re_imaginary q r
  rw [mul_comm (r : ℂ) Complex.I] at hp
  change |(limitingComplexPhase q (f r)).re - (relaxationLogPhase a origin T (f r)).re| < e / 4 at hre
  have hfEq : (limitingComplexPhase q (f r)).re = limitingVerticalPhase q r := hp
  rw [hfEq] at hre
  have hlow := hMin r hrK
  change e ≤ m - limitingVerticalPhase q r at hlow
  have hm : m - e / 4 < relaxationSaddleLevel a origin T := by
    have hh := (abs_lt.mp hM).1
    linarith only [hh]
  have hv : (relaxationLogPhase a origin T (f r)).re < limitingVerticalPhase q r + e / 4 := by
    have hh := (abs_lt.mp hre).1
    linarith only [hh]
  change e / 2 ≤ relaxationSaddleLevel a origin T - (relaxationLogPhase a origin T (f r)).re
  linarith only [hlow, hm, hv]

private theorem eventually_exactSaddle_horizontal_middle_gap {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) {R δ s : ℝ} (hδ : 0 < δ) (hs : s = 1 ∨ s = -1) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ T in atTop, ∀ x : ℝ, δ ≤ |x| → |x| ≤ R → e ≤
      (relaxationLogPhase a origin T ((x : ℂ) + Complex.I * (↑(s * relaxationExactSaddle a origin T) : ℂ))).re -
        relaxationSaddleLevel a origin T := by
  let u := limitingSaddleHeight q
  let m := limitingVerticalPhase q u
  let d := u / 2
  let W := 3 * u / 2
  let B := Icc (-R) R
  let V := Icc (-W) W ∩ {v : ℝ | d ≤ |v|}
  let lift (p : ℝ × ℝ) := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  let K := lift '' (B ×ˢ V)
  let A := B ∩ {x : ℝ | δ ≤ |x|}
  let H := limitingComplexPhase q
  have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hd : 0 < d := half_pos hu
  have hAbs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hV (v : ℝ) (hlower : d ≤ |v|) (hupper : |v| ≤ W) : v ∈ V :=
    ⟨abs_le.mp hupper, hlower⟩
  have hLift : Continuous lift := by fun_prop
  have hVc : IsCompact V := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hK : IsCompact K := (isCompact_Icc.prod hVc).image hLift
  have hOff : K ⊆ {z : ℂ | z.im ≠ 0} := by
    rintro _ ⟨p, hp, rfl⟩
    have hpv := (hp.2 : p.2 ∈ V).2
    have hpos : 0 < |p.2| := hd.trans_le hpv
    simpa [lift, Complex.add_im, Complex.mul_im] using abs_pos.mp hpos
  have hMem (x : ℝ) (hx : x ∈ B) (v : ℝ) (hvv : v ∈ V) : lift (x, v) ∈ K :=
    mem_image_of_mem lift ⟨hx, hvv⟩
  have hv₀ : s * u ∈ V := by
    have hsU : |s * u| = u := by rw [abs_mul, hAbs, one_mul, abs_of_pos hu]
    exact hV _ (by rw [hsU]; dsimp only [d]; linarith) (by rw [hsU]; dsimp only [W]; linarith)
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hH := (limitingComplexPhase_differentiableOn q).continuousOn.mono hOff
  have hLine : ContinuousOn (fun x => (H (lift (x, s * u))).re - m) A := by
    refine (((Complex.continuous_re.comp_continuousOn hH).comp ?_ (fun x hx => hMem x hx.1 _ hv₀)).sub continuousOn_const)
    have hcl : Continuous (fun x : ℝ => lift (x, s * u)) := hLift.comp (continuous_id.prodMk continuous_const)
    exact hcl.continuousOn
  have hPos (x : ℝ) (hx : x ∈ A) : 0 < (H (lift (x, s * u))).re - m := by
    have hx0 := abs_pos.mp (hδ.trans_le hx.2)
    have hh := limitingComplexPhase_re_horizontal_strict h.2.1 h.2.2.1 hx0
    apply sub_pos.mpr
    rcases hs with rfl | rfl
    · simpa only [H, lift, one_mul, mul_comm Complex.I _] using hh.1
    · have he : lift (x, -1 * u) = (x : ℂ) - (u : ℂ) * Complex.I := by
        dsimp only [lift]
        push_cast
        ring
      rw [he]
      exact hh.2
  obtain ⟨e, he, hMin⟩ := exists_positive_compact_lower_bound hAc hLine hPos
  obtain ⟨η, hη, hC⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hH)
    (e / 6) (by positivity)
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_offReal).mp
    (h.tendstoLocallyUniformlyOn_relaxationLogPhase origin) K hOff hK
  refine ⟨e / 2, half_pos he, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform (e / 6) (by positivity),
    Metric.tendsto_nhds.mp (h.tendsto_relaxationSaddleLevel origin) (e / 6) (by positivity),
    Metric.tendsto_nhds.mp (h.tendsto_exactSaddle_unconditional origin) η hη,
    h.eventually_exactSaddle_bounds_unconditional origin] with T hUT hMT Hw hBounds x hx hR
  let w := relaxationExactSaddle a origin T
  have hw : 0 < w := hd.trans hBounds.1
  have hwv : s * w ∈ V := by
    have hsw : |s * w| = w := by rw [abs_mul, hAbs, one_mul, abs_of_pos hw]
    exact hV _ (by rw [hsw]; exact hBounds.1.le) (by rw [hsw]; exact hBounds.2.le)
  have hxB : x ∈ B := abs_le.mp hR
  have hDiff : dist (lift (x, s * w)) (lift (x, s * u)) = dist w u := by
    rw [dist_eq_norm, Real.dist_eq]
    have heq : lift (x, s * w) - lift (x, s * u) = Complex.I * (↑(s * (w - u)) : ℂ) := by
      dsimp only [lift]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hAbs, one_mul]
  have hc := hC _ (hMem x hxB _ hwv) _ (hMem x hxB _ hv₀) (hDiff ▸ Hw)
  have huc := hUT _ (hMem x hxB _ hwv)
  have hLower := hMin x ⟨hxB, hx⟩
  have hre₁ := abs_lt.mp ((abs_re_sub_le_dist _ _).trans_lt hc)
  have hre₂ := abs_lt.mp ((abs_re_sub_le_dist _ _).trans_lt huc)
  rw [Real.dist_eq] at hMT
  have hre₃ := abs_lt.mp hMT
  change e / 2 ≤ (relaxationLogPhase a origin T (lift (x, s * w))).re - relaxationSaddleLevel a origin T
  linarith only [hre₁.1, hre₂.2, hre₃.2, hLower]

private theorem eventually_exactSaddle_vertical_zero_gap {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (origin : Bool) :
    ∃ l e : ℝ, 0 < l ∧ 0 < e ∧ ∀ᶠ T in atTop, ∀ r ∈ Icc 0 l,
      e ≤ relaxationSaddleLevel a origin T - (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re := by
  let u := limitingSaddleHeight q
  let m := limitingVerticalPhase q u
  have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hm : 0 < m := by
    change 0 < limitingVerticalPhase q (limitingSaddleHeight q)
    rw [limitingVerticalPhase_at_height h.2.1 h.2.2.1]
    exact mul_pos (div_pos (sub_pos.mpr h.2.2.1) (by positivity [h.2.1])) (sq_pos_of_pos hu)
  obtain ⟨C, _, hBound⟩ := h.eventually_relaxationLogPhase_imaginary_re_le
  let g (r : ℝ) := -(r ^ 2) / 2 + C * r ^ q
  have hg₁ : Continuous (fun r : ℝ => -(r ^ 2) / 2) := by fun_prop
  have hg : Continuous g := hg₁.add ((Real.continuous_rpow_const h.2.1.le).const_mul C)
  have h0 : g 0 = 0 := by simp [g, Real.zero_rpow h.2.1.ne']
  have hLocal : ∀ᶠ r in 𝓝 (0 : ℝ), g r < m / 4 := hg.continuousAt.tendsto.eventually
    (Iio_mem_nhds (by rw [h0]; positivity))
  obtain ⟨L, hL, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp hLocal
  refine ⟨L / 2, m / 4, by positivity, by positivity, ?_⟩
  filter_upwards [hBound, (h.tendsto_relaxationSaddleLevel origin).eventually_const_lt (by linarith : m / 2 < m)]
    with T hT hM r hr
  have hb : r ∈ Metric.ball (0 : ℝ) L := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith only [hr.2, hL]
  have hh := hSmall r hb
  by_cases hr₀ : r = 0
  · subst r
    have hz : relaxationLogPhase a origin T 0 = 0 := by
      simp [relaxationLogPhase, reciprocalRootLogSeries]
    simp only [Complex.ofReal_zero, mul_zero, hz, Complex.zero_re, sub_zero]
    linarith only [hm, hM]
  · have he : (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re ≤ g r := by
      simpa only [g, abs_of_nonneg hr.1] using hT origin r hr₀
    linarith only [he, hh, hM]

private theorem relaxationLogPhase_vertical_abs (a : ℕ → ℝ) (origin : Bool) (T r : ℝ) :
    (relaxationLogPhase a origin T (Complex.I * ((|r| : ℝ) : ℂ))).re =
      (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr, relaxationLogPhase_imaginary_re_even]

/-- Lemma 7.9 on both complete contours. The distance to the two vertical
saddles is `||r|-w|`. At the origin the total real-valued extension obeys
the same lower bound, including the case of a single central root. -/
theorem PowerCounting.eventually_exactSaddle_quadratic_gaps
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ T in atTop,
      let w := relaxationExactSaddle a origin T
      let M := relaxationSaddleLevel a origin T
      0 < w ∧
      (∀ r : ℝ, c₀ * (|r| - w) ^ 2 ≤ M - (relaxationLogPhase a origin T (Complex.I * (r : ℂ))).re) ∧
      (∀ x v : ℝ, |v| = w →
        c₀ * x ^ 2 ≤ (relaxationLogPhase a origin T ((x : ℂ) + Complex.I * (v : ℂ))).re - M) := by
  let u := limitingSaddleHeight q
  let W := 3 * u / 2
  let m := limitingVerticalPhase q u
  have hu : 0 < u := limitingSaddleHeight_pos h.2.1 h.2.2.1
  have hW : 0 < W := by dsimp only [W]; positivity
  have hm : 0 < m := by
    change 0 < limitingVerticalPhase q (limitingSaddleHeight q)
    rw [limitingVerticalPhase_at_height h.2.1 h.2.2.1]
    exact mul_pos (div_pos (sub_pos.mpr h.2.2.1) (by positivity [h.2.1])) (sq_pos_of_pos hu)
  obtain ⟨δ, hδ, hNear⟩ := h.eventually_exactSaddle_local_gaps origin
  obtain ⟨l, ez, hl, hez, hZero⟩ := eventually_exactSaddle_vertical_zero_gap h origin
  obtain ⟨RV, hRV, hVerticalTail⟩ := h.eventually_relaxationLogPhase_vertical_quadratic_tail
  obtain ⟨RH, hRH, hHorizontalTail⟩ := h.eventually_exactSaddle_horizontal_common_tail_gap origin
  let R := max (max RV RH) W
  have hR : 0 < R := hW.trans_le (le_max_right _ _)
  obtain ⟨ev, hev, hVerticalMid⟩ := eventually_exactSaddle_vertical_middle_gap h origin (R := R) hl hδ
  obtain ⟨ep, hep, hPlusMid⟩ := eventually_exactSaddle_horizontal_middle_gap h origin (R := R)
    hδ (s := 1) (Or.inl rfl)
  obtain ⟨en, hen, hMinusMid⟩ := eventually_exactSaddle_horizontal_middle_gap h origin (R := R)
    hδ (s := -1) (Or.inr rfl)
  let e := min ez (min ev (min ep en))
  have he : 0 < e := lt_min hez (lt_min hev (lt_min hep hen))
  let c₀ := min ((2 - q) / 4) (min (1 / 8) (e / (R + W) ^ 2))
  have hDen : 0 < (R + W) ^ 2 := sq_pos_of_pos (add_pos hR hW)
  have hc₀ : 0 < c₀ := lt_min (by linarith [h.2.2.1]) (lt_min (by norm_num) (div_pos he hDen))
  have hcNear : c₀ ≤ (2 - q) / 4 := min_le_left _ _
  have hcTail : c₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hcMiddle (d : ℝ) (hd : |d| ≤ R + W) : c₀ * d ^ 2 ≤ e := by
    have hcE : c₀ ≤ e / (R + W) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hd' : d ^ 2 ≤ (R + W) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
    exact (mul_le_mul_of_nonneg_left hd' hc₀.le).trans ((le_div_iff₀ hDen).mp hcE)
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hNear, hZero, hVerticalTail, hHorizontalTail, hVerticalMid, hPlusMid, hMinusMid,
    h.eventually_exactSaddle_bounds_unconditional origin, (h.tendsto_relaxationSaddleLevel origin).eventually_const_lt hm]
    with T hNT hZT hVT hHT hVMT hPMT hMMT hBounds hLevel
  let w := relaxationExactSaddle a origin T
  change u / 2 < w ∧ w < W at hBounds
  have hw : 0 < w := (half_pos hu).trans hBounds.1
  refine ⟨hw, ?_, ?_⟩
  · intro r
    rw [← relaxationLogPhase_vertical_abs a origin T r]
    let y := |r|
    have hy : 0 ≤ y := abs_nonneg _
    by_cases hloc : |y - w| < δ
    · exact (mul_le_mul_of_nonneg_right hcNear (sq_nonneg _)).trans (hNT.1 y hloc)
    by_cases ht : R ≤ y
    · have hyStart : RV ≤ y := (le_max_left RV RH).trans ((le_max_left _ W).trans ht)
      have hVr := hVT origin y (by simpa only [abs_of_nonneg hy] using hyStart)
      have hwR : w ≤ R := hBounds.2.le.trans (le_max_right _ _)
      have hd : (y - w) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (hwR.trans ht)) (sub_le_self _ hw.le) 2
      have hc : c₀ * (y - w) ^ 2 ≤ y ^ 2 / 8 := by
        have haa := mul_le_mul_of_nonneg_right hcTail (sq_nonneg (y - w))
        linarith only [haa, hd]
      linarith only [hc, hVr, hLevel, sq_nonneg y]
    have hyR : y ≤ R := le_of_not_ge ht
    have hdist : |y - w| ≤ R + W := by
      rw [abs_le]
      constructor <;> linarith only [hy, hyR, hw.le, hBounds.2.le, hR, hW]
    have hce := hcMiddle (y - w) hdist
    by_cases hz : y ≤ l
    · exact hce.trans ((min_le_left _ _).trans (hZT y ⟨hy, hz⟩))
    · have hv := hVMT y ⟨le_of_not_ge hz, hyR⟩ (le_of_not_gt hloc)
      exact hce.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hv))
  · intro x v hv
    by_cases hloc : |x| < δ
    · exact (mul_le_mul_of_nonneg_right hcNear (sq_nonneg _)).trans (hNT.2 x v hloc hv)
    have hv' : v = w ∨ v = -w := by
      by_cases hv0 : 0 ≤ v
      · exact Or.inl (by simpa only [abs_of_nonneg hv0] using hv)
      · rw [abs_of_neg (lt_of_not_ge hv0)] at hv
        exact Or.inr (by linarith)
    by_cases ht : R ≤ |x|
    · have hp := hHT x ((le_max_right RV RH).trans ((le_max_left _ W).trans ht))
      apply (mul_le_mul_of_nonneg_right hcTail (sq_nonneg _)).trans
      rcases hv' with rfl | rfl
      · simpa only [div_eq_mul_inv, one_mul, mul_comm (x ^ 2), w, relaxationSaddleLevel] using hp.1
      · simpa only [div_eq_mul_inv, one_mul, mul_comm (x ^ 2), w, relaxationSaddleLevel] using hp.2
    have hxR : |x| ≤ R := le_of_not_ge ht
    have hcx := hcMiddle x (hxR.trans (le_add_of_nonneg_right hW.le))
    rcases hv' with rfl | rfl
    · have hh := hPMT x (le_of_not_gt hloc) hxR
      simp only [one_mul] at hh
      exact hcx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hh)))
    · have hh := hMMT x (le_of_not_gt hloc) hxR
      simp only [neg_one_mul] at hh
      exact hcx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hh)))

end InfiniteDyson
