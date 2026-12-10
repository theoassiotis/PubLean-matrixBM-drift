module

public import InfiniteDyson.FiniteDysonContourIdentification
public import InfiniteDyson.RelaxationScaledContour

/-! Finite capped deformation of the source fixed contour, for
Assiotis–Li, arXiv:2609.26386v1, Propositions 7.11 and 7.15.
The numerator is only required to be holomorphic on a neighbourhood
of the actual finite polygon; its reciprocal canonical factor may
have poles on the real axis outside that neighbourhood. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology Interval
namespace InfiniteDyson

/-- New endpoint on the horizontal line through a saddle. -/
def relaxationHorizontalEndpoint (h R : ℝ) (side : ℝ) : ℂ :=
  (side * R : ℝ) + Complex.I * (h : ℂ)

/-- The closed finite comparison chain: old graph, right connector,
reversed horizontal graph, and reversed left connector. Old and new
curves need not enclose nested regions. -/
def relaxationFiniteDeformationIntegral (f : ℂ → ℂ) (sign R h : ℝ) : ℂ :=
  finiteContourGraphIntegral f sign R +
    finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 3)
      (relaxationHorizontalEndpoint h R 1) -
    finiteContourSegmentIntegral f (relaxationHorizontalEndpoint h R (-1))
      (relaxationHorizontalEndpoint h R 1) -
    finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 0)
      (relaxationHorizontalEndpoint h R (-1))

/-- A local version of the entire divided-difference primitive. This is
what permits the meromorphic canonical reciprocal in each half-plane. -/
theorem exists_ball_divided_difference_primitive {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball c r)) (ζ : ℂ) :
    ∃ G : ℂ → ℂ, ∀ z ∈ Metric.ball c r, HasDerivAt G (dslope F ζ z) z := by
  have hd : DifferentiableOn ℂ (dslope F ζ) (Metric.ball c r) := by
    by_cases hζ : ζ ∈ Metric.ball c r
    · exact (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hζ)).mpr hF
    · exact (differentiableOn_dslope_of_notMem hζ).mpr hF
  exact hd.isExactOn_ball

/-- Logarithmic Cauchy primitive, with its derivative required only on
the local analytic domain. -/
theorem hasDerivAt_relaxationCauchyPrimitive {F G : ℂ → ℂ} {ζ c z : ℂ}
    (hG : HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hz : c * (z - ζ) ∈ Complex.slitPlane) :
    HasDerivAt (finiteCauchyPrimitive F G ζ c) (F z / (z - ζ)) z := by
  have hzn : z - ζ ≠ 0 := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hz)).2
  have hlin : HasDerivAt (fun w : ℂ => c * (w - ζ)) c z := by
    convert ((hasDerivAt_id z).sub_const ζ).const_mul c using 1 <;> simp
  have hh := hG.add ((hlin.clog hz).const_mul (F ζ))
  have he : dslope F ζ z + F ζ * (c / (c * (z - ζ))) = F z / (z - ζ) := by
    rw [dslope_of_ne F (sub_ne_zero.mp hzn), slope_def_field]
    field_simp
    ring
  exact hh.congr_deriv he

private theorem segment_mem_ball {a b c : ℂ} {r : ℝ}
    (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    finiteContourSegment a b t ∈ Metric.ball c r := by
  have he : finiteContourSegment a b t = (1 - t) • a + t • b := by
    simp [finiteContourSegment, Complex.real_smul]
    ring
  rw [he]
  exact (convex_ball c r) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- The selected logarithmic primitive computes a segment contained
in the actual local analytic ball. -/
theorem finiteContourSegmentIntegral_cauchy_on_ball {F G : ℂ → ℂ} {d : ℂ} {R : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball d R)) (ζ c a b : ℂ)
    (ha : a ∈ Metric.ball d R) (hb : b ∈ Metric.ball d R)
    (hG : ∀ z ∈ Metric.ball d R, HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hslit : ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane) :
    finiteContourSegmentIntegral (fun z => F z / (z - ζ)) a b =
      finiteCauchyPrimitive F G ζ c b - finiteCauchyPrimitive F G ζ c a := by
  apply finiteContourSegmentIntegral_eq_sub
  · intro r hr
    exact hasDerivAt_relaxationCauchyPrimitive
      (hG _ (segment_mem_ball ha hb hr)) hc (hslit r hr)
  · apply ((hF.continuousOn.comp (by unfold finiteContourSegment; fun_prop)
      (fun r hr => segment_mem_ball ha hb hr))).div
      (by unfold finiteContourSegment; fun_prop)
    intro r hr
    exact (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit r hr))).2

private theorem deformation_finiteContourSegment_re (a b : ℂ) (r : ℝ) :
    (finiteContourSegment a b r).re = (1 - r) * a.re + r * b.re := by
  simp only [finiteContourSegment, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
  ring

private theorem deformation_finiteContourSegment_im (a b : ℂ) (r : ℝ) :
    (finiteContourSegment a b r).im = (1 - r) * a.im + r * b.im := by
  simp only [finiteContourSegment, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
  ring

private theorem deformation_finiteContour_weighted_lt {A B C r : ℝ}
    (ha : A < C) (hb : B < C) (hr : r ∈ Icc (0 : ℝ) 1) : (1 - r) * A + r * B < C := by
  by_cases hz : r = 0
  · simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using ha
  · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
    have h₁ := mul_lt_mul_of_pos_left hb hpos
    have h₂ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hr.2)
    nlinarith

private theorem deformation_rotated_slit_segment_below {a b ζ : ℂ}
    (ha : a.im < ζ.im) (hb : b.im < ζ.im) :
    ∀ r ∈ Icc (0 : ℝ) 1, Complex.I * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    Complex.sub_im, zero_sub, deformation_finiteContourSegment_im]
  linarith [deformation_finiteContour_weighted_lt ha hb hr]

private theorem deformation_rotated_slit_segment_above {a b ζ : ℂ}
    (ha : ζ.im < a.im) (hb : ζ.im < b.im) :
    ∀ r ∈ Icc (0 : ℝ) 1, -Complex.I * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
    zero_mul, neg_mul, one_mul, Complex.sub_im, deformation_finiteContourSegment_im]
  linarith [deformation_finiteContour_weighted_lt (neg_lt_neg ha) (neg_lt_neg hb) hr]

private theorem deformation_rotated_slit_segment_right {a b ζ : ℂ} (ha : ζ.re < a.re) (hb : ζ.re < b.re)
    {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  have hright : ζ.re < (finiteContourSegment a b r).re := by
    rw [deformation_finiteContourSegment_re]
    linarith [deformation_finiteContour_weighted_lt (neg_lt_neg ha) (neg_lt_neg hb) hr]
  apply Complex.mem_slitPlane_iff.mpr
  right
  rcases hc with rfl | rfl <;>
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, neg_mul, one_mul, zero_add, Complex.sub_re] <;> linarith

private theorem deformation_rotated_slit_segment_left {a b ζ : ℂ} (ha : a.re < ζ.re) (hb : b.re < ζ.re)
    {c : ℂ} (hc : c = Complex.I ∨ c = -Complex.I) :
    ∀ r ∈ Icc (0 : ℝ) 1, c * (finiteContourSegment a b r - ζ) ∈ Complex.slitPlane := by
  intro r hr
  have hleft : (finiteContourSegment a b r).re < ζ.re := by
    rw [deformation_finiteContourSegment_re]
    exact deformation_finiteContour_weighted_lt ha hb hr
  apply Complex.mem_slitPlane_iff.mpr
  right
  rcases hc with rfl | rfl <;>
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, neg_mul, one_mul, zero_add, Complex.sub_re] <;> linarith

private theorem deformation_log_sub_log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring

private theorem deformation_log_sub_log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z - Complex.log (-z) = -(Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.sub_im, Complex.log_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, neg_zero, add_zero]
    ring

private theorem deformation_graph_cauchy_on_ball {F G : ℂ → ℂ} {d : ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball d r)) (ζ c : ℂ) (sign R : ℝ)
    (hV : ∀ k < 4, finiteContourGraphVertex sign R k ∈ Metric.ball d r)
    (hG : ∀ z ∈ Metric.ball d r, HasDerivAt G (dslope F ζ z) z) (hc : c ≠ 0)
    (hslit : ∀ k < 3, ∀ t ∈ Icc (0 : ℝ) 1,
      c * (finiteContourSegment (finiteContourGraphVertex sign R k)
        (finiteContourGraphVertex sign R (k+1)) t - ζ) ∈ Complex.slitPlane) :
    finiteContourGraphIntegral (fun z => F z / (z - ζ)) sign R =
      finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R 3) -
        finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R 0) := by
  calc
    _ = ∑ k ∈ Finset.range 3,
        (finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R (k+1)) -
         finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact finiteContourSegmentIntegral_cauchy_on_ball hF ζ c _ _
        (hV k (by omega)) (hV (k+1) (by omega)) hG hc (hslit k hk')
    _ = _ := Finset.sum_range_sub (fun k => finiteCauchyPrimitive F G ζ c (finiteContourGraphVertex sign R k)) 3

private theorem deformation_graph_slit {sign R u : ℝ} (hR : 0 < R) (hu : u ≠ sign) :
    ∀ k < 3, ∀ t ∈ Icc (0 : ℝ) 1,
      (if sign < u then Complex.I else -Complex.I) *
        (finiteContourSegment (finiteContourGraphVertex sign R k)
          (finiteContourGraphVertex sign R (k+1)) t - Complex.I * (u : ℂ)) ∈ Complex.slitPlane := by
  intro k hk
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  interval_cases k
  · apply deformation_rotated_slit_segment_left
    · simpa [finiteContourGraphVertex] using hR
    · simpa [finiteContourGraphVertex] using hs
    · split <;> simp
  · by_cases hsu : sign < u
    · simp only [hsu, ↓reduceIte]
      apply deformation_rotated_slit_segment_below <;> simpa [finiteContourGraphVertex] using hsu
    · simp only [hsu, ↓reduceIte]
      have hus : u < sign := lt_of_le_of_ne (le_of_not_gt hsu) hu
      apply deformation_rotated_slit_segment_above <;> simpa [finiteContourGraphVertex] using hus
  · apply deformation_rotated_slit_segment_right
    · simpa [finiteContourGraphVertex] using hs
    · simpa [finiteContourGraphVertex] using hR
    · split <;> simp



private theorem deformation_primitive_rotation_right {F G : ℂ → ℂ} (u : ℝ) {z : ℂ}
    (hz : 0 < z.re) :
    finiteCauchyPrimitive F G (Complex.I * (u : ℂ)) Complex.I z -
      finiteCauchyPrimitive F G (Complex.I * (u : ℂ)) (-Complex.I) z =
      F (Complex.I * (u : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
  have hh := deformation_log_sub_log_neg_of_im_pos
    (z := Complex.I * (z - Complex.I * (u : ℂ))) (by simpa [Complex.mul_im] using hz)
  rw [show -(Complex.I * (z - Complex.I * (u : ℂ))) =
    -Complex.I * (z - Complex.I * (u : ℂ)) by ring] at hh
  unfold finiteCauchyPrimitive
  linear_combination F (Complex.I * (u : ℂ)) * hh

private theorem deformation_primitive_rotation_left {F G : ℂ → ℂ} (u : ℝ) {z : ℂ}
    (hz : z.re < 0) :
    finiteCauchyPrimitive F G (Complex.I * (u : ℂ)) Complex.I z -
      finiteCauchyPrimitive F G (Complex.I * (u : ℂ)) (-Complex.I) z =
      F (Complex.I * (u : ℂ)) * (-(Real.pi : ℂ) * Complex.I) := by
  have hh := deformation_log_sub_log_neg_of_im_neg
    (z := Complex.I * (z - Complex.I * (u : ℂ))) (by simpa [Complex.mul_im] using hz)
  rw [show -(Complex.I * (z - Complex.I * (u : ℂ))) =
    -Complex.I * (z - Complex.I * (u : ℂ)) by ring] at hh
  unfold finiteCauchyPrimitive
  linear_combination F (Complex.I * (u : ℂ)) * hh

/-- Exact finite meromorphic deformation. Only the numerator on a local
ball containing the six vertices is holomorphic. The signed indicator
records winding differences without any nesting assumption. -/
theorem relaxationFiniteDeformationIntegral_cauchy_on_ball
    {F : ℂ → ℂ} {d : ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball d r))
    {sign R h u : ℝ} (hR : 0 < R) (hu : u ≠ sign) (huh : u ≠ h)
    (hV : ∀ k < 4, finiteContourGraphVertex sign R k ∈ Metric.ball d r)
    (hL : relaxationHorizontalEndpoint h R (-1) ∈ Metric.ball d r)
    (hH : relaxationHorizontalEndpoint h R 1 ∈ Metric.ball d r) :
    relaxationFiniteDeformationIntegral (fun z => F z / (z - Complex.I * (u : ℂ))) sign R h =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  obtain ⟨G, hG⟩ := exists_ball_divided_difference_primitive hF (Complex.I * (u : ℂ))
  let cOld : ℂ := if sign < u then Complex.I else -Complex.I
  let cNew : ℂ := if h < u then Complex.I else -Complex.I
  have hcOld : cOld ≠ 0 := by dsimp [cOld]; split <;> simp
  have hcNew : cNew ≠ 0 := by dsimp [cNew]; split <;> simp
  have hOld := deformation_graph_cauchy_on_ball hF (Complex.I * (u : ℂ)) cOld sign R
    hV hG hcOld (deformation_graph_slit hR hu)
  have hNew := finiteContourSegmentIntegral_cauchy_on_ball hF (Complex.I * (u : ℂ)) cNew
    (relaxationHorizontalEndpoint h R (-1)) (relaxationHorizontalEndpoint h R 1) hL hH hG hcNew
    (by
      by_cases hhu : h < u
      · dsimp [cNew]; rw [ite_eq_left hhu]
        apply deformation_rotated_slit_segment_below <;> simpa [relaxationHorizontalEndpoint] using hhu
      · dsimp [cNew]; rw [ite_eq_right hhu]
        have huh' : u < h := lt_of_le_of_ne (le_of_not_gt hhu) huh
        apply deformation_rotated_slit_segment_above <;> simpa [relaxationHorizontalEndpoint] using huh')
  have hRight := finiteContourSegmentIntegral_cauchy_on_ball hF (Complex.I * (u : ℂ)) cOld
    (finiteContourGraphVertex sign R 3) (relaxationHorizontalEndpoint h R 1)
    (hV 3 (by norm_num)) hH hG hcOld
    (deformation_rotated_slit_segment_right
      (by simpa [finiteContourGraphVertex] using hR)
      (by simpa [relaxationHorizontalEndpoint] using hR)
      (by dsimp [cOld]; split <;> simp))
  have hLeft := finiteContourSegmentIntegral_cauchy_on_ball hF (Complex.I * (u : ℂ)) cOld
    (finiteContourGraphVertex sign R 0) (relaxationHorizontalEndpoint h R (-1))
    (hV 0 (by norm_num)) hL hG hcOld
    (deformation_rotated_slit_segment_left
      (by simpa [finiteContourGraphVertex] using hR)
      (by simpa [relaxationHorizontalEndpoint] using hR)
      (by dsimp [cOld]; split <;> simp))
  have hRotR := deformation_primitive_rotation_right (F := F) (G := G) u
    (z := relaxationHorizontalEndpoint h R 1) (by simpa [relaxationHorizontalEndpoint] using hR)
  have hRotL := deformation_primitive_rotation_left (F := F) (G := G) u
    (z := relaxationHorizontalEndpoint h R (-1)) (by simpa [relaxationHorizontalEndpoint] using hR)
  rw [relaxationFiniteDeformationIntegral, hOld, hRight, hNew, hLeft]
  dsimp [cOld, cNew] at *
  by_cases hold : sign < u
  · by_cases hnew : h < u
    · simp only [hold, hnew, ↓reduceIte]
      ring
    · simp only [hold, hnew, ↓reduceIte]
      push_cast
      linear_combination hRotR - hRotL
  · by_cases hnew : h < u
    · simp only [hold, hnew, ↓reduceIte]
      push_cast
      linear_combination -hRotR + hRotL
    · simp only [hold, hnew, ↓reduceIte]
      ring

/-- The source denominator has residue `-F(iu)`. This fixes the
orientation and sign before passing to the unbounded contours. -/
theorem relaxationFiniteDeformationIntegral_crossing_on_ball
    {F : ℂ → ℂ} {d : ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball d r))
    {sign R h u : ℝ} (hR : 0 < R) (hu : u ≠ sign) (huh : u ≠ h)
    (hV : ∀ k < 4, finiteContourGraphVertex sign R k ∈ Metric.ball d r)
    (hL : relaxationHorizontalEndpoint h R (-1) ∈ Metric.ball d r)
    (hH : relaxationHorizontalEndpoint h R 1 ∈ Metric.ball d r) :
    relaxationFiniteDeformationIntegral (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R h =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  have heq : (fun z => F z / (Complex.I * (u : ℂ) - z)) =
      fun z => -(F z / (z - Complex.I * (u : ℂ))) := by
    funext z
    rw [show Complex.I * (u : ℂ) - z = -(z - Complex.I * (u : ℂ)) by ring, div_neg]
  have hneg (f : ℂ → ℂ) :
      relaxationFiniteDeformationIntegral (fun z => -f z) sign R h =
        -relaxationFiniteDeformationIntegral f sign R h := by
    simp only [relaxationFiniteDeformationIntegral, finiteContourGraphIntegral,
      finiteContourSegmentIntegral, mul_neg, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
    ring
  rw [heq, hneg, relaxationFiniteDeformationIntegral_cauchy_on_ball hF hR hu huh hV hL hH]
  ring


/-- Every bounded set separated from the real line in one half-plane
fits in a disk in that same half-plane. This supplies the local domain
for the meromorphic numerator on any finite capped deformation. -/
theorem exists_ball_in_halfplane_cover {sign d M : ℝ} (hsign : |sign| = 1) (hd : 0 < d) :
    ∃ c : ℂ, ∃ r : ℝ, Metric.ball c r ⊆ {z : ℂ | 0 < sign * z.im} ∧
      ∀ z : ℂ, ‖z‖ ≤ M → d ≤ sign * z.im → z ∈ Metric.ball c r := by
  let C : ℝ := (M ^ 2 + d ^ 2 + 1) / d
  have hC : 0 < C := div_pos (by positivity) hd
  have hCd : C * d = M ^ 2 + d ^ 2 + 1 := by dsimp [C]; field_simp
  have hs2 : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hr : 0 < C - d / 2 := by nlinarith [sq_nonneg M, sq_nonneg d]
  refine ⟨Complex.I * ((sign * C : ℝ) : ℂ), C - d / 2, ?_, ?_⟩
  · intro z hz
    have hi := Complex.abs_im_le_norm (z - Complex.I * ((sign * C : ℝ) : ℂ))
    have hn : ‖z - Complex.I * ((sign * C : ℝ) : ℂ)‖ < C - d / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add] at hi
    have habs : |sign * (z.im - sign * C)| < C - d / 2 := by
      rw [abs_mul, hsign, one_mul]
      exact hi.trans_lt hn
    have heq : sign * (z.im - sign * C) = sign * z.im - C := by nlinarith [hs2]
    rw [heq] at habs
    exact lt_of_lt_of_le (by linarith : 0 < d / 2) (by linarith [(abs_lt.mp habs).1])
  · intro z hz hzi
    have hM : 0 ≤ M := (norm_nonneg z).trans hz
    have hnorm : z.re ^ 2 + z.im ^ 2 ≤ M ^ 2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg z) hz 2
      simpa only [Complex.sq_norm, Complex.normSq_apply, ← pow_two] using hh
    rw [Metric.mem_ball, dist_eq_norm, Complex.norm_def]
    apply (Real.sqrt_lt' hr).mpr
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, sub_zero]
    have hm := mul_le_mul_of_nonneg_left hzi hC.le
    nlinarith [hs2, sq_nonneg d]

/-- A finite subset of either open half-plane admits the preceding
local analytic disk. No global entire numerator is assumed. -/
theorem Finset.exists_ball_in_halfplane {S : Finset ℂ} {sign : ℝ}
    (hsign : |sign| = 1) (hS : ∀ z ∈ S, 0 < sign * z.im) :
    ∃ c : ℂ, ∃ r : ℝ, Metric.ball c r ⊆ {z : ℂ | 0 < sign * z.im} ∧
      ∀ z ∈ S, z ∈ Metric.ball c r := by
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, d ≤ sign * z.im := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨d, hd, hSd⟩ := ih (fun z hz => hS z (Finset.mem_insert_of_mem hz))
      refine ⟨min d (sign * a.im), lt_min hd (hS a (by simp)), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hSd z hz)
  obtain ⟨d, hd, hSd⟩ := hd
  obtain ⟨M, hM⟩ := S.finite_toSet.isBounded.exists_norm_le
  obtain ⟨c, r, hsub, hcover⟩ := exists_ball_in_halfplane_cover (M := M) hsign hd
  exact ⟨c, r, hsub, fun z hz => hcover z (hM z hz) (hSd z hz)⟩


/-- Finite deformation on either open half-plane, with the local disk
constructed from the actual six vertices. -/
theorem relaxationFiniteDeformationIntegral_crossing
    {F : ℂ → ℂ} {sign R h u : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < sign * z.im})
    (hsign : |sign| = 1) (hR : 0 < R) (hh : 0 < sign * h)
    (hu : u ≠ sign) (huh : u ≠ h) :
    relaxationFiniteDeformationIntegral (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R h =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  let S : Finset ℂ := insert (relaxationHorizontalEndpoint h R (-1))
    (insert (relaxationHorizontalEndpoint h R 1)
      ((Finset.range 4).image (finiteContourGraphVertex sign R)))
  have hs2 : sign * sign = 1 := by nlinarith [sq_abs sign]
  have hVert (k : ℕ) (hk : k < 4) : 0 < sign * (finiteContourGraphVertex sign R k).im := by
    have hsr : 0 < R / Real.sqrt 3 := div_pos hR (Real.sqrt_pos.mpr (by norm_num))
    interval_cases k <;> simp only [finiteContourGraphVertex, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, zero_mul, mul_one, sub_zero, zero_add] <;>
      nlinarith [hs2]
  have hS : ∀ z ∈ S, 0 < sign * z.im := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | rfl | ⟨k, hk, rfl⟩
    · simpa [relaxationHorizontalEndpoint] using hh
    · simpa [relaxationHorizontalEndpoint] using hh
    · exact hVert k hk
  obtain ⟨c, r, hsub, hcover⟩ := Finset.exists_ball_in_halfplane hsign hS
  apply relaxationFiniteDeformationIntegral_crossing_on_ball (hF.mono hsub) hR hu huh
  · intro k hk
    exact hcover _ (by simp [S, Finset.mem_image]; exact Or.inr (Or.inr ⟨k, hk, rfl⟩))
  · exact hcover _ (by simp [S])
  · exact hcover _ (by simp [S])

/-- The numerator of the actual existing analytic contour core, before
its crossing Cauchy factor. -/
def analyticContourNumerator {b : ℝ} (v : ExtendedInitial b)
    (s x t y u : ℝ) (z : ℂ) : ℂ :=
  heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
    v.canonical (Complex.I * (u : ℂ)) / v.canonical z

theorem analyticContourCore_eq_numerator_div {b : ℝ} (v : ExtendedInitial b)
    (s x t y u : ℝ) (z : ℂ) :
    analyticContourCore v s x t y z u =
      analyticContourNumerator v s x t y u z / (Complex.I * (u : ℂ) - z) := by
  simp only [analyticContourCore, analyticContourNumerator, div_eq_mul_inv]
  ring

/-- All zeros of the canonical function are real, so the actual
meromorphic numerator is holomorphic on either deformation half-plane. -/
theorem analyticContourNumerator_differentiableOn_halfplane {b : ℝ}
    (v : ExtendedInitial b) (s x t y u sign : ℝ) :
    DifferentiableOn ℂ (analyticContourNumerator v s x t y u)
      {z : ℂ | 0 < sign * z.im} := by
  have hheat : Differentiable ℂ (fun z => heat s (x : ℂ) z) := by
    unfold heat
    fun_prop
  apply (((hheat.mul_const (heat t (-Complex.I * (y : ℂ)) (u : ℂ))).mul_const
    (v.canonical (Complex.I * (u : ℂ)))).differentiableOn).div v.canonical_entire.differentiableOn
  intro z hz
  apply v.canonical_ne_zero_of_im_ne_zero
  intro he
  simp only [mem_setOf_eq, he, mul_zero, lt_self_iff_false] at hz

/-- At every nonzero crossing height the canonical quotient cancels.
The omitted height zero is a Lebesgue null value. -/
theorem analyticContourNumerator_at_crossing {b : ℝ} (v : ExtendedInitial b)
    (s x t y : ℝ) {u : ℝ} (hu : u ≠ 0) :
    analyticContourNumerator v s x t y u (Complex.I * (u : ℂ)) =
      heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ) := by
  unfold analyticContourNumerator
  apply mul_div_cancel_right₀
  apply v.canonical_ne_zero_of_im_ne_zero
  simpa using hu

/-- The exact finite capped meromorphic deformation of the current
`contourIntegral` integrand, with the crossed heat residue and source sign. -/
theorem relaxationFiniteDeformationIntegral_analyticContourCore {b : ℝ}
    (v : ExtendedInitial b) (s x t y : ℝ) {sign R h u : ℝ}
    (hsign : |sign| = 1) (hR : 0 < R) (hh : 0 < sign * h)
    (hu : u ≠ sign) (huh : u ≠ h) (hu0 : u ≠ 0) :
    relaxationFiniteDeformationIntegral (fun z => analyticContourCore v s x t y z u) sign R h =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  simp_rw [analyticContourCore_eq_numerator_div]
  rw [relaxationFiniteDeformationIntegral_crossing
    (analyticContourNumerator_differentiableOn_halfplane v s x t y u sign) hsign hR hh hu huh,
    analyticContourNumerator_at_crossing v s x t y hu0]


/-- The two actual vertical joining edges, with the source orientations. -/
def relaxationContourJoins (f : ℂ → ℂ) (sign R h : ℝ) : ℂ :=
  finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 3)
    (relaxationHorizontalEndpoint h R 1) -
  finiteContourSegmentIntegral f (finiteContourGraphVertex sign R 0)
    (relaxationHorizontalEndpoint h R (-1))

theorem relaxationHorizontalSegmentIntegral_eq_interval (f : ℂ → ℂ) (h R : ℝ) :
    finiteContourSegmentIntegral f (relaxationHorizontalEndpoint h R (-1))
      (relaxationHorizontalEndpoint h R 1) =
      ∫ x in (-R)..R, f ((x : ℂ) + Complex.I * (h : ℂ)) := by
  have he (side : ℝ) : relaxationHorizontalEndpoint h R side =
      Complex.I * (h : ℂ) + ((side * R : ℝ) : ℂ) * (1 : ℂ) := by
    simp only [relaxationHorizontalEndpoint]
    ring
  rw [he, he]
  simp only [neg_one_mul, one_mul]
  rw [finiteContourSegmentIntegral_affine]
  simp only [mul_one, one_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [add_comm]

/-- Checked limit passage from the finite capped identity. The only
remaining analytic input is the vanishing of the two stated joins;
old and new line integrals have their literal absolute integrability
hypotheses. -/
theorem relaxation_unbounded_deformation_of_joins
    {F : ℂ → ℂ} {sign h u : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < sign * z.im})
    (hsign : |sign| = 1) (hh : 0 < sign * h) (hu : u ≠ sign) (huh : u ≠ h)
    (hOld : Integrable (fun x : ℝ => F (contourPoint sign x) /
      (Complex.I * (u : ℂ) - contourPoint sign x) * contourTangent sign x))
    (hNew : Integrable (fun x : ℝ => F ((x : ℂ) + Complex.I * (h : ℂ)) /
      (Complex.I * (u : ℂ) - ((x : ℂ) + Complex.I * (h : ℂ)))))
    (hJoin : Tendsto (fun R : ℝ => relaxationContourJoins
      (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R h) atTop (𝓝 0)) :
    (∫ x : ℝ, F (contourPoint sign x) /
      (Complex.I * (u : ℂ) - contourPoint sign x) * contourTangent sign x) -
    (∫ x : ℝ, F ((x : ℂ) + Complex.I * (h : ℂ)) /
      (Complex.I * (u : ℂ) - ((x : ℂ) + Complex.I * (h : ℂ)))) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  have hOldLim := tendsto_finiteContourGraphIntegral (f := fun z => F z / (Complex.I * (u : ℂ) - z)) sign hOld
  have hNewLim := tendsto_centered_intervalIntegral hNew
  have hLim := (hOldLim.sub hNewLim).add hJoin
  have hEq : (fun R : ℝ =>
      finiteContourGraphIntegral (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R -
        (∫ x in (-R)..R, F ((x : ℂ) + Complex.I * (h : ℂ)) /
          (Complex.I * (u : ℂ) - ((x : ℂ) + Complex.I * (h : ℂ)))) +
      relaxationContourJoins (fun z => F z / (Complex.I * (u : ℂ) - z)) sign R h) =ᶠ[atTop]
      (fun _ => -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * F (Complex.I * (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have he := relaxationFiniteDeformationIntegral_crossing hF hsign hR hh hu huh
    rw [relaxationFiniteDeformationIntegral, relaxationHorizontalSegmentIntegral_eq_interval] at he
    dsimp only [relaxationContourJoins]
    linear_combination he
  have hConst := tendsto_const_nhds.congr' hEq.symm
  simpa only [add_zero] using tendsto_nhds_unique hLim hConst

/-- The corresponding exact unbounded identity for the actual source
amplitude, retaining the explicit joining-edge limit. -/
theorem relaxation_analyticContourCore_deformation_of_joins {b : ℝ}
    (v : ExtendedInitial b) (s x t y : ℝ) {sign h u : ℝ}
    (hsign : |sign| = 1) (hh : 0 < sign * h)
    (hu : u ≠ sign) (huh : u ≠ h) (hu0 : u ≠ 0)
    (hOld : Integrable (fun x' : ℝ =>
      analyticContourCore v s x t y (contourPoint sign x') u * contourTangent sign x'))
    (hNew : Integrable (fun x' : ℝ =>
      analyticContourCore v s x t y ((x' : ℂ) + Complex.I * (h : ℂ)) u))
    (hJoin : Tendsto (fun R : ℝ => relaxationContourJoins
      (fun z => analyticContourCore v s x t y z u) sign R h) atTop (𝓝 0)) :
    (∫ x' : ℝ, analyticContourCore v s x t y (contourPoint sign x') u * contourTangent sign x') -
      (∫ x' : ℝ, analyticContourCore v s x t y ((x' : ℂ) + Complex.I * (h : ℂ)) u) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ)) *
        ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)) := by
  simp_rw [analyticContourCore_eq_numerator_div] at hOld hNew hJoin ⊢
  rw [relaxation_unbounded_deformation_of_joins
    (analyticContourNumerator_differentiableOn_halfplane v s x t y u sign)
    hsign hh hu huh hOld hNew hJoin,
    analyticContourNumerator_at_crossing v s x t y hu0]


/-- The difference of the two winding step functions integrates to the
oriented interval between the old and new crossing heights. -/
theorem integral_winding_step_difference (f : ℝ → ℂ) (a b : ℝ) :
    (∫ u : ℝ, f u * ((if a < u then (1 : ℂ) else 0) -
      (if b < u then (1 : ℂ) else 0))) = ∫ u in a..b, f u := by
  by_cases hab : a ≤ b
  · have he : (fun u : ℝ => f u * ((if a < u then (1 : ℂ) else 0) -
        (if b < u then (1 : ℂ) else 0))) = (Ioc a b).indicator f := by
      funext u
      by_cases hau : a < u <;> by_cases hbu : b < u <;>
        simp [hau, hbu, indicator, Set.mem_Ioc] <;> linarith
    rw [he, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]
  · have hba : b ≤ a := (le_of_not_ge hab)
    have he : (fun u : ℝ => f u * ((if a < u then (1 : ℂ) else 0) -
        (if b < u then (1 : ℂ) else 0))) = fun u => -(Ioc b a).indicator f u := by
      funext u
      by_cases hau : a < u <;> by_cases hbu : b < u <;>
        simp [hau, hbu, indicator, Set.mem_Ioc] <;> linarith
    rw [he, integral_neg, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hba, intervalIntegral.integral_symm, neg_neg]

/-- The actual horizontal double integral, in physical coordinates.
It uses the same joint Lebesgue convention as `contourIntegral`. -/
def horizontalContourIntegral {b : ℝ} (v : ExtendedInitial b)
    (s x t y h : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, analyticContourCore v s x t y ((p.1 : ℂ) + Complex.I * (h : ℂ)) p.2

/-- Exact deformation of one branch after absolute joint integrability
has justified Fubini. Only the explicit joining-edge limit is retained
as an analytic premise. -/
theorem contourIntegral_sub_horizontal_of_joins {b : ℝ}
    (v : ExtendedInitial b) (s x t y : ℝ) {sign h : ℝ}
    (hsign : |sign| = 1) (hh : 0 < sign * h)
    (hOld : Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2))
    (hNew : Integrable (fun p : ℝ × ℝ =>
      analyticContourCore v s x t y ((p.1 : ℂ) + Complex.I * (h : ℂ)) p.2))
    (hJoin : ∀ᵐ u : ℝ, Tendsto (fun R : ℝ => relaxationContourJoins
      (fun z => analyticContourCore v s x t y z u) sign R h) atTop (𝓝 0)) :
    contourIntegral v s x t y sign - horizontalContourIntegral v s x t y h =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ∫ u in sign..h, heat s (x : ℂ) (Complex.I * (u : ℂ)) *
          heat t (-Complex.I * (y : ℂ)) (u : ℂ) := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hOld hNew
  rw [contourIntegral_eq_integral_contourIntegrand, horizontalContourIntegral,
    Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hOld, integral_prod_symm _ hNew,
    ← integral_sub hOld.integral_prod_right hNew.integral_prod_right]
  have he : (fun u : ℝ =>
      (∫ x' : ℝ, contourIntegrand v s x t y sign x' u) -
      (∫ x' : ℝ, analyticContourCore v s x t y ((x' : ℂ) + Complex.I * (h : ℂ)) u)) =ᵐ[volume]
      (fun u => -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        ((heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ)) *
          ((if sign < u then (1 : ℂ) else 0) - (if h < u then (1 : ℂ) else 0)))) := by
    filter_upwards [hOld.prod_left_ae, hNew.prod_left_ae, hJoin,
      Measure.ae_ne volume sign, Measure.ae_ne volume h, Measure.ae_ne volume (0 : ℝ)] with
        u hO hN hJ hu huh hu0
    have hi := relaxation_analyticContourCore_deformation_of_joins v s x t y hsign hh hu huh hu0 hO hN hJ
    dsimp only [contourIntegrand]
    linear_combination hi
  rw [integral_congr_ae he, integral_const_mul, integral_winding_step_difference]

/-- The heat residue on the two crossed intervals, in the physical
source coordinates. -/
def physicalCrossedResidue (H s x t y : ℝ) : ℂ :=
  (∫ u in (-H)..(-1 : ℝ), heat s (x : ℂ) (Complex.I * (u : ℂ)) *
    heat t (-Complex.I * (y : ℂ)) (u : ℂ)) +
  (∫ u in (1 : ℝ)..H, heat s (x : ℂ) (Complex.I * (u : ℂ)) *
    heat t (-Complex.I * (y : ℂ)) (u : ℂ))

/-- Old equals new plus the positive crossed residue. The source
lower-minus-upper orientation is part of the conclusion. -/
theorem contourIntegral_difference_deformation_of_joins {b : ℝ}
    (v : ExtendedInitial b) (s x t y : ℝ) {H : ℝ} (hH : 0 < H)
    (hOld : ∀ sign ∈ ({-1, 1} : Finset ℝ),
      Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2))
    (hNew : ∀ sign ∈ ({-1, 1} : Finset ℝ),
      Integrable (fun p : ℝ × ℝ =>
        analyticContourCore v s x t y ((p.1 : ℂ) + Complex.I * ((sign * H : ℝ) : ℂ)) p.2))
    (hJoin : ∀ sign ∈ ({-1, 1} : Finset ℝ), ∀ᵐ u : ℝ,
      Tendsto (fun R : ℝ => relaxationContourJoins
        (fun z => analyticContourCore v s x t y z u) sign R (sign * H)) atTop (𝓝 0)) :
    contourIntegral v s x t y (-1) - contourIntegral v s x t y 1 =
      horizontalContourIntegral v s x t y (-H) - horizontalContourIntegral v s x t y H +
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * physicalCrossedResidue H s x t y := by
  have hm := contourIntegral_sub_horizontal_of_joins v s x t y (sign := -1) (h := -H)
    (by norm_num) (by simpa using hH) (hOld (-1) (by simp))
    (by simpa using hNew (-1) (by simp)) (by simpa using hJoin (-1) (by simp))
  have hp := contourIntegral_sub_horizontal_of_joins v s x t y (sign := 1) (h := H)
    (by norm_num) (by simpa using hH) (hOld 1 (by simp))
    (by simpa using hNew 1 (by simp)) (by simpa using hJoin 1 (by simp))
  rw [intervalIntegral.integral_symm (-H) (-1)] at hm
  unfold physicalCrossedResidue
  linear_combination hm - hp

end InfiniteDyson
