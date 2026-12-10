module

public import InfiniteDyson.ContourKernelConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! First spatial derivatives in Proposition 3.8 of Assiotis–Li,
arXiv:2609.26386v1, §3.2. All differentiation is with respect to real external
spatial variables, and all contour integrations remain joint Lebesgue integrals. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- Constant for absorbing the quadratic polynomial in the ray majorant. -/
def contourPolynomialConstant (c : ℝ) : ℝ := 3 * (1 + 2 / c)

theorem one_le_contourPolynomialConstant {c : ℝ} (hc : 0 < c) :
    1 ≤ contourPolynomialConstant c := by
  unfold contourPolynomialConstant
  have : 0 ≤ 2 / c := by positivity
  linarith

/-- The source polynomial can be absorbed using half of the Gaussian decay. -/
theorem contour_polynomial_le_exp {c r n : ℝ} (hc : 0 < c) (_hn : 0 ≤ n) :
    (1 + |r| + n) ^ 2 ≤
      contourPolynomialConstant c * Real.exp ((c / 2) * (r ^ 2 + n ^ 2)) := by
  have hp : (1 + |r| + n) ^ 2 ≤ 3 * (1 + r ^ 2 + n ^ 2) := by
    nlinarith [sq_abs r, sq_nonneg (|r| - 1), sq_nonneg (n - 1), sq_nonneg (|r| - n)]
  have htwo : (2 / c) * (c / 2) = (1 : ℝ) := by field_simp
  have hbase : 1 + r ^ 2 + n ^ 2 ≤
      (1 + 2 / c) * (1 + (c / 2) * (r ^ 2 + n ^ 2)) := by
    have hprod : (1 + 2 / c) * (1 + (c / 2) * (r ^ 2 + n ^ 2)) =
        1 + 2 / c + (c / 2) * (r ^ 2 + n ^ 2) + r ^ 2 + n ^ 2 := by
      calc
        _ = 1 + 2 / c + (c / 2) * (r ^ 2 + n ^ 2) +
            ((2 / c) * (c / 2)) * (r ^ 2 + n ^ 2) := by ring
        _ = _ := by rw [htwo]; ring
    rw [hprod]
    have : 0 ≤ (c / 2) * (r ^ 2 + n ^ 2) := by positivity
    have : 0 ≤ 2 / c := by positivity
    linarith
  calc
    _ ≤ 3 * (1 + r ^ 2 + n ^ 2) := hp
    _ ≤ 3 * ((1 + 2 / c) * (1 + (c / 2) * (r ^ 2 + n ^ 2))) := by gcongr
    _ ≤ 3 * ((1 + 2 / c) * Real.exp ((c / 2) * (r ^ 2 + n ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [add_comm] using Real.add_one_le_exp ((c / 2) * (r ^ 2 + n ^ 2))
    _ = _ := by unfold contourPolynomialConstant; ring

/-- A globally integrable envelope for the first spatial derivatives. -/
def contourSpatialEnvelope (c C sign : ℝ) (p : ℝ × ℝ) : ℝ :=
  contourRayEnvelope (c / 2) (C * contourPolynomialConstant c) p +
    (Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ univ).indicator
      (fun p => C * horizontalCrossingMajorant c sign p) p

theorem integrable_contourSpatialEnvelope {c : ℝ} (hc : 0 < c) (C sign : ℝ) :
    Integrable (contourSpatialEnvelope c C sign) := by
  apply (integrable_contourRayEnvelope (by positivity : 0 < c / 2) _).add
  apply (integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).2
  exact (integrableOn_horizontalCrossingMajorant hc sign (Real.sqrt 3)).const_mul C

/-- Absorption of the polynomial ray envelope leaves an integrable Gaussian product. -/
theorem contour_spatial_ray_le_envelope {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (sign : ℝ) (p : ℝ × ℝ) :
    C * (1 + |p.2| + ‖contourPoint sign p.1‖) ^ 2 *
      Real.exp (-c * p.2 ^ 2 - c * ‖contourPoint sign p.1‖ ^ 2 + C * ‖contourPoint sign p.1‖) ≤
    contourRayEnvelope (c / 2) (C * contourPolynomialConstant c) p := by
  have hK := one_le_contourPolynomialConstant hc
  have hCK : C ≤ C * contourPolynomialConstant c := by nlinarith
  have hpoly := contour_polynomial_le_exp (r := p.2) hc (norm_nonneg (contourPoint sign p.1))
  calc
    _ ≤ C * (contourPolynomialConstant c *
          Real.exp ((c / 2) * (p.2 ^ 2 + ‖contourPoint sign p.1‖ ^ 2))) *
        Real.exp (-c * p.2 ^ 2 - c * ‖contourPoint sign p.1‖ ^ 2 + C * ‖contourPoint sign p.1‖) := by
      gcongr
    _ = (C * contourPolynomialConstant c) *
        Real.exp (-(c / 2) * p.2 ^ 2 - (c / 2) * ‖contourPoint sign p.1‖ ^ 2 +
          C * ‖contourPoint sign p.1‖) := by
      have he : -(c / 2) * p.2 ^ 2 - (c / 2) * ‖contourPoint sign p.1‖ ^ 2 +
          C * ‖contourPoint sign p.1‖ =
          (c / 2) * (p.2 ^ 2 + ‖contourPoint sign p.1‖ ^ 2) +
            (-c * p.2 ^ 2 - c * ‖contourPoint sign p.1‖ ^ 2 + C * ‖contourPoint sign p.1‖) := by ring
      rw [he, Real.exp_add ((c / 2) * (p.2 ^ 2 + ‖contourPoint sign p.1‖ ^ 2))
        (-c * p.2 ^ 2 - c * ‖contourPoint sign p.1‖ ^ 2 + C * ‖contourPoint sign p.1‖)]
      ring
    _ ≤ (C * contourPolynomialConstant c) *
        Real.exp (-(c / 2) * p.2 ^ 2 - (c / 2) * ‖contourPoint sign p.1‖ ^ 2 +
          (C * contourPolynomialConstant c) * ‖contourPoint sign p.1‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (contourPoint sign p.1)])
    _ ≤ _ := contour_ray_bound_le_envelope (by positivity) (by positivity) sign p

/-- The quantitative derivative bounds imply one common jointly integrable envelope. -/
theorem contourSpatialGaussianBound_le_envelope {b a T L c C : ℝ}
    {v : ExtendedInitial b} (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourSpatialGaussianBound v a T L c C) (D : ContourSpatialOperator)
    {sign : ℝ} (hsign : |sign| = 1) (p : ℝ × ℝ)
    {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ contourParameterBox a T L) :
    ‖contourSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2 sign p.1 p.2‖ ≤
      contourSpatialEnvelope c C sign p := by
  have hbase := hv D e.1.1 he.1.1 e.2.1 he.2.1
    e.1.2 (abs_le.mpr he.1.2) e.2.2 (abs_le.mpr he.2.2) sign hsign p.1 p.2
  by_cases hp : |p.1| ≤ Real.sqrt 3
  · have hmem : p ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ (univ : Set ℝ) :=
      ⟨abs_le.mp hp, mem_univ _⟩
    calc
      _ ≤ C * horizontalCrossingMajorant c sign p := by
        convert hbase.2 hp using 1
        unfold horizontalCrossingMajorant crossingGaussianWeight crossingSingularity
        ring
      _ ≤ _ := by
        unfold contourSpatialEnvelope
        rw [indicator_of_mem hmem]
        exact le_add_of_nonneg_left (contourRayEnvelope_nonneg (by
          exact mul_nonneg hC (le_trans zero_le_one (one_le_contourPolynomialConstant hc))) p)
  · have hray := (hbase.1 (le_of_not_ge hp)).trans (contour_spatial_ray_le_envelope hc hC sign p)
    have hnot : p ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ (univ : Set ℝ) := by
      intro hm
      exact hp (abs_le.mpr hm.1)
    simpa only [contourSpatialEnvelope, indicator_of_notMem hnot, add_zero] using hray

@[fun_prop] theorem measurable_contourSpatialDerivative {b : ℝ} (v : ExtendedInitial b)
    (D : ContourSpatialOperator) (s x t y sign : ℝ) :
    Measurable (fun p : ℝ × ℝ => contourSpatialDerivative D v s x t y sign p.1 p.2) := by
  have hm := measurable_contourIntegrand v s x t y sign
  cases D <;> simp only [contourSpatialDerivative_identity,
    contourSpatialDerivative_first, contourSpatialDerivative_second] <;> fun_prop

/-- The continuous external multiplier for either spatial derivative. -/
def contourSpatialHeatMultiplier (D : ContourSpatialOperator) (z : ℂ) (u : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  match D with
  | .identity => contourHeatMultiplier z u p
  | .first => (-((p.1.2 : ℂ) - z) / (p.1.1 : ℂ)) * contourHeatMultiplier z u p
  | .second => (((p.2.2 : ℂ) - Complex.I * (u : ℂ)) / (p.2.1 : ℂ)) * contourHeatMultiplier z u p

theorem continuousOn_contourSpatialHeatMultiplier {a T L : ℝ} (ha : 0 < a)
    (D : ContourSpatialOperator) (z : ℂ) (u : ℝ) :
    ContinuousOn (contourSpatialHeatMultiplier D z u) (contourParameterBox a T L) := by
  have hm := continuousOn_contourHeatMultiplier (T := T) (L := L) ha z u
  cases D
  · exact hm
  · apply ContinuousOn.mul _ hm
    intro p hp
    have hs : 0 < p.1.1 := ha.trans_le hp.1.1.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hs.ne')
  · apply ContinuousOn.mul _ hm
    intro p hp
    have ht : 0 < p.2.1 := ha.trans_le hp.2.1.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact Complex.ofReal_ne_zero.mpr ht.ne')

/-- Fixed integration points have uniform derivative convergence in the external box. -/
theorem tendstoUniformlyOn_contourSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L sign : ℝ} (ha : 0 < a) (hsign : |sign| = 1) (q r : ℝ) :
    TendstoUniformlyOn
      (fun n (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
        contourSpatialDerivative D (u n) p.1.1 p.1.2 p.2.1 p.2.2 sign q r)
      (fun p => contourSpatialDerivative D v p.1.1 p.1.2 p.2.1 p.2.2 sign q r)
      atTop (contourParameterBox a T L) := by
  have hz : v.canonical (contourPoint sign q) ≠ 0 := by
    apply v.canonical_ne_zero_of_im_ne_zero
    intro hi
    have hnorm := one_le_abs_im_contourPoint hsign q
    rw [hi, abs_zero] at hnorm
    linarith
  have hc := (tendsto_canonical_quotient hb h (Complex.I * (r : ℂ))
    (contourPoint sign q) hz).mul_const (contourTangent sign q)
  have hu := tendstoUniformlyOn_continuous_mul_scalar (isCompact_contourParameterBox a T L)
    (continuousOn_contourSpatialHeatMultiplier ha D (contourPoint sign q) r) hc
  cases D <;> simpa only [contourSpatialDerivative_identity, contourSpatialDerivative_first,
    contourSpatialDerivative_second, contourSpatialHeatMultiplier, contourIntegrand,
    analyticContourCore, contourHeatMultiplier, mul_assoc] using hu

/-- The joint integral of the selected spatial derivative of the amplitude. -/
def contourSpatialIntegral {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y sign : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, contourSpatialDerivative D v s x t y sign p.1 p.2

/-- Uniform convergence after joint integration, including either first derivative. -/
theorem tendstoUniformlyOn_contourSpatialIntegral {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L sign : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    (hL : 0 ≤ L) (hsign : |sign| = 1) :
    TendstoUniformlyOn
      (fun n e => contourSpatialIntegral D (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (fun e => contourSpatialIntegral D v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      atTop (contourParameterBox a T L) := by
  obtain ⟨c, hc, C, hC, N, hu, hv⟩ := contourSpatialDerivative_gaussian_bounds hb h ha haT hT hL
  unfold contourSpatialIntegral
  apply tendstoUniformlyOn_integral_of_dominated_convergence
  · exact Eventually.of_forall fun n e _ =>
      (measurable_contourSpatialDerivative (u n) D e.1.1 e.1.2 e.2.1 e.2.2 sign).aestronglyMeasurable
  · intro e _
    exact (measurable_contourSpatialDerivative v D e.1.1 e.1.2 e.2.1 e.2.2 sign).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact Eventually.of_forall fun p e he =>
      contourSpatialGaussianBound_le_envelope hc hC.le (hu n hn) D hsign p he
  · exact Eventually.of_forall fun p e he =>
      contourSpatialGaussianBound_le_envelope hc hC.le hv D hsign p he
  · exact integrable_contourSpatialEnvelope hc C sign
  · exact Eventually.of_forall fun p =>
      tendstoUniformlyOn_contourSpatialDerivative hb h D ha hsign p.1 p.2

/-- A parameter box with strict spatial inclusion supports differentiation under
the joint contour integral. This is the dominated-derivative step for ∂x. -/
theorem hasDerivAt_contourIntegral_x_of_bound {b a T L c C s x t y sign : ℝ}
    (v : ExtendedInitial b) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourSpatialGaussianBound v a T L c C)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T)
    (hx : |x| < L) (hy : |y| ≤ L) (hsign : |sign| = 1) :
    HasDerivAt (fun r : ℝ => contourIntegral v s r t y sign)
      (contourSpatialIntegral .first v s x t y sign) x := by
  have hi : Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2) := by
    apply (integrable_contourSpatialEnvelope hc C sign).mono'
      (measurable_contourIntegrand v s x t y sign).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa only [contourSpatialDerivative_identity] using
        contourSpatialGaussianBound_le_envelope hc hC hv .identity hsign p
          (e := ((s, x), (t, y))) ⟨⟨hs, abs_le.mp hx.le⟩, ⟨ht, abs_le.mp hy⟩⟩
  have hn : Ioo (-L) L ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (p : ℝ × ℝ) => contourIntegrand v s r t y sign p.1 p.2)
    (F' := fun r p => contourSpatialDerivative .first v s r t y sign p.1 p.2) hn
    (Eventually.of_forall fun r => (measurable_contourIntegrand v s r t y sign).aestronglyMeasurable)
    hi (measurable_contourSpatialDerivative v .first s x t y sign).aestronglyMeasurable
    (Eventually.of_forall fun p r hr =>
      contourSpatialGaussianBound_le_envelope hc hC hv .first hsign p
        (e := ((s, r), (t, y))) ⟨⟨hs, ⟨hr.1.le, hr.2.le⟩⟩, ⟨ht, abs_le.mp hy⟩⟩)
    (integrable_contourSpatialEnvelope hc C sign)
    (Eventually.of_forall fun p r _ => by
      simpa only [contourSpatialDerivative_first] using
        hasDerivAt_contourIntegrand_x v s r t y sign p.1 p.2)
  simpa only [contourIntegral_eq_integral_contourIntegrand, contourSpatialIntegral] using hd.2

/-- The dominated-derivative step for ∂y. -/
theorem hasDerivAt_contourIntegral_y_of_bound {b a T L c C s x t y sign : ℝ}
    (v : ExtendedInitial b) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourSpatialGaussianBound v a T L c C)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T)
    (hx : |x| ≤ L) (hy : |y| < L) (hsign : |sign| = 1) :
    HasDerivAt (fun r : ℝ => contourIntegral v s x t r sign)
      (contourSpatialIntegral .second v s x t y sign) y := by
  have hi : Integrable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2) := by
    apply (integrable_contourSpatialEnvelope hc C sign).mono'
      (measurable_contourIntegrand v s x t y sign).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa only [contourSpatialDerivative_identity] using
        contourSpatialGaussianBound_le_envelope hc hC hv .identity hsign p
          (e := ((s, x), (t, y))) ⟨⟨hs, abs_le.mp hx⟩, ⟨ht, abs_le.mp hy.le⟩⟩
  have hn : Ioo (-L) L ∈ 𝓝 y := Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (p : ℝ × ℝ) => contourIntegrand v s x t r sign p.1 p.2)
    (F' := fun r p => contourSpatialDerivative .second v s x t r sign p.1 p.2) hn
    (Eventually.of_forall fun r => (measurable_contourIntegrand v s x t r sign).aestronglyMeasurable)
    hi (measurable_contourSpatialDerivative v .second s x t y sign).aestronglyMeasurable
    (Eventually.of_forall fun p r hr =>
      contourSpatialGaussianBound_le_envelope hc hC hv .second hsign p
        (e := ((s, x), (t, r))) ⟨⟨hs, abs_le.mp hx⟩, ⟨ht, ⟨hr.1.le, hr.2.le⟩⟩⟩)
    (integrable_contourSpatialEnvelope hc C sign)
    (Eventually.of_forall fun p r _ => by
      simpa only [contourSpatialDerivative_second] using
        hasDerivAt_contourIntegrand_y v s x t r sign p.1 p.2)
  simpa only [contourIntegral_eq_integral_contourIntegrand, contourSpatialIntegral] using hd.2

/-- A compact-interval differentiation lemma for a jointly continuous integrand
and its jointly continuous first derivative. -/
theorem hasDerivAt_intervalIntegral_of_continuous
    {F F' : ℝ → ℝ → ℂ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hdiff : ∀ x u, HasDerivAt (fun r => F r u) (F' x u) x) (x : ℝ) :
    HasDerivAt (fun r => ∫ u in (-1 : ℝ)..1, F r u)
      (∫ u in (-1 : ℝ)..1, F' x u) x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'.continuousOn (s := Icc (x - 1) (x + 1) ×ˢ Icc (-1) 1))
  have hm (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hm' (r : ℝ) : Continuous (F' r) := hF'.comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (F x) (Ioc (-1) 1) :=
    ((hm x).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : Ioo (x - 1) (x + 1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (F := F) (F' := F') hn
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    hi (hm' x).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu r hr
      exact hC (r, u) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hu.1.le, hu.2⟩⟩)
    (integrableOn_const (C := C) measure_Ioc_lt_top.ne)
    (Eventually.of_forall fun u r _ => hdiff r u)
  simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hh.2

/-- The integrand of the finite residue correction. -/
def residueIntegrand (s x t y u : ℝ) : ℂ :=
  heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ)

def residueIntegrandFirst (s x t y u : ℝ) : ℂ :=
  (-((x : ℂ) - Complex.I * (u : ℂ)) / (s : ℂ)) * residueIntegrand s x t y u

def residueIntegrandSecond (s x t y u : ℝ) : ℂ :=
  (((y : ℂ) - Complex.I * (u : ℂ)) / (t : ℂ)) * residueIntegrand s x t y u

theorem hasDerivAt_residueCorrection_x (s x t y : ℝ) :
    HasDerivAt (fun r : ℝ => residueCorrection s r t y)
      (∫ u in (-1 : ℝ)..1, residueIntegrandFirst s x t y u) x := by
  unfold residueCorrection
  apply hasDerivAt_intervalIntegral_of_continuous
    (F := fun r u => residueIntegrand s r t y u)
    (F' := fun r u => residueIntegrandFirst s r t y u)
  · dsimp only [residueIntegrand, heat]
    fun_prop
  · dsimp only [residueIntegrandFirst, residueIntegrand, heat]
    fun_prop
  · intro r u
    have hh := (hasDerivAt_heat_first_real s r (Complex.I * (u : ℂ))).mul_const
      (heat t (-Complex.I * (y : ℂ)) (u : ℂ))
    convert hh using 1 <;> simp only [residueIntegrandFirst, residueIntegrand]
    ring

theorem hasDerivAt_residueCorrection_y (s x t y : ℝ) :
    HasDerivAt (fun r : ℝ => residueCorrection s x t r)
      (∫ u in (-1 : ℝ)..1, residueIntegrandSecond s x t y u) y := by
  unfold residueCorrection
  apply hasDerivAt_intervalIntegral_of_continuous
    (F := fun r u => residueIntegrand s x t r u)
    (F' := fun r u => residueIntegrandSecond s x t r u)
  · dsimp only [residueIntegrand, heat]
    fun_prop
  · dsimp only [residueIntegrandSecond, residueIntegrand, heat]
    fun_prop
  · intro r u
    have hh := (hasDerivAt_heat_inner_real t r u).const_mul
      (heat s (x : ℂ) (Complex.I * (u : ℂ)))
    convert hh using 1 <;> simp only [residueIntegrandSecond, residueIntegrand]
    ring

 
theorem ExtendedInitial.converges_const {b : ℝ} (v : ExtendedInitial b) :
    ExtendedInitial.Converges (fun _ : ℕ => v) v :=
  ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
    fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
    Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), tendsto_const_nhds, tendsto_const_nhds⟩

/-- A bounded positive-time box can contain any two admissible times. -/
theorem exists_contourTimeBox {b : ℝ} (v : ExtendedInitial b) {s t : ℝ}
    (hs : s ∈ v.times) (ht : t ∈ v.times) :
    ∃ a T : ℝ, 0 < a ∧ a < T ∧ T ∈ v.times ∧ s ∈ Icc a T ∧ t ∈ Icc a T := by
  let a := min s t / 2
  let T := max s t
  have hmin : 0 < min s t := lt_min hs.1 ht.1
  have ha : 0 < a := by dsimp only [a]; positivity
  have haT : a < T := by
    dsimp only [a, T]
    have : min s t ≤ max s t := min_le_max
    linarith
  have hT : T ∈ v.times := by
    rcases le_total s t with hst | hts
    · simpa only [T, max_eq_right hst] using ht
    · simpa only [T, max_eq_left hts] using hs
  have has : a ≤ s := by dsimp only [a]; have := min_le_left s t; linarith
  have hat : a ≤ t := by dsimp only [a]; have := min_le_right s t; linarith
  exact ⟨a, T, ha, haT, hT, ⟨has, le_max_left s t⟩, ⟨hat, le_max_right s t⟩⟩

/-- Differentiation under the joint contour integral at any admissible pair of times. -/
theorem hasDerivAt_contourIntegral_x {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t sign : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (hsign : |sign| = 1) (x y : ℝ) :
    HasDerivAt (fun r : ℝ => contourIntegral v s r t y sign)
      (contourSpatialIntegral .first v s x t y sign) x := by
  obtain ⟨a, T, ha, haT, hT, hsT, htT⟩ := exists_contourTimeBox v hs ht
  let L := |x| + |y| + 1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨c, hc, C, hC, _, _, hv⟩ :=
    contourSpatialDerivative_gaussian_bounds hb v.converges_const ha haT hT hL
  apply hasDerivAt_contourIntegral_x_of_bound v hc hC.le hv hsT htT _ _ hsign
  · dsimp only [L]; linarith [abs_nonneg y]
  · dsimp only [L]; linarith [abs_nonneg x]

/-- Differentiation under the joint contour integral for the second spatial variable. -/
theorem hasDerivAt_contourIntegral_y {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t sign : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (hsign : |sign| = 1) (x y : ℝ) :
    HasDerivAt (fun r : ℝ => contourIntegral v s x t r sign)
      (contourSpatialIntegral .second v s x t y sign) y := by
  obtain ⟨a, T, ha, haT, hT, hsT, htT⟩ := exists_contourTimeBox v hs ht
  let L := |x| + |y| + 1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨c, hc, C, hC, _, _, hv⟩ :=
    contourSpatialDerivative_gaussian_bounds hb v.converges_const ha haT hT hL
  apply hasDerivAt_contourIntegral_y_of_bound v hc hC.le hv hsT htT _ _ hsign
  · dsimp only [L]; linarith [abs_nonneg y]
  · dsimp only [L]; linarith [abs_nonneg x]

/-- The selected actual derivative of the contour integral. -/
def contourIntegralSpatialDerivative {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y sign : ℝ) : ℂ :=
  match D with
  | .identity => contourIntegral v s x t y sign
  | .first => deriv (fun r : ℝ => contourIntegral v s r t y sign) x
  | .second => deriv (fun r : ℝ => contourIntegral v s x t r sign) y

theorem contourIntegralSpatialDerivative_eq_of_bound {b a T L c C s x t y sign : ℝ}
    (v : ExtendedInitial b) (D : ContourSpatialOperator) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourSpatialGaussianBound v a T L c C)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T)
    (hx : |x| < L) (hy : |y| < L) (hsign : |sign| = 1) :
    contourIntegralSpatialDerivative D v s x t y sign = contourSpatialIntegral D v s x t y sign := by
  cases D
  · rfl
  · exact (hasDerivAt_contourIntegral_x_of_bound v hc hC hv hs ht hx hy.le hsign).deriv
  · exact (hasDerivAt_contourIntegral_y_of_bound v hc hC hv hs ht hx.le hy hsign).deriv

/-- Proposition 3.8 for the actual first spatial derivatives of each contour integral. -/
theorem tendstoUniformlyOn_contourIntegralSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L sign : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    (hL : 0 ≤ L) (hsign : |sign| = 1) :
    TendstoUniformlyOn
      (fun n e => contourIntegralSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (fun e => contourIntegralSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      atTop (contourParameterBox a T L) := by
  obtain ⟨c, hc, C, hC, N, hu, hv⟩ :=
    contourSpatialDerivative_gaussian_bounds hb h ha haT hT (show 0 ≤ L + 1 by linarith)
  have hconv := tendstoUniformlyOn_contourSpatialIntegral hb h D ha haT hT hL hsign
  have hnu : ∀ᶠ n in atTop,
      EqOn (fun e => contourSpatialIntegral D (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
        (fun e => contourIntegralSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
        (contourParameterBox a T L) := by
    filter_upwards [eventually_ge_atTop N] with n hn e he
    exact (contourIntegralSpatialDerivative_eq_of_bound (u n) D hc hC.le (hu n hn)
      he.1.1 he.2.1 (by linarith [(abs_le.mpr he.1.2)])
      (by linarith [(abs_le.mpr he.2.2)]) hsign).symm
  have hvEq : EqOn
      (fun e => contourSpatialIntegral D v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (fun e => contourIntegralSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (contourParameterBox a T L) := by
    intro e he
    exact (contourIntegralSpatialDerivative_eq_of_bound v D hc hC.le hv
      he.1.1 he.2.1 (by linarith [(abs_le.mpr he.1.2)])
      (by linarith [(abs_le.mpr he.2.2)]) hsign).symm
  exact (hconv.congr hnu).congr_right hvEq

 
def analyticKernel {b : ℝ} (v : ExtendedInitial b) (s x t y : ℝ) : ℂ :=
  (contourIntegral v s x t y (-1) - contourIntegral v s x t y 1) /
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) + residueCorrection s x t y

/-- The source operators applied to the actual analytic kernel. -/
def analyticKernelSpatialDerivative {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y : ℝ) : ℂ :=
  match D with
  | .identity => analyticKernel v s x t y
  | .first => deriv (fun r : ℝ => analyticKernel v s r t y) x
  | .second => deriv (fun r : ℝ => analyticKernel v s x t r) y

/-- The corresponding residue term after differentiation under its finite integral. -/
def residueSpatialIntegral (D : ContourSpatialOperator) (s x t y : ℝ) : ℂ :=
  match D with
  | .identity => residueCorrection s x t y
  | .first => ∫ u in (-1 : ℝ)..1, residueIntegrandFirst s x t y u
  | .second => ∫ u in (-1 : ℝ)..1, residueIntegrandSecond s x t y u

def analyticKernelSpatialIntegral {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y : ℝ) : ℂ :=
  (contourSpatialIntegral D v s x t y (-1) - contourSpatialIntegral D v s x t y 1) /
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) + residueSpatialIntegral D s x t y

/-- Exact derivative formula for the analytic kernel on a strictly larger spatial box. -/
theorem analyticKernelSpatialDerivative_eq_of_bound {b a T L c C s x t y : ℝ}
    (v : ExtendedInitial b) (D : ContourSpatialOperator) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourSpatialGaussianBound v a T L c C)
    (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) (hx : |x| < L) (hy : |y| < L) :
    analyticKernelSpatialDerivative D v s x t y = analyticKernelSpatialIntegral D v s x t y := by
  cases D
  · rfl
  · exact (((hasDerivAt_contourIntegral_x_of_bound v hc hC hv hs ht hx hy.le
        (by norm_num : |(-1 : ℝ)| = 1)).sub
      (hasDerivAt_contourIntegral_x_of_bound v hc hC hv hs ht hx hy.le
        (by norm_num : |(1 : ℝ)| = 1))).div_const
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) |>.add (hasDerivAt_residueCorrection_x s x t y)).deriv
  · exact (((hasDerivAt_contourIntegral_y_of_bound v hc hC hv hs ht hx.le hy
        (by norm_num : |(-1 : ℝ)| = 1)).sub
      (hasDerivAt_contourIntegral_y_of_bound v hc hC hv hs ht hx.le hy
        (by norm_num : |(1 : ℝ)| = 1))).div_const
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) |>.add (hasDerivAt_residueCorrection_y s x t y)).deriv

/-- Differentiation under all integrals in the analytic kernel, in its first spatial variable. -/
theorem hasDerivAt_analyticKernel_x {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (x y : ℝ) :
    HasDerivAt (fun r : ℝ => analyticKernel v s r t y)
      (analyticKernelSpatialIntegral .first v s x t y) x :=
  (((hasDerivAt_contourIntegral_x hb v hs ht (by norm_num : |(-1 : ℝ)| = 1) x y).sub
    (hasDerivAt_contourIntegral_x hb v hs ht (by norm_num : |(1 : ℝ)| = 1) x y)).div_const
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).add (hasDerivAt_residueCorrection_x s x t y)

/-- Differentiation under all integrals in the analytic kernel, in its second spatial variable. -/
theorem hasDerivAt_analyticKernel_y {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (x y : ℝ) :
    HasDerivAt (fun r : ℝ => analyticKernel v s x t r)
      (analyticKernelSpatialIntegral .second v s x t y) y :=
  (((hasDerivAt_contourIntegral_y hb v hs ht (by norm_num : |(-1 : ℝ)| = 1) x y).sub
    (hasDerivAt_contourIntegral_y hb v hs ht (by norm_num : |(1 : ℝ)| = 1) x y)).div_const
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).add (hasDerivAt_residueCorrection_y s x t y)

/-- The residue correction cancels when comparing derivative integrals. -/
theorem tendstoUniformlyOn_analyticKernelSpatialIntegral {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    TendstoUniformlyOn
      (fun n e => analyticKernelSpatialIntegral D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => analyticKernelSpatialIntegral D v e.1.1 e.1.2 e.2.1 e.2.2)
      atTop (contourParameterBox a T L) := by
  have hm := tendstoUniformlyOn_iff_tendsto_sub.mp
    (tendstoUniformlyOn_contourSpatialIntegral hb h D ha haT hT hL (by norm_num : |(-1 : ℝ)| = 1))
  have hp := tendstoUniformlyOn_iff_tendsto_sub.mp
    (tendstoUniformlyOn_contourSpatialIntegral hb h D ha haT hT hL (by norm_num : |(1 : ℝ)| = 1))
  have hk := (hm.sub hp).div_const (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  simp only [sub_self, zero_div] at hk
  rw [tendstoUniformlyOn_iff_tendsto_sub]
  apply hk.congr'
  exact Eventually.of_forall fun p => by
    dsimp
    unfold analyticKernelSpatialIntegral
    ring

/-- Proposition 3.8 for all three source operators: identity, ∂x, and ∂y,
applied to actual derivatives of the analytic kernel. -/
theorem tendstoUniformlyOn_analyticKernelSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    TendstoUniformlyOn
      (fun n e => analyticKernelSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => analyticKernelSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2)
      atTop (contourParameterBox a T L) := by
  obtain ⟨c, hc, C, hC, N, hu, hv⟩ :=
    contourSpatialDerivative_gaussian_bounds hb h ha haT hT (show 0 ≤ L + 1 by linarith)
  have hconv := tendstoUniformlyOn_analyticKernelSpatialIntegral hb h D ha haT hT hL
  have hnu : ∀ᶠ n in atTop,
      EqOn (fun e => analyticKernelSpatialIntegral D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
        (fun e => analyticKernelSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
        (contourParameterBox a T L) := by
    filter_upwards [eventually_ge_atTop N] with n hn e he
    exact (analyticKernelSpatialDerivative_eq_of_bound (u n) D hc hC.le (hu n hn)
      he.1.1 he.2.1 (by linarith [abs_le.mpr he.1.2])
      (by linarith [abs_le.mpr he.2.2])).symm
  have hvEq : EqOn
      (fun e => analyticKernelSpatialIntegral D v e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => analyticKernelSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2)
      (contourParameterBox a T L) := by
    intro e he
    exact (analyticKernelSpatialDerivative_eq_of_bound v D hc hC.le hv
      he.1.1 he.2.1 (by linarith [abs_le.mpr he.1.2])
      (by linarith [abs_le.mpr he.2.2])).symm
  exact (hconv.congr hnu).congr_right hvEq

/-- Symmetry of the two spatial arguments of the fixed heat factor. -/
theorem heat_swap (s : ℝ) (x z : ℂ) : heat s x z = heat s z x := by
  unfold heat
  rw [show (x - z) ^ 2 = (z - x) ^ 2 by ring]

theorem differentiableAt_backwardHeat_x (s x t y : ℝ) :
    DifferentiableAt ℝ (fun r : ℝ => backwardHeat s r t y) x := by
  by_cases hts : t < s
  · simpa only [backwardHeat, ite_eq_left hts] using
      (hasDerivAt_heat_first_real (s - t) x (y : ℂ)).differentiableAt
  · simp only [backwardHeat, ite_eq_right hts]
    fun_prop

theorem differentiableAt_backwardHeat_y (s x t y : ℝ) :
    DifferentiableAt ℝ (fun r : ℝ => backwardHeat s x t r) y := by
  by_cases hts : t < s
  · simp only [backwardHeat, ite_eq_left hts]
    apply (hasDerivAt_heat_first_real (s - t) y (x : ℂ)).differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => heat_swap (s - t) (x : ℂ) (r : ℂ)
  · simp only [backwardHeat, ite_eq_right hts]
    fun_prop

 
def extendedKernelSpatialDerivative {b : ℝ} (D : ContourSpatialOperator) (v : ExtendedInitial b)
    (s x t y : ℝ) : ℂ :=
  match D with
  | .identity => extendedKernel v s x t y
  | .first => deriv (fun r : ℝ => extendedKernel v s r t y) x
  | .second => deriv (fun r : ℝ => extendedKernel v s x t r) y

def backwardHeatSpatialDerivative (D : ContourSpatialOperator) (s x t y : ℝ) : ℂ :=
  match D with
  | .identity => backwardHeat s x t y
  | .first => deriv (fun r : ℝ => backwardHeat s r t y) x
  | .second => deriv (fun r : ℝ => backwardHeat s x t r) y

/-- The common backward heat term separates from the actual spatial derivative. -/
theorem extendedKernelSpatialDerivative_eq {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b)
    (D : ContourSpatialOperator) {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) (x y : ℝ) :
    extendedKernelSpatialDerivative D v s x t y =
      analyticKernelSpatialDerivative D v s x t y - backwardHeatSpatialDerivative D s x t y := by
  cases D
  · rfl
  · exact deriv_sub (hasDerivAt_analyticKernel_x hb v hs ht x y).differentiableAt
      (differentiableAt_backwardHeat_x s x t y)
  · exact deriv_sub (hasDerivAt_analyticKernel_y hb v hs ht x y).differentiableAt
      (differentiableAt_backwardHeat_y s x t y)

/-- Every smaller positive time lies in the same admissible horizon. -/
theorem ExtendedInitial.mem_times_of_le {b : ℝ} (v : ExtendedInitial b)
    {s T : ℝ} (hT : T ∈ v.times) (hs : 0 < s) (hsT : s ≤ T) : s ∈ v.times :=
  ⟨hs, (mul_le_mul_of_nonneg_left hsT v.gamma2_nonneg).trans_lt hT.2⟩

/-- First spatial derivatives of the full extended kernel converge uniformly on boxes. -/
theorem tendstoUniformlyOn_extendedKernelSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    TendstoUniformlyOn
      (fun n e => extendedKernelSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => extendedKernelSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2)
      atTop (contourParameterBox a T L) := by
  have hc := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_analyticKernelSpatialDerivative hb h D ha haT hT hL)
  have hnu : ∀ᶠ n in atTop, T ∈ (u n).times := by
    have he : ↑({T} : Finset ℝ) ⊆ v.times := by simpa only [Finset.coe_singleton, singleton_subset_iff]
    filter_upwards [h.eventually_times_subset he] with n hn
    exact hn (by simp)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hc ε hε, hnu] with n hn hnT e he
  have hs0 : 0 < e.1.1 := ha.trans_le he.1.1.1
  have ht0 : 0 < e.2.1 := ha.trans_le he.2.1.1
  rw [extendedKernelSpatialDerivative_eq hb v D (v.mem_times_of_le hT hs0 he.1.1.2)
      (v.mem_times_of_le hT ht0 he.2.1.2),
    extendedKernelSpatialDerivative_eq hb (u n) D ((u n).mem_times_of_le hnT hs0 he.1.1.2)
      ((u n).mem_times_of_le hnT ht0 he.2.1.2), dist_sub_right]
  exact hn e he

/-- Fixed-time local uniform convergence of the actual derivatives in Proposition 3.8. -/
theorem tendstoLocallyUniformly_analyticKernelSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) :
    TendstoLocallyUniformly
      (fun n (p : ℝ × ℝ) => analyticKernelSpatialDerivative D (u n) s p.1 t p.2)
      (fun p => analyticKernelSpatialDerivative D v s p.1 t p.2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨L, hL, hKL⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨a, T, ha, haT, hT, hsT, htT⟩ := exists_contourTimeBox v hs ht
  have hconv := tendstoUniformlyOn_analyticKernelSpatialDerivative hb h D ha haT hT hL.le
  apply (hconv.comp (fun p : ℝ × ℝ => ((s, p.1), (t, p.2)))).mono
  intro p hp
  have hpL : ‖p‖ < L := hKL p hp
  have hx : |p.1| ≤ L := (norm_fst_le p).trans hpL.le
  have hy : |p.2| ≤ L := (norm_snd_le p).trans hpL.le
  exact ⟨⟨hsT, abs_le.mp hx⟩, ⟨htT, abs_le.mp hy⟩⟩

/-- Local uniform convergence also holds for actual derivatives of the full extended kernel. -/
theorem tendstoLocallyUniformly_extendedKernelSpatialDerivative {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) :
    TendstoLocallyUniformly
      (fun n (p : ℝ × ℝ) => extendedKernelSpatialDerivative D (u n) s p.1 t p.2)
      (fun p => extendedKernelSpatialDerivative D v s p.1 t p.2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨L, hL, hKL⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨a, T, ha, haT, hT, hsT, htT⟩ := exists_contourTimeBox v hs ht
  have hconv := tendstoUniformlyOn_extendedKernelSpatialDerivative hb h D ha haT hT hL.le
  apply (hconv.comp (fun p : ℝ × ℝ => ((s, p.1), (t, p.2)))).mono
  intro p hp
  have hpL : ‖p‖ < L := hKL p hp
  have hx : |p.1| ≤ L := (norm_fst_le p).trans hpL.le
  have hy : |p.2| ≤ L := (norm_snd_le p).trans hpL.le
  exact ⟨⟨hsT, abs_le.mp hx⟩, ⟨htT, abs_le.mp hy⟩⟩

/-- Proposition 3.8 on the source's exact domain `[a,T]² × B²`, for a compact
spatial set `B`, with the external tuple ordered as `(s,x,t,y)`. -/
theorem tendstoUniformlyOn_analyticKernelSpatialDerivative_on_compact {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (D : ContourSpatialOperator)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    {B : Set ℝ} (hB : IsCompact B) :
    TendstoUniformlyOn
      (fun n e => analyticKernelSpatialDerivative D (u n) e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => analyticKernelSpatialDerivative D v e.1.1 e.1.2 e.2.1 e.2.2)
      atTop ((Icc a T ×ˢ B) ×ˢ (Icc a T ×ˢ B)) := by
  obtain ⟨L, hL, hBL⟩ := hB.isBounded.exists_pos_norm_lt
  apply (tendstoUniformlyOn_analyticKernelSpatialDerivative hb h D ha haT hT hL.le).mono
  intro e he
  exact ⟨⟨he.1.1, abs_le.mp (hBL e.1.2 he.1.2).le⟩,
    ⟨he.2.1, abs_le.mp (hBL e.2.2 he.2.2).le⟩⟩

end
end InfiniteDyson
