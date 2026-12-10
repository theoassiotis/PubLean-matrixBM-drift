module

public import InfiniteDyson.CanonicalContinuity
public import InfiniteDyson.ContourGaussianBounds
public import InfiniteDyson.ContourCrossing
public import InfiniteDyson.UniformIntegralLimit
public import InfiniteDyson.TheoremA

/-! The parameter-dependent limiting step in Proposition 3.8 and Theorem 3.1
of Assiotis–Li, arXiv:2609.26386v1, §3.2. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- External variables `(s,x,t,y)` on a bounded positive-time box. -/
def contourParameterBox (a T L : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Icc a T ×ˢ Icc (-L) L) ×ˢ (Icc a T ×ˢ Icc (-L) L)

theorem isCompact_contourParameterBox (a T L : ℝ) :
    IsCompact (contourParameterBox a T L) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

@[fun_prop] theorem continuous_contourPoint (sign : ℝ) : Continuous (contourPoint sign) := by
  unfold contourPoint contourHeight
  fun_prop

@[fun_prop] theorem measurable_contourSlope : Measurable contourSlope := by
  unfold contourSlope
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

@[fun_prop] theorem measurable_contourTangent (sign : ℝ) : Measurable (contourTangent sign) := by
  unfold contourTangent
  fun_prop

theorem measurable_contourIntegrand {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign : ℝ) :
    Measurable (fun p : ℝ × ℝ => contourIntegrand v s x t y sign p.1 p.2) := by
  have hcan : Continuous v.canonical := v.canonical_entire.continuous
  have hpoint := continuous_contourPoint sign
  have htangent := measurable_contourTangent sign
  unfold contourIntegrand analyticContourCore heat
  fun_prop

/-- The fixed heat and Cauchy factors as a function of the external variables. -/
def contourHeatMultiplier (z : ℂ) (u : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  heat p.1.1 (p.1.2 : ℂ) z * heat p.2.1 (-Complex.I * (p.2.2 : ℂ)) (u : ℂ) *
    (Complex.I * (u : ℂ) - z)⁻¹

theorem continuousOn_contourHeatMultiplier {a T L : ℝ} (ha : 0 < a) (z : ℂ) (u : ℝ) :
    ContinuousOn (contourHeatMultiplier z u) (contourParameterBox a T L) := by
  intro p hp
  have hs : 0 < p.1.1 := ha.trans_le hp.1.1.1
  have ht : 0 < p.2.1 := ha.trans_le hp.2.1.1
  have hsroot : ContinuousAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (Real.sqrt (2 * Real.pi * p.1.1) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
  have htroot : ContinuousAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (Real.sqrt (2 * Real.pi * p.2.1) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
  have hsne : (Real.sqrt (2 * Real.pi * p.1.1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have htne : (Real.sqrt (2 * Real.pi * p.2.1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsden : (2 : ℂ) * (p.1.1 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs.ne')
  have htden : (2 : ℂ) * (p.2.1 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.ne')
  apply ContinuousAt.continuousWithinAt
  unfold contourHeatMultiplier heat
  fun_prop (disch := first | assumption | positivity)

/-- Multiplication by a fixed continuous function preserves scalar convergence
uniformly on a compact parameter set. -/
theorem tendstoUniformlyOn_continuous_mul_scalar
    {Q : Type*} [TopologicalSpace Q] {B : Set Q} (hB : IsCompact B)
    {g : Q → ℂ} (hg : ContinuousOn g B) {c : ℕ → ℂ} {d : ℂ}
    (hc : Tendsto c atTop (𝓝 d)) :
    TendstoUniformlyOn (fun n q => g q * c n) (fun q => g q * d) atTop B := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let G : ℂ → C(B, ℂ) := fun c =>
    ⟨fun q => g q * c, (hg.domRestrict).mul continuous_const⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (((hg.domRestrict).comp continuous_snd).mul continuous_fst)
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (hG.continuousAt.tendsto.comp hc)

/-- At each fixed contour point the entire-function quotient converges. -/
theorem tendsto_canonical_quotient {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (w z : ℂ) (hz : v.canonical z ≠ 0) :
    Tendsto (fun n => (u n).canonical w / (u n).canonical z) atTop
      (𝓝 (v.canonical w / v.canonical z)) := by
  have hc := tendstoLocallyUniformlyOn_univ.mpr (canonical_continuity hb h)
  exact (hc.tendsto_at (mem_univ w)).div (hc.tendsto_at (mem_univ z)) hz

/-- The amplitude converges uniformly in a bounded box of external variables,
for each fixed pair of integration variables. The crossing value is included:
its inverse denominator is zero under Lean's convention. -/
theorem tendstoUniformlyOn_contourIntegrand {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v)
    {a T L sign : ℝ} (ha : 0 < a) (hsign : |sign| = 1) (q r : ℝ) :
    TendstoUniformlyOn
      (fun n (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
        contourIntegrand (u n) p.1.1 p.1.2 p.2.1 p.2.2 sign q r)
      (fun p => contourIntegrand v p.1.1 p.1.2 p.2.1 p.2.2 sign q r)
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
    (continuousOn_contourHeatMultiplier ha (contourPoint sign q) r) hc
  simpa only [contourIntegrand, analyticContourCore, contourHeatMultiplier, mul_assoc] using hu

/-- Conditional analytic bridge: once the common integrable envelope is supplied,
the contour integral converges uniformly over the external parameter box. -/
theorem tendstoUniformlyOn_contourIntegral_of_integrable_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v)
    {a T L sign : ℝ} (ha : 0 < a) (hsign : |sign| = 1)
    {bound : ℝ × ℝ → ℝ} (hbound : Integrable bound)
    (hu_bound : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × ℝ,
      ∀ e ∈ contourParameterBox a T L,
        ‖contourIntegrand (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign p.1 p.2‖ ≤ bound p)
    (hv_bound : ∀ᵐ p : ℝ × ℝ, ∀ e ∈ contourParameterBox a T L,
        ‖contourIntegrand v e.1.1 e.1.2 e.2.1 e.2.2 sign p.1 p.2‖ ≤ bound p) :
    TendstoUniformlyOn
      (fun n e => contourIntegral (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (fun e => contourIntegral v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      atTop (contourParameterBox a T L) := by
  simp_rw [contourIntegral_eq_integral_contourIntegrand]
  apply tendstoUniformlyOn_integral_of_dominated_convergence
  · exact Eventually.of_forall fun n e _ =>
      (measurable_contourIntegrand (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign).aestronglyMeasurable
  · intro e _
    exact (measurable_contourIntegrand v e.1.1 e.1.2 e.2.1 e.2.2 sign).aestronglyMeasurable
  · exact hu_bound
  · exact hv_bound
  · exact hbound
  · exact Eventually.of_forall fun p => tendstoUniformlyOn_contourIntegrand hb h ha hsign p.1 p.2

/-- A Gaussian product dominating the sloped-ray envelope after completing the square. -/
def contourRayEnvelope (c C : ℝ) (p : ℝ × ℝ) : ℝ :=
  (C * Real.exp (C ^ 2 / (2 * c))) *
    (Real.exp (-(c / 2) * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2))

theorem integrable_contourRayEnvelope {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Integrable (contourRayEnvelope c C) :=
  ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).mul_prod
    (integrable_exp_neg_mul_sq hc)).const_mul _

theorem contourRayEnvelope_nonneg {c C : ℝ} (hC : 0 ≤ C) (p : ℝ × ℝ) :
    0 ≤ contourRayEnvelope c C p := by
  unfold contourRayEnvelope
  positivity

/-- Completing the square converts the ray bound to a product of one-dimensional Gaussians. -/
theorem contour_ray_bound_le_envelope {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (sign : ℝ) (p : ℝ × ℝ) :
    C * Real.exp (-c * p.2 ^ 2 - c * ‖contourPoint sign p.1‖ ^ 2 +
      C * ‖contourPoint sign p.1‖) ≤ contourRayEnvelope c C p := by
  have hq : |p.1| ≤ ‖contourPoint sign p.1‖ := by
    simpa only [contourPoint_re] using Complex.abs_re_le_norm (contourPoint sign p.1)
  have hsq : p.1 ^ 2 ≤ ‖contourPoint sign p.1‖ ^ 2 := by
    nlinarith [sq_abs p.1, norm_nonneg (contourPoint sign p.1), abs_nonneg p.1]
  have hcomp : -c * ‖contourPoint sign p.1‖ ^ 2 + C * ‖contourPoint sign p.1‖ ≤
      -(c / 2) * p.1 ^ 2 + C ^ 2 / (2 * c) := by
    have hcomplete : C * ‖contourPoint sign p.1‖ - c / 2 * ‖contourPoint sign p.1‖ ^ 2 ≤
        C ^ 2 / (2 * c) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * c)).mpr
      nlinarith [sq_nonneg (c * ‖contourPoint sign p.1‖ - C)]
    have hscaled := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c / 2)
    linarith
  calc
    _ ≤ C * Real.exp (C ^ 2 / (2 * c) + (-(c / 2) * p.1 ^ 2 - c * p.2 ^ 2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
    _ = _ := by
      unfold contourRayEnvelope
      simp only [sub_eq_add_neg, Real.exp_add]
      ring_nf

/-- A single globally integrable envelope, retaining the joint crossing singularity. -/
def contourGlobalEnvelope (c C sign : ℝ) (p : ℝ × ℝ) : ℝ :=
  contourRayEnvelope c C p +
    (Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ univ).indicator
      (fun p => C * horizontalCrossingMajorant c sign p) p

theorem integrable_contourGlobalEnvelope {c : ℝ} (hc : 0 < c) (C sign : ℝ) :
    Integrable (contourGlobalEnvelope c C sign) := by
  apply (integrable_contourRayEnvelope hc C).add
  apply (integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)).2
  exact (integrableOn_horizontalCrossingMajorant hc sign (Real.sqrt 3)).const_mul C

theorem contourGaussianBound_le_globalEnvelope {b a T L c C : ℝ}
    {v : ExtendedInitial b} (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ContourGaussianBound v a T L c C)
    {sign : ℝ} (hsign : |sign| = 1) (p : ℝ × ℝ)
    {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ contourParameterBox a T L) :
    ‖contourIntegrand v e.1.1 e.1.2 e.2.1 e.2.2 sign p.1 p.2‖ ≤
      contourGlobalEnvelope c C sign p := by
  have hbase := hv e.1.1 he.1.1 e.2.1 he.2.1
    e.1.2 (abs_le.mpr he.1.2) e.2.2 (abs_le.mpr he.2.2) sign hsign p.1 p.2
  by_cases hp : |p.1| ≤ Real.sqrt 3
  · have hmem : p ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ (univ : Set ℝ) :=
      ⟨abs_le.mp hp, mem_univ _⟩
    have hw : Real.exp (-c * p.2 ^ 2) ≤ crossingGaussianWeight c p.2 := by
      unfold crossingGaussianWeight
      have hs : 1 ≤ (1 + |p.2|) ^ 2 := by nlinarith [abs_nonneg p.2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Real.exp_nonneg (-c * p.2 ^ 2))
    calc
      _ ≤ C * Real.exp (-c * p.2 ^ 2) * crossingSingularity sign p := hbase.2 hp
      _ ≤ C * crossingGaussianWeight c p.2 * crossingSingularity sign p := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
        unfold crossingSingularity
        positivity
      _ = C * horizontalCrossingMajorant c sign p := by
        unfold horizontalCrossingMajorant
        ring
      _ ≤ _ := by
        unfold contourGlobalEnvelope
        rw [indicator_of_mem hmem]
        exact le_add_of_nonneg_left (contourRayEnvelope_nonneg hC p)
  · have hray := (hbase.1 (le_of_not_ge hp)).trans (contour_ray_bound_le_envelope hc hC sign p)
    have hnot : p ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ (univ : Set ℝ) := by
      intro hm
      exact hp (abs_le.mpr hm.1)
    simpa only [contourGlobalEnvelope, indicator_of_notMem hnot, add_zero] using hray

/-- Proposition 3.8 for the identity operator, on both signed contour components. -/
theorem tendstoUniformlyOn_contourIntegral {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v)
    {a T L sign : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times)
    (hL : 0 ≤ L) (hsign : |sign| = 1) :
    TendstoUniformlyOn
      (fun n e => contourIntegral (u n) e.1.1 e.1.2 e.2.1 e.2.2 sign)
      (fun e => contourIntegral v e.1.1 e.1.2 e.2.1 e.2.2 sign)
      atTop (contourParameterBox a T L) := by
  obtain ⟨c, hc, C, hC, N, hu, hv⟩ := contourIntegrand_gaussian_bounds hb h ha haT hT hL
  apply tendstoUniformlyOn_contourIntegral_of_integrable_bound hb h ha hsign
    (integrable_contourGlobalEnvelope hc C sign)
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact Eventually.of_forall fun p e he =>
      contourGaussianBound_le_globalEnvelope hc hC.le (hu n hn) hsign p he
  · exact Eventually.of_forall fun p e he =>
      contourGaussianBound_le_globalEnvelope hc hC.le hv hsign p he



theorem tendstoUniformlyOn_extendedKernel {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v)
    {a T L : ℝ} (ha : 0 < a) (haT : a < T) (hT : T ∈ v.times) (hL : 0 ≤ L) :
    TendstoUniformlyOn
      (fun n e => extendedKernel (u n) e.1.1 e.1.2 e.2.1 e.2.2)
      (fun e => extendedKernel v e.1.1 e.1.2 e.2.1 e.2.2)
      atTop (contourParameterBox a T L) := by
  have hm := tendstoUniformlyOn_iff_tendsto_sub.mp
    (tendstoUniformlyOn_contourIntegral hb h ha haT hT hL (by norm_num : |(-1 : ℝ)| = 1))
  have hp := tendstoUniformlyOn_iff_tendsto_sub.mp
    (tendstoUniformlyOn_contourIntegral hb h ha haT hT hL (by norm_num : |(1 : ℝ)| = 1))
  have hk := (hm.sub hp).div_const (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  simp only [sub_self, zero_div] at hk
  rw [tendstoUniformlyOn_iff_tendsto_sub]
  apply hk.congr'
  exact Eventually.of_forall fun p => by
    dsimp
    unfold extendedKernel
    ring

/-- Fixed admissible times admit local uniform convergence in the spatial variables. -/
theorem tendstoLocallyUniformly_extendedKernel {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {s t : ℝ} (hs : s ∈ v.times) (ht : t ∈ v.times) :
    TendstoLocallyUniformly
      (fun n (p : ℝ × ℝ) => extendedKernel (u n) s p.1 t p.2)
      (fun p => extendedKernel v s p.1 t p.2) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨L, hL, hKL⟩ := hK.isBounded.exists_pos_norm_lt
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
  have hconv := tendstoUniformlyOn_extendedKernel hb h ha haT hT hL.le
  have hcomp := hconv.comp (fun p : ℝ × ℝ => ((s, p.1), (t, p.2)))
  apply hcomp.mono
  intro p hp
  have hpL : ‖p‖ < L := hKL p hp
  have hx : |p.1| ≤ L := (norm_fst_le p).trans hpL.le
  have hy : |p.2| ≤ L := (norm_snd_le p).trans hpL.le
  have has : a ≤ s := by dsimp only [a]; have := min_le_left s t; linarith
  have hat : a ≤ t := by dsimp only [a]; have := min_le_right s t; linarith
  exact ⟨⟨⟨has, le_max_left s t⟩, abs_le.mp hx⟩,
    ⟨⟨hat, le_max_right s t⟩, abs_le.mp hy⟩⟩

 
theorem kernelConvergesAtTimes_of_converges {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) : KernelConvergesAtTimes u v := by
  intro J hJ
  refine ⟨h.eventually_times_subset hJ, ?_⟩
  intro s hs t ht
  exact tendstoLocallyUniformly_extendedKernel hb h (hJ hs) (hJ ht)

end
end InfiniteDyson
