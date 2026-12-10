module

public import InfiniteDyson.RelaxationScaledContour
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Moving crossed-residue limit in Assiotis–Li, arXiv:2609.26386v1,
Proposition 7.15, HTML lines 2715–2723. The bands exclude exactly the
central interval of radius `L_T⁻¹` and retain the exact multitime factors. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace InfiniteDyson

/-- The Fourier integrand after the symmetric change `k ↦ -k`. -/
def relaxationResidueFourierIntegrand (ls lt : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) (k : ℝ) : ℂ :=
  Complex.exp (((p.2.1 - p.1.1) * ls * lt / 2 : ℝ) * (k : ℂ) ^ 2 +
    Complex.I * ((lt * p.2.2 - ls * p.1.2 : ℝ) : ℂ) * (k : ℂ))

/-- The full Fourier integral between symmetric endpoints. -/
def relaxationResidueFourierIntegral (ls lt w : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  ∫ k in -w..w, relaxationResidueFourierIntegrand ls lt p k

/-- The literal crossed residue, with its positive residue sign, exact
normalization, and two crossed bands excluding the old contour height. -/
def relaxationCrossedResidue (a : ℕ → ℝ) (ε : Bool) (T s X t Y : ℝ) : ℂ :=
  (Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
    ((∫ k in -relaxationExactSaddle a ε T..-(relaxationLength a T)⁻¹,
        relaxationResidueFourierIntegrand (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
          ((s, X), (t, Y)) k) +
      ∫ k in (relaxationLength a T)⁻¹..relaxationExactSaddle a ε T,
        relaxationResidueFourierIntegrand (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
          ((s, X), (t, Y)) k)

/-- The Fourier integrand is jointly continuous in the exact coefficients,
all four space-time variables, and the Fourier variable. -/
theorem continuous_relaxationResidueFourierIntegrand :
    Continuous (fun z : (ℝ × ℝ) × (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) =>
      relaxationResidueFourierIntegrand z.1.1 z.1.2 z.2.1 z.2.2) := by
  unfold relaxationResidueFourierIntegrand
  fun_prop

/-- Joint convergence with a moving parameter implies locally uniform
convergence. This allows the moving integration endpoints to be retained. -/
private theorem locallyUniform_of_joint_limit
    {P : Type*} [TopologicalSpace P] {F : ℝ → P → ℂ} {f : P → ℂ}
    (hf : Continuous f)
    (hjoint : ∀ p : P, Tendsto (fun z : ℝ × P => F z.1 z.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (f p))) :
    TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro p
  exact ((hf.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds (hjoint p)).mono_right
    (nhds_le_uniformity (f p))

/-- The exact time ratio tends to one jointly with any continuously
varying bounded rescaled time, which gives the required local uniformity. -/
theorem PowerCounting.tendsto_relaxationTimeRatio_joint
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c)
    {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {p : P} (hτ : ContinuousAt τ p) :
    Tendsto (fun z : ℝ × P => relaxationTimeRatio a z.1 (τ z.2))
      (atTop ×ˢ 𝓝 p) (𝓝 1) := by
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  have hInv : Tendsto (fun z : ℝ × P => (criticalIndex a z.1 : ℝ)⁻¹)
      (atTop ×ˢ 𝓝 p) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hcount).comp tendsto_fst
  have ht := hτ.tendsto.comp (tendsto_snd : Tendsto (Prod.snd : ℝ × P → P) (atTop ×ˢ 𝓝 p) (𝓝 p))
  have hlim : Tendsto (fun z : ℝ × P => (1 + τ z.2 * (criticalIndex a z.1 : ℝ)⁻¹)⁻¹)
      (atTop ×ˢ 𝓝 p) (𝓝 1) := by
    simpa only [mul_zero, add_zero, inv_one, Function.comp_def] using
      ((tendsto_const_nhds.add (ht.mul hInv)).inv₀ (by simp : 1 + τ p * 0 ≠ (0 : ℝ)))
  apply hlim.congr'
  filter_upwards [tendsto_fst.eventually h.eventually_relaxationLength_bounds] with z hz
  rw [relaxationTimeRatio_eq a hz.1 hz.2.1]
  simp only [div_eq_mul_inv]

/-- Symmetric endpoint integrals depend continuously on both exact time
ratios, the endpoint, and the four space-time parameters. -/
theorem continuous_relaxationResidueFourierIntegral :
    Continuous (fun z : (ℝ × ℝ) × (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) =>
      relaxationResidueFourierIntegral z.1.1 z.1.2 z.2.1 z.2.2) := by
  have heq (ls lt w : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      relaxationResidueFourierIntegral ls lt w p =
        (∫ k in 0..w, relaxationResidueFourierIntegrand ls lt p k) -
        (∫ k in 0..-w, relaxationResidueFourierIntegrand ls lt p k) := by
    unfold relaxationResidueFourierIntegral
    have hf : Continuous (relaxationResidueFourierIntegrand ls lt p) := by
      unfold relaxationResidueFourierIntegrand
      fun_prop
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 w) (hf.intervalIntegrable 0 (-w))).symm
  simp_rw [heq]
  apply Continuous.sub
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · unfold Function.uncurry relaxationResidueFourierIntegrand
      fun_prop
    · fun_prop
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · unfold Function.uncurry relaxationResidueFourierIntegrand
      fun_prop
    · fun_prop

/-- The two crossed bands equal the full moving Fourier interval with
exactly the old central interval removed. -/
theorem relaxationCrossedResidue_eq_fourier_difference
    (a : ℕ → ℝ) (ε : Bool) (T s X t Y : ℝ) :
    relaxationCrossedResidue a ε T s X t Y =
      (Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
      (relaxationResidueFourierIntegral (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
        (relaxationExactSaddle a ε T) ((s, X), (t, Y)) -
       relaxationResidueFourierIntegral (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
        ((relaxationLength a T)⁻¹) ((s, X), (t, Y))) := by
  unfold relaxationCrossedResidue relaxationResidueFourierIntegral
  congr 1
  let f := relaxationResidueFourierIntegrand (relaxationTimeRatio a T s)
    (relaxationTimeRatio a T t) ((s, X), (t, Y))
  have hf : Continuous f := by unfold f relaxationResidueFourierIntegrand; fun_prop
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-relaxationExactSaddle a ε T) (-(relaxationLength a T)⁻¹))
    (hf.intervalIntegrable (-(relaxationLength a T)⁻¹) ((relaxationLength a T)⁻¹))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-relaxationExactSaddle a ε T) ((relaxationLength a T)⁻¹))
    (hf.intervalIntegrable ((relaxationLength a T)⁻¹) (relaxationExactSaddle a ε T))
  change (∫ k in -relaxationExactSaddle a ε T..-(relaxationLength a T)⁻¹, f k) +
      (∫ k in (relaxationLength a T)⁻¹..relaxationExactSaddle a ε T, f k) = _
  rw [← h2, ← h1]
  abel

/-- Uniform convergence of the exact residue integrands on every compact
set of all four parameters and the Fourier variable. -/
theorem PowerCounting.tendstoLocallyUniformly_relaxationResidueFourierIntegrand
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    TendstoLocallyUniformly (fun T (z : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ)) =>
      relaxationResidueFourierIntegrand (relaxationTimeRatio a T z.1.1.1)
        (relaxationTimeRatio a T z.1.2.1) z.1 z.2)
      (fun z => relaxationResidueFourierIntegrand 1 1 z.1 z.2) atTop := by
  apply locallyUniform_of_joint_limit
  · unfold relaxationResidueFourierIntegrand
    fun_prop
  · intro z
    have hls := h.tendsto_relaxationTimeRatio_joint
      (p := z) (τ := fun z : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) => z.1.1.1)
      (by fun_prop)
    have hlt := h.tendsto_relaxationTimeRatio_joint
      (p := z) (τ := fun z : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) => z.1.2.1)
      (by fun_prop)
    have htup : Tendsto (fun y : ℝ × ((((ℝ × ℝ) × (ℝ × ℝ)) × ℝ)) =>
        ((relaxationTimeRatio a y.1 y.2.1.1.1, relaxationTimeRatio a y.1 y.2.1.2.1), y.2))
        (atTop ×ˢ 𝓝 z) (𝓝 ((1, 1), z)) :=
      (hls.prodMk_nhds hlt).prodMk_nhds tendsto_snd
    simpa only [Function.comp_def] using
      continuous_relaxationResidueFourierIntegrand.continuousAt.tendsto.comp htup

/-- A continuous coefficient profile for the residue, including its
moving outer endpoints and omitted central interval. -/
def relaxationResidueProfile (ls lt η w δ : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (Real.sqrt (ls * lt) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) *
    Complex.exp ((((lt * p.2.2 ^ 2 - ls * p.1.2 ^ 2) * η / 2 : ℝ) : ℂ)) *
      (relaxationResidueFourierIntegral ls lt w p - relaxationResidueFourierIntegral ls lt δ p)

/-- The coefficient profile is jointly continuous even when the inner
band collapses to zero and the outer saddle endpoint moves. -/
theorem continuous_relaxationResidueProfile :
    Continuous (fun z : (((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
      relaxationResidueProfile z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  have hw := continuous_relaxationResidueFourierIntegral.comp
    (by fun_prop : Continuous
      (fun z : (((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
        ((z.1.1.1, z.1.1.2), (z.1.2.2.1, z.2))))
  have hd := continuous_relaxationResidueFourierIntegral.comp
    (by fun_prop : Continuous
      (fun z : (((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
        ((z.1.1.1, z.1.1.2), (z.1.2.2.2, z.2))))
  unfold relaxationResidueProfile
  apply Continuous.mul
  · fun_prop
  · exact hw.sub hd

/-- Identification of the literal crossed residue with the continuous
coefficient profile; all rescaled time and spatial constants are exact. -/
theorem relaxationCrossedResidue_eq_profile
    (a : ℕ → ℝ) (ε : Bool) (T s X t Y : ℝ) :
    relaxationCrossedResidue a ε T s X t Y =
      relaxationResidueProfile (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
        ((criticalIndex a T : ℝ)⁻¹) (relaxationExactSaddle a ε T)
        ((relaxationLength a T)⁻¹) ((s, X), (t, Y)) := by
  rw [relaxationCrossedResidue_eq_fourier_difference]
  unfold relaxationResidueProfile relaxationScaledConstant
  congr 3
  push_cast
  ring

/-- At the limiting coefficients the omitted interval has zero length,
and the profile is precisely the normalized Fourier target in (7.8). -/
theorem relaxationResidueProfile_limit (q : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    relaxationResidueProfile 1 1 0 (limitingSaddleHeight q) 0 p =
      sineAnalyticPart (sineDensity q) p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold relaxationResidueProfile relaxationResidueFourierIntegral sineAnalyticPart
  simp only [one_mul, mul_one, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
    Real.sqrt_one, Complex.ofReal_one, one_div, neg_zero, intervalIntegral.integral_same,
    sub_zero, sineDensity_mul_pi_eq_limitingSaddleHeight]
  congr 1
  apply intervalIntegral.integral_congr
  intro k _
  unfold relaxationResidueFourierIntegrand
  congr 1
  push_cast
  ring

/-- The crossed residue tends locally uniformly to the exact Fourier
integral `sineAnalyticPart`, in all four rescaled variables. -/
theorem PowerCounting.tendstoLocallyUniformly_relaxationCrossedResidue
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      relaxationCrossedResidue a ε T p.1.1 p.1.2 p.2.1 p.2.2)
      (fun p => sineAnalyticPart (sineDensity q) p.1.1 p.1.2 p.2.1 p.2.2) atTop := by
  have hcount : Tendsto (fun T : ℝ => (criticalIndex a T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.criticalIndex_tendsto_atTop
  have hη := tendsto_inv_atTop_zero.comp hcount
  have hδ := tendsto_inv_atTop_zero.comp h.relaxationLength_tendsto_atTop
  have heq (p : (ℝ × ℝ) × (ℝ × ℝ)) := relaxationResidueProfile_limit q p
  apply locallyUniform_of_joint_limit
  · have hc := continuous_relaxationResidueProfile.comp
      (by fun_prop : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((((1 : ℝ), (1 : ℝ)), ((0 : ℝ), (limitingSaddleHeight q, (0 : ℝ)))), p)))
    simpa only [Function.comp_def, heq] using hc
  · intro p
    have hls := h.tendsto_relaxationTimeRatio_joint
      (p := p) (τ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) (by fun_prop)
    have hlt := h.tendsto_relaxationTimeRatio_joint
      (p := p) (τ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) (by fun_prop)
    have hw := (h.tendsto_exactSaddle_unconditional ε).comp
      (tendsto_fst : Tendsto (Prod.fst : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
        (atTop ×ˢ 𝓝 p) atTop)
    have hδp := hδ.comp
      (tendsto_fst : Tendsto (Prod.fst : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
        (atTop ×ˢ 𝓝 p) atTop)
    have hηp := hη.comp
      (tendsto_fst : Tendsto (Prod.fst : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
        (atTop ×ˢ 𝓝 p) atTop)
    have htup := ((hls.prodMk_nhds hlt).prodMk_nhds (hηp.prodMk_nhds (hw.prodMk_nhds hδp))).prodMk_nhds
      (tendsto_snd : Tendsto (Prod.snd : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)))
        (atTop ×ˢ 𝓝 p) (𝓝 p))
    have hlim := continuous_relaxationResidueProfile.continuousAt.tendsto.comp htup
    simp_rw [relaxationCrossedResidue_eq_profile]
    simpa only [Function.comp_def, heq] using hlim

end InfiniteDyson
