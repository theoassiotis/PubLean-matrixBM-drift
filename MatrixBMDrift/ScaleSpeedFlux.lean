module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import MatrixBMDrift.Interacting
public import MatrixBMDrift.EntranceIntegrals

/-! Interior scale–speed flux identities used in Section 4. Endpoint flux
conditions are stated explicitly: they are not consequences of local ODEs. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MatrixBMDrift

@[simp] theorem scaleDensity_pos (a b : ℝ → ℝ) (x : ℝ) :
    0 < scaleDensity a b x := Real.exp_pos _

@[simp] theorem scaleDensity_ne_zero (a b : ℝ → ℝ) (x : ℝ) :
    scaleDensity a b x ≠ 0 := (scaleDensity_pos a b x).ne'

/-- The normalization point `1` must lie in the coefficient interval. -/
theorem hasDerivAt_scaleDensity {a b : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (scaleDensity a b)
      (-(b x / a x) * scaleDensity a b x) x := by
  have hc : ContinuousOn (fun y => b y / a y) I := hb.div ha ha0
  have hp : HasDerivAt (fun z => ∫ y in (1 : ℝ)..z, b y / a y) (b x / a x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (hIc.uIcc_subset h1 hx)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter hI x hx)
      (hc.continuousAt (hI.mem_nhds hx))
  unfold scaleDensity
  simpa only [Pi.neg_apply, mul_comm] using hp.neg.exp

theorem scaleDensity_continuousOn {a b : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) : ContinuousOn (scaleDensity a b) I :=
  fun _ hx => (hasDerivAt_scaleDensity hI hIc h1 ha hb ha0 hx).continuousAt.continuousWithinAt

theorem speedDensity_continuousOn {a b : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) : ContinuousOn (speedDensity a b) I := by
  exact (ha.mul (scaleDensity_continuousOn hI hIc h1 ha hb ha0)).inv₀
    (fun x hx => mul_ne_zero (ha0 x hx) (scaleDensity_ne_zero a b x))

/-- The literal scale flux of the ratio of two eigenfunctions. -/
noncomputable def eigenfunctionRatioFlux (a b u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => u y / v y) x / scaleDensity a (wideDrift a b v) x

private theorem contDiffOn_two_differentiableAt {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)

private theorem contDiffOn_two_deriv_differentiableAt {f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {x : ℝ} (hx : x ∈ I) :
    DifferentiableAt ℝ (deriv f) x := by
  have hd : ContDiffOn ℝ 1 (deriv f) I := hf.deriv_of_isOpen hI (by norm_num)
  exact (hd.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)

/-- Conjugation of the actual differential generator by a positive eigenfunction. -/
theorem diffusionGenerator_ratio {a b u v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    (hv0 : ∀ x ∈ I, v x ≠ 0) {θ x : ℝ} (hx : x ∈ I)
    (hvL : diffusionGenerator a b v x = θ * v x) :
    diffusionGenerator a (wideDrift a b v) (fun y => u y / v y) x =
      (diffusionGenerator a b u x - θ * u x) / v x := by
  have huD := contDiffOn_two_differentiableAt hI hu hx
  have hvD := contDiffOn_two_differentiableAt hI hv hx
  have huDD := contDiffOn_two_deriv_differentiableAt hI hu hx
  have hvDD := contDiffOn_two_deriv_differentiableAt hI hv hx
  have he : deriv (fun y => u y / v y) =ᶠ[𝓝 x]
      (fun y => (deriv u y * v y - u y * deriv v y) / (v y) ^ 2) := by
    filter_upwards [hI.mem_nhds hx] with y hy
    exact deriv_div (contDiffOn_two_differentiableAt hI hu hy)
      (contDiffOn_two_differentiableAt hI hv hy) (hv0 y hy)
  have hdd := ((huDD.hasDerivAt.mul hvD.hasDerivAt).sub
    (huD.hasDerivAt.mul hvDD.hasDerivAt)).div (hvD.hasDerivAt.pow 2)
    (pow_ne_zero 2 (hv0 x hx))
  have hd : deriv (fun y => u y / v y) x =
      (deriv u x * v x - u x * deriv v x) / v x ^ 2 := he.eq_of_nhds
  have hdd' : deriv (deriv (fun y => u y / v y)) x =
      (((deriv (deriv u) x * v x + deriv u x * deriv v x) -
        (deriv u x * deriv v x + u x * deriv (deriv v) x)) * v x ^ 2 -
        (deriv u x * v x - u x * deriv v x) * (2 * v x * deriv v x)) /
        (v x ^ 2) ^ 2 := by
    rw [he.deriv_eq]
    convert hdd.deriv using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    norm_num
  simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero] at hvL ⊢
  rw [hd, hdd']
  unfold wideDrift
  field_simp [hv0 x hx] at ⊢
  linear_combination -u x * v x * hvL


/-- Ratio eigenfunction identity for the actual differential generator. -/
theorem diffusionGenerator_eigenfunctionRatio {a b u v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    (hv0 : ∀ x ∈ I, v x ≠ 0) {rate θ x : ℝ} (hx : x ∈ I)
    (huL : diffusionGenerator a b u x = rate * u x)
    (hvL : diffusionGenerator a b v x = θ * v x) :
    diffusionGenerator a (wideDrift a b v) (fun y => u y / v y) x =
      (rate - θ) * (u x / v x) := by
  rw [diffusionGenerator_ratio hI hu hv hv0 hx hvL, huL]
  ring

/-- Divergence form of the generator for the actual normalized scale and speed. -/
theorem hasDerivAt_scaleFlux {a b f : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) (hf : ContDiffOn ℝ 2 f I)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun y => deriv f y / scaleDensity a b y)
      (diffusionGenerator a b f x * speedDensity a b x) x := by
  have hd := (contDiffOn_two_deriv_differentiableAt hI hf hx).hasDerivAt
  have hs := hasDerivAt_scaleDensity hI hIc h1 ha hb ha0 hx
  convert hd.div hs (scaleDensity_ne_zero a b x) using 1
  simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero, speedDensity]
  field_simp [ha0 x hx, scaleDensity_ne_zero a b x]
  ring

/-- Interior flux derivative for a ratio of eigenfunctions. -/
theorem hasDerivAt_eigenfunctionRatioFlux {a b u v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    (hv0 : ∀ x ∈ I, v x ≠ 0) {rate θ x : ℝ} (hx : x ∈ I)
    (huL : diffusionGenerator a b u x = rate * u x)
    (hvL : diffusionGenerator a b v x = θ * v x) :
    HasDerivAt (eigenfunctionRatioFlux a b u v)
      ((rate - θ) * (u x / v x) * speedDensity a (wideDrift a b v) x) x := by
  have hwide : ContinuousOn (wideDrift a b v) I := by
    unfold wideDrift
    exact hb.add (((continuousOn_const.mul ha).mul
      (hv.continuousOn_deriv_of_isOpen hI (by norm_num))).div hv.continuousOn hv0)
  have hq : ContDiffOn ℝ 2 (fun y => u y / v y) I := hu.div hv hv0
  have h := hasDerivAt_scaleFlux hI hIc h1 ha hwide ha0 hq hx
  rw [diffusionGenerator_eigenfunctionRatio hI hu hv hv0 hx huL hvL] at h
  exact h

/-- Finite oriented interval version of the scale–speed identity. -/
theorem integral_eigenfunctionRatio_speedDensity {a b u v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    (hv0 : ∀ x ∈ I, v x ≠ 0) {rate θ l r : ℝ}
    (hl : l ∈ I) (hr : r ∈ I)
    (huL : ∀ x ∈ I, diffusionGenerator a b u x = rate * u x)
    (hvL : ∀ x ∈ I, diffusionGenerator a b v x = θ * v x) :
    (rate - θ) * (∫ x in l..r, (u x / v x) * speedDensity a (wideDrift a b v) x) =
      eigenfunctionRatioFlux a b u v r - eigenfunctionRatioFlux a b u v l := by
  have hwide : ContinuousOn (wideDrift a b v) I := by
    unfold wideDrift
    exact hb.add (((continuousOn_const.mul ha).mul
      (hv.continuousOn_deriv_of_isOpen hI (by norm_num))).div hv.continuousOn hv0)
  have hc : ContinuousOn (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) I :=
    (hu.continuousOn.div hv.continuousOn hv0).mul
      (speedDensity_continuousOn hI hIc h1 ha hwide ha0)
  have hint : IntervalIntegrable (fun x => (rate - θ) * ((u x / v x) *
      speedDensity a (wideDrift a b v) x)) volume l r :=
    ((hc.const_mul (rate - θ)).mono (hIc.uIcc_subset hl hr)).intervalIntegrable
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_eigenfunctionRatioFlux hI hIc h1 ha hb ha0 hu hv hv0
      (hIc.uIcc_subset hl hr hx) (huL x (hIc.uIcc_subset hl hr hx))
        (hvL x (hIc.uIcc_subset hl hr hx))) (by simpa only [mul_assoc] using hint)
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using hf


/-- The improper left endpoint identity. The boundary trace and absolute
integrability are the separate entrance-boundary inputs in Lemmas 4.4 and 4.6. -/
theorem integral_zero_eigenfunctionRatio_speedDensity_of_flux_zero
    {a b u v : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hv0 : ∀ x ∈ Ioi (0 : ℝ), v x ≠ 0) {rate θ r : ℝ} (hr : 0 < r)
    (huL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b u x = rate * u x)
    (hvL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b v x = θ * v x)
    (hint : IntervalIntegrable
      (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) volume 0 r)
    (hflux : Tendsto (eigenfunctionRatioFlux a b u v) (𝓝[>] 0) (𝓝 0)) :
    (rate - θ) * (∫ x in (0 : ℝ)..r,
      (u x / v x) * speedDensity a (wideDrift a b v) x) =
      eigenfunctionRatioFlux a b u v r := by
  have hder (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :=
    hasDerivAt_eigenfunctionRatioFlux isOpen_Ioi ordConnected_Ioi (by norm_num : (1 : ℝ) ∈ Ioi 0)
      ha hb ha0 hu hv hv0 hx (huL x hx) (hvL x hx)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr
    (fun x hx => hder x hx.1) (by simpa only [mul_assoc] using hint.const_mul (rate - θ)) hflux
    ((hder r hr).continuousAt.tendsto.mono_left inf_le_left)
  simpa only [mul_assoc, intervalIntegral.integral_const_mul, sub_zero] using hf

/-- Set-integral version, convenient for the equal-width interlacing fibre. -/
theorem integral_Ioo_eigenfunctionRatio_speedDensity_of_flux_zero
    {a b u v : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hv0 : ∀ x ∈ Ioi (0 : ℝ), v x ≠ 0) {rate θ r : ℝ} (hr : 0 < r)
    (huL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b u x = rate * u x)
    (hvL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b v x = θ * v x)
    (hint : IntegrableOn
      (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) (Ioo 0 r))
    (hflux : Tendsto (eigenfunctionRatioFlux a b u v) (𝓝[>] 0) (𝓝 0)) :
    (rate - θ) * (∫ x in Ioo (0 : ℝ) r,
      (u x / v x) * speedDensity a (wideDrift a b v) x) =
      eigenfunctionRatioFlux a b u v r := by
  have hi : IntervalIntegrable
      (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint
  have h := integral_zero_eigenfunctionRatio_speedDensity_of_flux_zero
    ha hb ha0 hu hv hv0 hr huL hvL hi hflux
  rwa [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo] at h


/-- Exact scale normalization after the eigenfunction transform, anchored at `1`. -/
theorem scaleDensity_wideDrift {a b v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) (hv : ContDiffOn ℝ 2 v I)
    (hvpos : ∀ x ∈ I, 0 < v x) {x : ℝ} (hx : x ∈ I) :
    scaleDensity a (wideDrift a b v) x =
      scaleDensity a b x * (v 1 / v x) ^ 2 := by
  have hv0 : ∀ y ∈ I, v y ≠ 0 := fun y hy => (hvpos y hy).ne'
  have hc : ContinuousOn (fun y => deriv v y / v y) I :=
    (hv.continuousOn_deriv_of_isOpen hI (by norm_num)).div hv.continuousOn hv0
  have hlog : (∫ y in (1 : ℝ)..x, deriv v y / v y) = Real.log (v x) - Real.log (v 1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => ((contDiffOn_two_differentiableAt hI hv
        (hIc.uIcc_subset h1 hx hy)).hasDerivAt).log (hv0 y (hIc.uIcc_subset h1 hx hy)))
      ((hc.mono (hIc.uIcc_subset h1 hx)).intervalIntegrable)
  have hbase : IntervalIntegrable (fun y => b y / a y) volume 1 x :=
    ((hb.div ha ha0).mono (hIc.uIcc_subset h1 hx)).intervalIntegrable
  have hquot : IntervalIntegrable (fun y => deriv v y / v y) volume 1 x :=
    ((hc.mono (hIc.uIcc_subset h1 hx)).intervalIntegrable)
  have hprim : (∫ y in (1 : ℝ)..x, wideDrift a b v y / a y) =
      (∫ y in (1 : ℝ)..x, b y / a y) + 2 * (Real.log (v x) - Real.log (v 1)) := by
    calc
      _ = ∫ y in (1 : ℝ)..x, b y / a y + 2 * (deriv v y / v y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        unfold wideDrift
        field_simp [ha0 y (hIc.uIcc_subset h1 hx hy)]
      _ = _ := by rw [intervalIntegral.integral_add hbase (hquot.const_mul 2),
        intervalIntegral.integral_const_mul, hlog]
  have hexp (y : ℝ) (hy : y ∈ I) : Real.exp (2 * Real.log (v y)) = v y ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.exp_nat_mul, Real.exp_log (hvpos y hy)]
  unfold scaleDensity
  rw [hprim, neg_add, Real.exp_add]
  congr 1
  rw [show -(2 * (Real.log (v x) - Real.log (v 1))) =
    2 * Real.log (v 1) - 2 * Real.log (v x) by ring,
    Real.exp_sub, hexp 1 h1, hexp x hx, div_pow]

/-- Exact speed normalization after the eigenfunction transform. -/
theorem speedDensity_wideDrift {a b v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) (hv : ContDiffOn ℝ 2 v I)
    (hvpos : ∀ x ∈ I, 0 < v x) {x : ℝ} (hx : x ∈ I) :
    speedDensity a (wideDrift a b v) x =
      (v x / v 1) ^ 2 * speedDensity a b x := by
  rw [speedDensity, scaleDensity_wideDrift hI hIc h1 ha hb ha0 hv hvpos hx]
  unfold speedDensity
  field_simp [ha0 x hx, (hvpos x hx).ne', (hvpos 1 h1).ne', scaleDensity_ne_zero a b x]

/-- Wronskian expression for the normalized transformed flux. -/
theorem eigenfunctionRatioFlux_eq_wronskian {a b u v : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : OrdConnected I) (h1 : (1 : ℝ) ∈ I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ha0 : ∀ x ∈ I, a x ≠ 0) (hu : ContDiffOn ℝ 2 u I) (hv : ContDiffOn ℝ 2 v I)
    (hvpos : ∀ x ∈ I, 0 < v x) {x : ℝ} (hx : x ∈ I) :
    eigenfunctionRatioFlux a b u v x =
      (v x * (deriv u x / scaleDensity a b x) -
        u x * (deriv v x / scaleDensity a b x)) / v 1 ^ 2 := by
  unfold eigenfunctionRatioFlux
  change deriv (u / v) x / scaleDensity a (wideDrift a b v) x = _
  rw [deriv_div (contDiffOn_two_differentiableAt hI hu hx)
    (contDiffOn_two_differentiableAt hI hv hx) (hvpos x hx).ne',
    scaleDensity_wideDrift hI hIc h1 ha hb ha0 hv hvpos hx]
  field_simp [(hvpos x hx).ne', (hvpos 1 h1).ne', scaleDensity_ne_zero a b x]


/-- Increasing positive eigenfunctions have finite left limits. Consequently
zero base scale fluxes imply the zero transformed ratio flux required by (24). -/
theorem eigenfunctionRatioFlux_tendsto_zero_of_base_fluxes
    {a b u v : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hupos : ∀ x ∈ Ioi (0 : ℝ), 0 < u x)
    (hvpos : ∀ x ∈ Ioi (0 : ℝ), 0 < v x)
    (huMono : MonotoneOn u (Ioi 0)) (hvMono : MonotoneOn v (Ioi 0))
    (huFlux : Tendsto (fun x => deriv u x / scaleDensity a b x) (𝓝[>] 0) (𝓝 0))
    (hvFlux : Tendsto (fun x => deriv v x / scaleDensity a b x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (eigenfunctionRatioFlux a b u v) (𝓝[>] 0) (𝓝 0) := by
  have huB : BddBelow (u '' Ioi (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hupos x hx).le
  have hvB : BddBelow (v '' Ioi (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hvpos x hx).le
  have huLim := huMono.tendsto_nhdsGT huB
  have hvLim := hvMono.tendsto_nhdsGT hvB
  have h := ((hvLim.mul huFlux).sub (huLim.mul hvFlux)).div_const (v 1 ^ 2)
  simp only [mul_zero, sub_self, zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (eigenfunctionRatioFlux_eq_wronskian isOpen_Ioi ordConnected_Ioi
    (by norm_num) ha hb ha0 hu hv hvpos hx).symm

/-- The integrability step in Lemma 4.6, reduced to finite base speed mass.
The increasing eigenfunctions are bounded above on every left interval. -/
theorem integrableOn_eigenfunctionRatio_speedDensity_of_speed
    {a b u v : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hupos : ∀ x ∈ Ioi (0 : ℝ), 0 < u x)
    (hvpos : ∀ x ∈ Ioi (0 : ℝ), 0 < v x)
    (huMono : MonotoneOn u (Ioi 0)) (hvMono : MonotoneOn v (Ioi 0))
    {r : ℝ} (hr : 0 < r) (hm : IntegrableOn (speedDensity a b) (Ioo 0 r)) :
    IntegrableOn (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) (Ioo 0 r) := by
  have hc : ContinuousOn (fun x => u x * v x / v 1 ^ 2) (Ioi 0) :=
    (hu.continuousOn.mul hv.continuousOn).div_const _
  have hInt : IntegrableOn (fun x => (u x * v x / v 1 ^ 2) * speedDensity a b x) (Ioo 0 r) := by
    apply hm.bdd_mul ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (mul_nonneg (hupos x hx.1).le (hvpos x hx.1).le) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (huMono hx.1 hr hx.2.le) (hvMono hx.1 hr hx.2.le)
        (hvpos x hx.1).le (hupos r hr).le) (sq_nonneg _)
  apply hInt.congr_fun _ measurableSet_Ioo
  intro x hx
  dsimp only
  rw [speedDensity_wideDrift isOpen_Ioi ordConnected_Ioi (by norm_num)
    ha hb ha0 hv hvpos hx.1]
  field_simp [(hvpos x hx.1).ne', (hvpos 1 (by norm_num)).ne']


/-- The deterministic entrance-boundary flux argument: divergence of scale
forces zero scale flux for a positive increasing nonnegative-rate eigenfunction. -/
theorem scaleFlux_tendsto_zero_of_not_integrable_scale
    {a b f : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x ∈ Ioi (0 : ℝ), 0 < a x)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hfpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hfMono : MonotoneOn f (Ioi 0)) {rate : ℝ} (hrate : 0 ≤ rate)
    (hfL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b f x = rate * f x)
    (hscale : ¬ IntegrableOn (scaleDensity a b) (Ioo 0 1)) :
    Tendsto (fun x => deriv f x / scaleDensity a b x) (𝓝[>] 0) (𝓝 0) := by
  let H : ℝ → ℝ := fun x => deriv f x / scaleDensity a b x
  have ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0 := fun x hx => (hapos x hx).ne'
  have hfDnonneg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 ≤ deriv f x := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hx]
    exact hfMono.derivWithin_nonneg
  have hHnonneg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 ≤ H x :=
    div_nonneg (hfDnonneg x hx) (scaleDensity_pos a b x).le
  have hHD (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt H (rate * f x * speedDensity a b x) x := by
    have h := hasDerivAt_scaleFlux isOpen_Ioi ordConnected_Ioi (by norm_num)
      ha hb ha0 hf hx
    rw [hfL x hx] at h
    exact h
  have hHDnonneg (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      0 ≤ rate * f x * speedDensity a b x := by
    apply mul_nonneg (mul_nonneg hrate (hfpos x hx).le)
    exact inv_nonneg.mpr (mul_pos (hapos x hx) (scaleDensity_pos a b x)).le
  have hHMono : MonotoneOn H (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hHD x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hHD x (by simpa only [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hHD x (by simpa only [interior_Ioi] using hx)).deriv]
      exact hHDnonneg x (by simpa only [interior_Ioi] using hx)
  have hB : BddBelow (H '' Ioi (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hHnonneg x hx
  have hne : (H '' Ioi (0 : ℝ)).Nonempty := (show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image H
  let c : ℝ := sInf (H '' Ioi (0 : ℝ))
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 c) := hHMono.tendsto_nhdsGT hB
  have hc0 : 0 ≤ c := le_csInf hne (by
    rintro _ ⟨x, hx, rfl⟩
    exact hHnonneg x hx)
  have hc : c = 0 := by
    by_contra hc
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    let g : ℝ → ℝ := Function.update f 0 0
    have hgMono : MonotoneOn g (Icc (0 : ℝ) 1) := by
      intro x hx y hy hxy
      by_cases hx0 : x = 0
      · subst x
        by_cases hy0 : y = 0
        · subst y
          rfl
        · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          simpa only [g, Function.update_self, Function.update_of_ne hy0] using (hfpos y hypos).le
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hypos : 0 < y := hxpos.trans_le hxy
        simpa only [g, Function.update_of_ne hx0, Function.update_of_ne hypos.ne'] using
          hfMono hxpos hypos hxy
    have hgd : IntegrableOn (deriv g) (Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
        ((show MonotoneOn g (uIcc (0 : ℝ) 1) by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hgMono).intervalIntegrable_deriv)
    have hfd : IntegrableOn (deriv f) (Ioo (0 : ℝ) 1) := by
      apply hgd.congr_fun _ measurableSet_Ioo
      intro x hx
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      exact Function.update_of_ne hy.ne' _ _
    apply hscale
    apply (hfd.div_const c).mono' ((scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi
      (by norm_num) ha hb ha0).mono Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (scaleDensity_pos a b x)]
    have hcx : c ≤ H x := csInf_le hB (mem_image_of_mem H hx.1)
    have hmul : c * scaleDensity a b x ≤ deriv f x := by
      exact (le_div_iff₀ (scaleDensity_pos a b x)).mp hcx
    exact (le_div_iff₀ hcpos).mpr (by simpa only [mul_comm] using hmul)
  simpa only [hc] using hlim


/-- Lemmas 4.4 and 4.6 for the literal normalized scale and speed, including
the entrance-boundary deduction rather than an assumed zero-flux trace. -/
theorem entrance_eigenfunctionRatio_integral
    {a b u v : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hapos : ∀ x ∈ Ioi (0 : ℝ), 0 < a x)
    (hu : ContDiffOn ℝ 2 u (Ioi 0)) (hv : ContDiffOn ℝ 2 v (Ioi 0))
    (hupos : ∀ x ∈ Ioi (0 : ℝ), 0 < u x)
    (hvpos : ∀ x ∈ Ioi (0 : ℝ), 0 < v x)
    (huMono : MonotoneOn u (Ioi 0)) (hvMono : MonotoneOn v (Ioi 0))
    {rate θ : ℝ} (hrate : 0 ≤ rate) (hθ : 0 ≤ θ)
    (huL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b u x = rate * u x)
    (hvL : ∀ x ∈ Ioi (0 : ℝ), diffusionGenerator a b v x = θ * v x)
    (hentrance : EntranceZeroNaturalInfinity a b) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => (u x / v x) * speedDensity a (wideDrift a b v) x) (Ioo 0 r) ∧
    Tendsto (eigenfunctionRatioFlux a b u v) (𝓝[>] 0) (𝓝 0) ∧
    (rate - θ) * (∫ x in Ioo (0 : ℝ) r,
      (u x / v x) * speedDensity a (wideDrift a b v) x) =
      eigenfunctionRatioFlux a b u v r := by
  have ha0 : ∀ x ∈ Ioi (0 : ℝ), a x ≠ 0 := fun x hx => (hapos x hx).ne'
  have hv0 : ∀ x ∈ Ioi (0 : ℝ), v x ≠ 0 := fun x hx => (hvpos x hx).ne'
  have hs := scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0
  have hm := speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hb ha0
  have hmpos (x : ℝ) (hx : 0 < x) : 0 ≤ speedDensity a b x :=
    inv_nonneg.mpr (mul_pos (hapos x hx) (scaleDensity_pos a b x)).le
  have hmass := entranceEndpoint_integrableOn_and_lintegral_eq_top hs hm
    (fun x _ => scaleDensity_pos a b x) hmpos hentrance.2.1 hentrance.1 hr
  have hscale : ¬ IntegrableOn (scaleDensity a b) (Ioo (0 : ℝ) 1) := by
    intro hi
    have htop := (entranceEndpoint_integrableOn_and_lintegral_eq_top hs hm
      (fun x _ => scaleDensity_pos a b x) hmpos hentrance.2.1 hentrance.1
      (by norm_num : (0 : ℝ) < 1)).2
    have hfinite : (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scaleDensity a b x)) < ∞ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => (scaleDensity_pos a b x).le))).mp
        hi.hasFiniteIntegral
    rw [htop] at hfinite
    exact (lt_irrefl _ hfinite)
  have huFlux := scaleFlux_tendsto_zero_of_not_integrable_scale ha hb hapos hu hupos huMono
    hrate huL hscale
  have hvFlux := scaleFlux_tendsto_zero_of_not_integrable_scale ha hb hapos hv hvpos hvMono
    hθ hvL hscale
  have hflux := eigenfunctionRatioFlux_tendsto_zero_of_base_fluxes ha hb ha0 hu hv hupos hvpos
    huMono hvMono huFlux hvFlux
  have hi := integrableOn_eigenfunctionRatio_speedDensity_of_speed ha hb ha0 hu hv hupos hvpos
    huMono hvMono hr hmass.1
  exact ⟨hi, hflux, integral_Ioo_eigenfunctionRatio_speedDensity_of_flux_zero
    ha hb ha0 hu hv hv0 hr huL hvL hi hflux⟩

end MatrixBMDrift
