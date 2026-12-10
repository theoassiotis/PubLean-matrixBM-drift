module

public import MatrixBMDrift.BesqBackwardLaplace
public import MatrixBMDrift.ScaleSpeedFlux

/-!
# Backward tests for the constructed wide BESQ paths

The inverse eigenfunction turns the ordinary bounded backward test into a
wide backward test. It gives the ordinary Laplace transform of the
inverse-weighted wide endpoint law, from which the forward BESQ Doob
transform can be read off.
-/

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

@[expose] def wideBesqBackwardDomain (u T : ℝ) : Set (ℝ × (Unit → ℝ)) :=
  besqBackwardDomain u T ∩ {p | 0 < p.2 ()}

theorem isOpen_wideBesqBackwardDomain (u T : ℝ) : IsOpen (wideBesqBackwardDomain u T) :=
  (isOpen_besqBackwardDomain u T).inter
    (isOpen_lt continuous_const ((continuous_apply ()).comp continuous_snd))

/-- The transformed backward test. On every nonnegative time interval
and positive state it is a genuine smooth test, including after tilting. -/
@[expose] def wideBesqBackwardLaplace (ν rate u T s z : ℝ) : ℝ :=
  Real.exp (rate * s) * (besqBackwardLaplace ν u T s z / besselPhi ν rate z)

private theorem contDiffOn_besselPhi_inv {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) :
    ContDiffOn ℝ 2 (fun x => (besselPhi ν rate x)⁻¹) (Ioi 0) := by
  have hs : ContDiffOn ℝ 2 (besselPhi ν rate) (Ioi 0) :=
    ((contDiff_besselPhi hν rate).of_le (by simp)).contDiffOn
  exact hs.inv (fun x hx => (besselPhi_pos hν hr hx.le).ne')

private def wideBesqInverseWeightJets {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (u T : ℝ) :
    Analysis.C12JetsOn (wideBesqBackwardDomain u T)
      (fun s z => Real.exp (rate * s) * (besselPhi ν rate (z ()))⁻¹) := by
  let U := wideBesqBackwardDomain u T
  let q := fun x => (besselPhi ν rate x)⁻¹
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let A := fun s : ℝ => Real.exp (rate * s)
  have hq : ContDiffOn ℝ 2 q (Ioi 0) := contDiffOn_besselPhi_inv hν hr
  have hq₁ : ContDiffOn ℝ 1 (deriv q) (Ioi 0) :=
    hq.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hq₂ : ContDiffOn ℝ 0 (deriv (deriv q)) (Ioi 0) :=
    hq₁.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcA : ContinuousOn (fun p : ℝ × (Unit → ℝ) => A p.1) U := by
    apply Continuous.continuousOn
    dsimp [A]
    fun_prop
  have hc (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
      ContinuousOn (fun p : ℝ × (Unit → ℝ) => f (p.2 ())) U :=
    hf.comp ((continuous_apply ()).comp continuous_snd).continuousOn (fun _ hp => hp.2)
  refine {
    time := fun s z => (rate * A s) * q (z ())
    space := fun s z => (A s * deriv q (z ())) • e
    hessian := fun s z => (A s * deriv (deriv q) (z ())) • e.smulRight e
    continuous_value := hcA.mul (hc q hq.continuousOn)
    continuous_time := (hcA.const_mul rate).mul (hc q hq.continuousOn)
    continuous_space := (hcA.mul (hc _ hq₁.continuousOn)).smul continuousOn_const
    continuous_hessian := (hcA.mul (hc _ hq₂.continuousOn)).smul continuousOn_const
    hasDerivAt_time := ?_
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · intro s z _
    have h := (((hasDerivAt_id s).const_mul rate).exp).mul_const (q (z ()))
    simpa [A, q, mul_comm rate] using h
  · intro s z hp
    have hn := isOpen_Ioi.mem_nhds (show z () ∈ Ioi (0 : ℝ) from hp.2)
    have hd := ((hq.differentiableOn (by norm_num) _ hp.2).differentiableAt hn).hasDerivAt
    have hs := ((hd.const_mul (A s)).hasFDerivAt.comp z e.hasFDerivAt)
    convert hs using 1
    · rfl
    · ext v
      change (A s * deriv q (z ())) * v () = v () * (A s * deriv q (z ()))
      ring
  · intro s z hp
    have hn := isOpen_Ioi.mem_nhds (show z () ∈ Ioi (0 : ℝ) from hp.2)
    have hd := ((hq₁.differentiableOn (by norm_num) _ hp.2).differentiableAt hn).hasDerivAt
    have hs := (((hd.const_mul (A s)).hasFDerivAt.comp z e.hasFDerivAt)).smul_const e
    convert hs using 1
    · rfl
    · ext v w
      change (A s * deriv (deriv q) (z ())) * (v () * w ()) =
        (v () * (A s * deriv (deriv q) (z ()))) * w ()
      ring

/-- Separate space and time jets of the inverse-weighted backward test. -/
def wideBesqBackwardJets {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) (u T : ℝ) :
    Analysis.C12JetsOn (wideBesqBackwardDomain u T)
      (fun s z => wideBesqBackwardLaplace ν rate u T s (z ())) := by
  apply ((wideBesqInverseWeightJets hν hr u T).mul
    ((besqBackwardJets ν u T).mono (fun _ h => h.1))).congr
      (isOpen_wideBesqBackwardDomain u T)
  intro p _
  simp only [Function.uncurry, wideBesqBackwardLaplace, div_eq_mul_inv]
  ring

private def scalarPoint : ℝ →L[ℝ] (Unit → ℝ) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

private theorem scalarPoint_one : scalarPoint 1 = Pi.single () 1 := by
  ext i
  cases i
  simp [scalarPoint]

private theorem hasDerivAt_scalarJet_value {U : Set (ℝ × (Unit → ℝ))}
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12JetsOn U F)
    {s y : ℝ} (hy : (s, scalarPoint y) ∈ U) :
    HasDerivAt (fun z => F s (scalarPoint z)) (J.partial () s (scalarPoint y)) y := by
  simpa [Analysis.C12JetsOn.partial, scalarPoint_one, Function.comp_def] using
    ((J.hasFDerivAt_space s (scalarPoint y) hy).comp y scalarPoint.hasFDerivAt).hasDerivAt

private theorem scalarJet_deriv_deriv {U : Set (ℝ × (Unit → ℝ))} (hU : IsOpen U)
    {F : ℝ → (Unit → ℝ) → ℝ} (J : Analysis.C12JetsOn U F)
    {s y : ℝ} (hy : (s, scalarPoint y) ∈ U) :
    deriv (deriv (fun z => F s (scalarPoint z))) y = J.secondPartial () () s (scalarPoint y) := by
  have hmem : ∀ᶠ z in 𝓝 y, (s, scalarPoint z) ∈ U :=
    (continuous_const.prodMk scalarPoint.continuous).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hy)
  have heq : deriv (fun z => F s (scalarPoint z)) =ᶠ[𝓝 y]
      fun z => J.partial () s (scalarPoint z) :=
    hmem.mono fun z hz => (hasDerivAt_scalarJet_value J hz).deriv
  rw [heq.deriv_eq]
  have hH := (J.hasFDerivAt_hessian s (scalarPoint y) hy).clm_apply
    (hasFDerivAt_const (Pi.single () 1) (x := scalarPoint y))
  simpa [Analysis.C12JetsOn.partial, Analysis.C12JetsOn.secondPartial, scalarPoint_one, Function.comp_def] using
    ((hH.comp y scalarPoint.hasFDerivAt).hasDerivAt).deriv

private theorem contDiff_besqBackwardLaplace_space (ν u T s : ℝ) :
    ContDiff ℝ 2 (besqBackwardLaplace ν u T s) := by
  unfold besqBackwardLaplace
  fun_prop

private theorem wideBesqBackwardLaplace_pde {ν rate u T s y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hs : 0 < besqLaplaceDenom u T s) (hy : 0 < y) :
    deriv (fun q => wideBesqBackwardLaplace ν rate u T q y) s +
      diffusionGenerator (fun z => 2*z)
        (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate))
        (wideBesqBackwardLaplace ν rate u T s) y = 0 := by
  let B := besqBackwardLaplace ν u T
  let A := fun q => Real.exp (rate * q)
  let ψ := besselPhi ν rate
  have hq : ContDiffOn ℝ 2 (B s) (Ioi 0) :=
    (contDiff_besqBackwardLaplace_space ν u T s).contDiffOn
  have hv : ContDiffOn ℝ 2 ψ (Ioi 0) :=
    ((contDiff_besselPhi hν rate).of_le (by simp)).contDiffOn
  have hratio : ContDiffOn ℝ 2 (fun z => B s z / ψ z) (Ioi 0) :=
    hq.div hv (fun z hz => (besselPhi_pos hν hr hz.le).ne')
  have hratioDD : DifferentiableAt ℝ (deriv (fun z => B s z / ψ z)) y :=
    (((hratio.deriv_of_isOpen isOpen_Ioi (by norm_num) :
      ContDiffOn ℝ 1 (deriv (fun z => B s z / ψ z)) (Ioi 0))).differentiableOn
        (by norm_num) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)
  have hqL := diffusionGenerator_ratio isOpen_Ioi hq hv
    (fun z hz => (besselPhi_pos hν hr hz.le).ne') (show y ∈ Ioi 0 from hy)
    (diffusionGenerator_besselPhi hν rate y)
  have htime : deriv (fun q => wideBesqBackwardLaplace ν rate u T q y) s =
      rate * A s * (B s y / ψ y) + A s * (deriv (fun q => B q y) s / ψ y) := by
    have hA : HasDerivAt A (A s * rate) s := by
      simpa [A] using ((hasDerivAt_id s).const_mul rate).exp
    have hB : HasDerivAt (fun q => B q y) (deriv (fun q => B q y) s) s :=
      (hasDerivAt_besqBackwardLaplace_time (ν := ν) (z := y) hs).differentiableAt.hasDerivAt
    change deriv (fun q => A q * (B q y / ψ y)) s = _
    rw [(hA.fun_mul (hB.div_const (ψ y))).deriv]
    ring
  have hsL :
      diffusionGenerator (fun z => 2*z)
          (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) ψ)
          (wideBesqBackwardLaplace ν rate u T s) y =
        A s * diffusionGenerator (fun z => 2*z)
          (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) ψ) (fun z => B s z / ψ z) y := by
    simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero]
    change _ * deriv (deriv (fun z => A s * (B s z / ψ z))) y +
      _ * deriv (fun z => A s * (B s z / ψ z)) y = _
    have he : deriv (fun z => A s * (B s z / ψ z)) =ᶠ[𝓝 y]
        (fun z => A s * deriv (fun w => B s w / ψ w) z) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi 0 from hy)] with z hz
      exact ((((hratio.differentiableOn (by norm_num) z hz).differentiableAt
        (isOpen_Ioi.mem_nhds hz)).hasDerivAt).const_mul (A s)).deriv
    rw [he.eq_of_nhds, he.deriv_eq, (hratioDD.hasDerivAt.const_mul (A s)).deriv]
    ring
  have hbase := besqBackwardLaplace_pde (ν := ν) (z := y) hs
  have hbase' : deriv (fun q => B q y) s +
      diffusionGenerator (fun z => 2*z) (fun _ => 2*(ν+1)) (B s) y = 0 := by
    simpa only [B, diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero, add_assoc]
      using hbase
  rw [htime, hsL, hqL]
  change rate * A s * (B s y / ψ y) + A s * (deriv (fun q => B q y) s / ψ y) +
    A s * ((diffusionGenerator (fun z => 2*z) (fun _ => 2*(ν+1)) (B s) y -
      rate * B s y) / ψ y) = 0
  rw [← neg_eq_of_add_eq_zero_left hbase']
  ring

theorem wideBesqBackwardJets_generator {ν rate u T s y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (hs : 0 < besqLaplaceDenom u T s) (hy : 0 < y) :
    (wideBesqBackwardJets hν hr u T).time s (fun _ => y) +
      (wideBesqBackwardJets hν hr u T).partial () s (fun _ => y) *
        wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate) y +
      (wideBesqBackwardJets hν hr u T).secondPartial () () s (fun _ => y) * (2*y) = 0 := by
  let J := wideBesqBackwardJets hν hr u T
  have hmem : (s, scalarPoint y) ∈ wideBesqBackwardDomain u T := ⟨hs, hy⟩
  have ht := (J.hasDerivAt_time s (scalarPoint y) hmem).deriv
  have hp := (hasDerivAt_scalarJet_value J hmem).deriv
  have hpp := scalarJet_deriv_deriv (isOpen_wideBesqBackwardDomain u T) J hmem
  have h := wideBesqBackwardLaplace_pde hν hr hs hy
  simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero] at h
  change deriv (fun q => wideBesqBackwardLaplace ν rate u T q ((scalarPoint y) ())) s + _ = 0 at h
  change deriv (fun q => wideBesqBackwardLaplace ν rate u T q ((scalarPoint y) ())) s = _ at ht
  change deriv (fun z => wideBesqBackwardLaplace ν rate u T s z) y = _ at hp
  change deriv (deriv (wideBesqBackwardLaplace ν rate u T s)) y = _ at hpp
  rw [ht, hp, hpp] at h
  change J.time s (scalarPoint y) +
    J.partial () s (scalarPoint y) * _ +
    J.secondPartial () () s (scalarPoint y) * (2*y) = 0
  linear_combination h

private theorem measurable_inverseBesqWeight {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) :
    Measurable (fun y => (wideBesqWeight ν rate y)⁻¹) := by
  unfold wideBesqWeight
  exact ((contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal.piecewise
    measurableSet_Ici measurable_const).inv

private theorem inverseBesqWeight_of_nonneg {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {y : ℝ} (hy : 0 ≤ y) :
    ((wideBesqWeight ν rate y)⁻¹).toReal = (besselPhi ν rate y)⁻¹ := by
  rw [ENNReal.toReal_inv, wideBesqWeight, ite_eq_left hy,
    ENNReal.toReal_ofReal (besselPhi_pos hν hr hy).le]

private theorem inverseBesqWeight_posfin {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (y : ℝ) : (wideBesqWeight ν rate y)⁻¹ ≠ 0 ∧ (wideBesqWeight ν rate y)⁻¹ ≠ ∞ := by
  by_cases hy : 0 ≤ y
  · rw [wideBesqWeight, ite_eq_left hy]
    exact ⟨ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top,
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (besselPhi_pos hν hr hy)).ne'⟩
  · simp [wideBesqWeight, hy]

private theorem inverseBesqWeight_bound {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (y : ℝ) : (wideBesqWeight ν rate y)⁻¹ ≤
      ENNReal.ofReal (max 1 ((besselPhi ν rate 0)⁻¹)) := by
  by_cases hy : 0 ≤ y
  · rw [wideBesqWeight, ite_eq_left hy,
      ← ENNReal.ofReal_inv_of_pos (besselPhi_pos hν hr hy)]
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (besselPhi_pos hν hr hy)
      (besselPhi_pos hν hr le_rfl)).2
        (besselPhi_monotone hν hr (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy)
        |>.trans (le_max_right _ _))
  · rw [wideBesqWeight, ite_eq_right hy, inv_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

private theorem finite_withDensity_inverseBesqWeight {ν rate : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.withDensity (fun y => (wideBesqWeight ν rate y)⁻¹)) := by
  apply isFiniteMeasure_withDensity
  refine ne_of_lt ((lintegral_mono (inverseBesqWeight_bound hν hr)).trans_lt ?_)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)

private theorem wideBesqTransition_withDensity_inverse {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    (wideBesqTransition ν rate hν t x).withDensity (fun y => (wideBesqWeight ν rate y)⁻¹) =
      ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) / besselPhi ν rate x) •
        besqTransition ν t x := by
  have := growthBesqKernel_finite hν rate t
  let w := wideBesqWeight ν rate
  have hw : Measurable w := by
    unfold w wideBesqWeight
    exact (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal.piecewise
      measurableSet_Ici measurable_const
  have hw0 (z : ℝ) : w z ≠ 0 := ENNReal.inv_ne_top.mp (inverseBesqWeight_posfin hν hr z).2
  have hwtop (z : ℝ) : w z ≠ ∞ := ENNReal.inv_ne_zero.mp (inverseBesqWeight_posfin hν hr z).1
  have hc : (besqGrowth rate t)⁻¹ / w x =
      ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) / besselPhi ν rate x) := by
    unfold besqGrowth w wideBesqWeight
    rw [ite_eq_left hx, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg, ← ENNReal.ofReal_div_of_pos (besselPhi_pos hν hr hx)]
  change ((InterlacingDiffusions.hTransform (growthBesqKernel ν rate t)
    (besqGrowth rate t) w x).withDensity fun y => (w y)⁻¹) = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hw hw _),
    growthBesqKernel_nonneg ν rate t hx]
  have he :
      (fun y : ℝ => (besqGrowth rate t)⁻¹ * w y / w x) =
        (((besqGrowth rate t)⁻¹ / w x) • w) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ac_rfl
  change (((besqTransition ν t x).withDensity
    (fun y : ℝ => (besqGrowth rate t)⁻¹ * w y / w x)).withDensity fun y => (w y)⁻¹) = _
  rw [he, withDensity_smul _ hw, withDensity_smul_measure,
    withDensity_inv_same hw (ae_of_all _ hw0) (ae_of_all _ hwtop), hc]

private theorem ae_nonneg_wideBesqTransition {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    ∀ᵐ y ∂wideBesqTransition ν rate hν t x, 0 ≤ y := by
  by_cases ht : t = 0
  · rw [ht, (wideBesqTransition_semigroup hν hr).1, Kernel.id_apply]
    rw [ae_dirac_eq]
    simpa using hx
  · rw [wideBesqTransition_apply_of_nonneg hν hr hx t (pos_iff_ne_zero.mpr ht), densityOn]
    exact ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono
        fun _ hy => hy.le).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem wideBesqBackwardLaplace_bound {ν rate u T s y : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hu : 0 ≤ u) (hs : s ≤ T) (hy : 0 < y) :
    ‖wideBesqBackwardLaplace ν rate u T s y‖ ≤ Real.exp (rate * T) / besselPhi ν rate 0 := by
  have hp := besselPhi_pos hν hr hy.le
  have h0 := besselPhi_pos hν hr (show 0 ≤ (0 : ℝ) from le_rfl)
  have hm := besselPhi_monotone hν hr (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy.le hy.le
  have hB := besqBackwardLaplace_le_one hν hu hs hy.le
  have hBpos := besqBackwardLaplace_pos ν u T s y
  unfold wideBesqBackwardLaplace
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (div_pos hBpos hp))]
  calc
    _ ≤ Real.exp (rate * T) * (1 / besselPhi ν rate y) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hr))
        (div_le_div_of_nonneg_right hB hp.le) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le h0 hm

private theorem setIntegral_wideBesq_backward {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y)
      (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    {u : ℝ} (hu : 0 ≤ u) (s t : Time) (A : Set ConstructedScalarSample)
    (hA : MeasurableSet[constructedScalarFiltration s] A) :
    let W := fun y => ((wideBesqWeight ν rate y)⁻¹).toReal
    (∫ ω in A, W (X.path (s+t) ω) * Real.exp (-u * X.path (s+t) ω)
      ∂constructedScalarMeasure) =
      ∫ ω in A, Real.exp (-(rate * (t : ℝ))) * W (X.path s ω) *
        besqBackwardLaplace ν u t 0 (X.path s ω) ∂constructedScalarMeasure := by
  let T := s+t
  let W := fun y => ((wideBesqWeight ν rate y)⁻¹).toReal
  let C : ℝ≥0 := ⟨Real.exp (rate * (T : ℝ)) / besselPhi ν rate 0,
    (div_pos (Real.exp_pos _) (besselPhi_pos hν hr le_rfl)).le⟩
  have h := backward_setIntegral_increment_of_conservative X (wideBesq_regularOn hν hr) hAlive
    (wideBesqBackwardJets hν hr u T) (isOpen_wideBesqBackwardDomain u T) s T
    (le_add_of_nonneg_right t.coe_nonneg)
    (fun q hq y hy => ⟨zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2), hy⟩)
    (fun q hq y hy => wideBesqBackwardJets_generator hν hr
      (zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2)) hy)
    C (fun q hq y hy => wideBesqBackwardLaplace_bound hν hr hu hq.2 hy) A hA
  have hPos (q : Time) : ∀ᵐ ω ∂constructedScalarMeasure, 0 < X.path q ω := by
    filter_upwards [hAlive, X.path_mem_before_lifetime] with ω hL hp
    exact hp q (hL ▸ WithTop.coe_lt_top q)
  have hM (q : Time) :=
    ((X.path_adapted q).mono (constructedScalarFiltration.le q)).measurable
  have hF {q : Time} (hq : q ≤ T) :
      Integrable (fun ω => wideBesqBackwardLaplace ν rate u T q (X.path q ω))
        constructedScalarMeasure := by
    refine Integrable.of_bound ?_ (C : ℝ) ?_
    · have htest := (contDiff_besqBackwardLaplace_space ν u T q).continuous.measurable
      unfold wideBesqBackwardLaplace
      exact (measurable_const.mul ((htest.comp (hM q)).div
        ((contDiff_besselPhi hν rate).continuous.measurable.comp (hM q)))).aestronglyMeasurable
    · exact (hPos q).mono (fun ω hy => wideBesqBackwardLaplace_bound hν hr hu
        (by exact_mod_cast hq) hy)
  have he := h.2
  change (∫ ω in A, wideBesqBackwardLaplace ν rate u T T (X.path T ω) -
    wideBesqBackwardLaplace ν rate u T s (X.path s ω) ∂constructedScalarMeasure) = 0 at he
  rw [integral_sub ((hF le_rfl).integrableOn (s := A))
    ((hF (le_add_of_nonneg_right t.coe_nonneg)).integrableOn (s := A)), sub_eq_zero] at he
  have h₁ : (fun ω => wideBesqBackwardLaplace ν rate u T T (X.path T ω)) =ᵐ[
      constructedScalarMeasure.restrict A]
      (fun ω => Real.exp (rate * (T : ℝ)) * (W (X.path T ω) * Real.exp (-u * X.path T ω))) := by
    filter_upwards [ae_restrict_of_ae (hPos T)] with ω hω
    simp only [wideBesqBackwardLaplace, besqBackwardLaplace_terminal, W,
      inverseBesqWeight_of_nonneg hν hr hω.le]
    ring
  have h₂ : (fun ω => wideBesqBackwardLaplace ν rate u T s (X.path s ω)) =ᵐ[
      constructedScalarMeasure.restrict A]
      (fun ω => Real.exp (rate * (T : ℝ)) * (Real.exp (-(rate * (t : ℝ))) * W (X.path s ω) *
        besqBackwardLaplace ν u t 0 (X.path s ω))) := by
    filter_upwards [ae_restrict_of_ae (hPos s)] with ω hω
    simp only [wideBesqBackwardLaplace, W, inverseBesqWeight_of_nonneg hν hr hω.le]
    change _ * (besqBackwardLaplace ν u ((s : ℝ)+(t : ℝ)) s _ / _) = _
    rw [besqBackwardLaplace_shift]
    have hex : Real.exp (rate * (T : ℝ)) * Real.exp (-(rate * (t : ℝ))) =
        Real.exp (rate * (s : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [T]
      ring
    rw [← mul_assoc, ← mul_assoc, hex]
    ring
  rw [integral_congr_ae h₁, integral_congr_ae h₂, integral_const_mul, integral_const_mul] at he
  exact (mul_left_cancel₀ (Real.exp_pos (rate * (T : ℝ))).ne' he)

/-- Conditional laws of the actual constructed wide process, including
arbitrary events in its original Brownian filtration. The inverse
eigenfunction is cancelled only after equality of the weighted measures
has been established. -/
theorem restrict_map_wideBesqInteriorFamily_eq_comp {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y)
      (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (s t : Time) (A : Set ConstructedScalarSample)
    (hA : MeasurableSet[constructedScalarFiltration s] A) :
    (constructedScalarMeasure.restrict A).map (X.path (s+t)) =
      wideBesqTransition ν rate hν t ∘ₘ (constructedScalarMeasure.restrict A).map (X.path s) := by
  let P := constructedScalarMeasure.restrict A
  let μ := P.map (X.path (s+t))
  let η := wideBesqTransition ν rate hν t ∘ₘ P.map (X.path s)
  let W := fun y => (wideBesqWeight ν rate y)⁻¹
  let C := max 1 ((besselPhi ν rate 0)⁻¹)
  let := (wideBesqTransition_semigroup hν hr).2.1 t
  have hm (r : Time) := ((X.path_adapted r).mono (constructedScalarFiltration.le r)).measurable
  have hW : Measurable W := measurable_inverseBesqWeight hν rate
  have hW0 := ae_of_all (μ := μ) (fun y => (inverseBesqWeight_posfin hν hr y).1)
  have hWT := ae_of_all (μ := μ) (fun y => (inverseBesqWeight_posfin hν hr y).2)
  have hW0' := ae_of_all (μ := η) (fun y => (inverseBesqWeight_posfin hν hr y).1)
  have hWT' := ae_of_all (μ := η) (fun y => (inverseBesqWeight_posfin hν hr y).2)
  have hpos (r : Time) : ∀ᵐ ω ∂P, 0 ≤ X.path r ω := by
    apply ae_restrict_of_ae
    filter_upwards [hAlive, X.path_mem_before_lifetime] with ω hL hP
    exact (hP r (hL ▸ WithTop.coe_lt_top r)).le
  have hmap (r : Time) : ∀ᵐ y ∂P.map (X.path r), 0 ≤ y :=
    (ae_map_iff (hm r).aemeasurable measurableSet_Ici).mpr (hpos r)
  have hμ : ∀ᵐ y ∂μ, 0 ≤ y := hmap (s+t)
  have hη : ∀ᵐ y ∂η, 0 ≤ y := Measure.ae_comp_of_ae_ae measurableSet_Ici
    ((hmap s).mono fun y hy => ae_nonneg_wideBesqTransition hν hr hy t)
  have : IsFiniteMeasure (μ.withDensity W) := finite_withDensity_inverseBesqWeight hν hr μ
  have : IsFiniteMeasure (η.withDensity W) := finite_withDensity_inverseBesqWeight hν hr η
  have heq : μ.withDensity W = η.withDensity W := by
    apply measure_eq_of_laplace_nonneg
      (hμ.filter_mono (withDensity_absolutelyContinuous μ W).ae_le)
      (hη.filter_mono (withDensity_absolutelyContinuous η W).ae_le)
    intro u hu
    let E₀ := fun y : ℝ => Real.exp (-u*y)
    let E₁ := besqBackwardLaplace ν u t 0
    let a := Real.exp (-(rate * (t : ℝ)))
    let f := fun y => (W y).toReal * E₀ y
    let g := fun y => a * (W y).toReal * E₁ y
    have ha : 0 < a := Real.exp_pos _
    have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr t.coe_nonneg))
    have hE₀ : Measurable E₀ := by dsimp [E₀]; fun_prop
    have hE₁ : Measurable E₁ := (contDiff_besqBackwardLaplace_space ν u t 0).continuous.measurable
    have hf : Measurable f := hW.ennreal_toReal.mul hE₀
    have hg : Measurable g := (measurable_const.mul hW.ennreal_toReal).mul hE₁
    have hC (z : ℝ) : (W z).toReal ≤ C := by
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (inverseBesqWeight_bound hν hr z)).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left _ _)))
    have hf0 (z : ℝ) : 0 ≤ f z := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hg0 (z : ℝ) : 0 ≤ g z :=
      mul_nonneg (mul_nonneg ha.le ENNReal.toReal_nonneg) (besqBackwardLaplace_pos _ _ _ _ _).le
    have hfi : Integrable (fun ω => f (X.path (s+t) ω)) P := by
      apply Integrable.of_bound (hf.comp (hm _)).aestronglyMeasurable C
      filter_upwards [hpos (s+t)] with ω hω
      change ‖f (X.path (s+t) ω)‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
      exact (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hω))).trans (hC _)
    have hgi : Integrable (fun ω => g (X.path s ω)) P := by
      apply Integrable.of_bound (hg.comp (hm _)).aestronglyMeasurable C
      filter_upwards [hpos s] with ω hω
      change ‖g (X.path s ω)‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
      exact (mul_le_of_le_one_right (mul_nonneg ha.le ENNReal.toReal_nonneg)
        (besqBackwardLaplace_le_one hν hu t.coe_nonneg hω)).trans
        ((mul_le_of_le_one_left ENNReal.toReal_nonneg ha').trans (hC _))
    have hμL : (∫⁻ y, ENNReal.ofReal (E₀ y) ∂μ.withDensity W) =
        ENNReal.ofReal (∫ ω, f (X.path (s+t) ω) ∂P) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal]
      have hpoint (z : ℝ) : W z * ENNReal.ofReal (E₀ z) = ENNReal.ofReal (f z) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (inverseBesqWeight_posfin hν hr z).2]
      have hf' : (W * fun y => ENNReal.ofReal (E₀ y)) = (fun y => ENNReal.ofReal (f y)) :=
        funext hpoint
      rw [hf', lintegral_map hf.ennreal_ofReal (hm _)]
      exact (ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun ω => hf0 _)).symm
    have hηL : (∫⁻ y, ENNReal.ofReal (E₀ y) ∂η.withDensity W) =
        ENNReal.ofReal (∫ ω, g (X.path s ω) ∂P) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal,
        Measure.lintegral_bind (wideBesqTransition ν rate hν t).aemeasurable
          (hW.mul hE₀.ennreal_ofReal).aemeasurable]
      have hpoint :
          (fun y => ∫⁻ z, (W * fun q => ENNReal.ofReal (E₀ q)) z
            ∂wideBesqTransition ν rate hν t y) =ᵐ[P.map (X.path s)]
          (fun y => ENNReal.ofReal (g y)) := by
        filter_upwards [hmap s] with y hy
        rw [← lintegral_withDensity_eq_lintegral_mul _ hW hE₀.ennreal_ofReal,
          wideBesqTransition_withDensity_inverse hν hr hy, lintegral_smul_measure,
          lintegral_besqTransition_laplace_all hν hy hu t,
          ← besqBackwardLaplace_initial hu t, smul_eq_mul,
          ← ENNReal.ofReal_mul (div_nonneg ha.le (besselPhi_pos hν hr hy).le)]
        congr 1
        simp only [g, a, W, E₁, inverseBesqWeight_of_nonneg hν hr hy, div_eq_mul_inv]
      rw [lintegral_congr_ae hpoint, lintegral_map hg.ennreal_ofReal (hm s)]
      exact (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω => hg0 _)).symm
    calc
      _ = ENNReal.ofReal (∫ ω, f (X.path (s+t) ω) ∂P) := hμL
      _ = ENNReal.ofReal (∫ ω, g (X.path s ω) ∂P) :=
        congrArg ENNReal.ofReal (setIntegral_wideBesq_backward hν hr X hAlive hu s t A hA)
      _ = _ := hηL.symm
  change μ = η
  rw [← withDensity_inv_same hW hW0 hWT, heq, withDensity_inv_same hW hW0' hWT']

/-- The explicit wide BESQ semigroup is the law of the original continuous
interior source process in its Brownian filtration. -/
theorem hasMarkovLawIn_wideBesqInteriorFamily {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y)
      (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) :
    HasMarkovLawIn constructedScalarMeasure X.path (wideBesqMarkovSemigroup ν rate hν hr)
      (fun s => constructedScalarFiltration s) := by
  have hm (r : Time) := ((X.path_adapted r).mono (constructedScalarFiltration.le r)).measurable
  refine ⟨constructedScalarMeasure_probability, hm, ?_⟩
  intro s t A D hA hD
  have h := congrArg (fun μ : Measure ℝ => μ D)
    (restrict_map_wideBesqInteriorFamily_eq_comp hν hr X hAlive s t A hA)
  rw [Measure.map_apply (hm (s+t)) hD, Measure.restrict_apply ((hm (s+t)) hD),
    Measure.bind_apply hD (wideBesqTransition ν rate hν t).aemeasurable,
    lintegral_map ((wideBesqTransition ν rate hν t).measurable_coe hD) (hm s)] at h
  simpa only [wideBesqMarkovSemigroup, inter_comm] using h

theorem hasMarkovLaw_wideBesqInteriorFamily {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hr : 0 ≤ rate)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y)
      (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) :
    HasMarkovLaw constructedScalarMeasure X.path (wideBesqMarkovSemigroup ν rate hν hr) := by
  apply (hasMarkovLawIn_wideBesqInteriorFamily hν hr X hAlive).mono
  intro s
  apply iSup_le
  intro r
  exact ((X.path_adapted r.1).measurable.mono (constructedScalarFiltration.mono r.2) le_rfl).comap_le

/-- Actual conservative wide-sense BESQ paths from every positive state,
with their exact transition law in the original Brownian filtration. -/
theorem exists_wideBesq_conservative_interior_family_with_markovLaw
    {ν rate x : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ rate) (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ X : ConstructedBesqInteriorFamily (fun y => 2*y)
        (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) E,
      StronglyAdapted constructedScalarFiltration X.path ∧
      (∀ ω, X.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) ∧
      (∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => X.path t ω) ∧ ∀ t, 0 < X.path t ω) ∧
      HasMarkovLawIn constructedScalarMeasure X.path (wideBesqMarkovSemigroup ν rate hν hr)
        (fun s => constructedScalarFiltration s) := by
  obtain ⟨E, X, ha, h0, hAlive, hPath⟩ :=
    exists_wideBesq_conservative_interior_family hν hr hx
  exact ⟨E, X, ha, h0, hAlive, hPath, hasMarkovLawIn_wideBesqInteriorFamily hν hr X hAlive⟩

end MatrixBMDrift
