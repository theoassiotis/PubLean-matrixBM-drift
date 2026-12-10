module

public import MatrixBMDrift.BesqInteriorConstruction
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscount
public import InterlacingDiffusions.Stochastic.StoppedConditionalMean
public import MatrixBMDrift.MarkovHistory
import Mathlib.Tactic

/-! Backward Laplace tests for the constructed interior BESQ paths, using
compact extensions and stopped Itô identities of class C¹,².
Identification of the path law with the BESQ kernel is a conclusion. 
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- The denominator of the backward BESQ Laplace test. -/
def besqLaplaceDenom (u T s : ℝ) : ℝ := 1 + 2 * u * (T - s)

/-- Exponential-log representation, equal to the usual power formula wherever
its denominator is positive. Values outside that open domain are unused. -/
def besqBackwardLaplace (ν u T s z : ℝ) : ℝ :=
  Real.exp (-(ν + 1) * Real.log (besqLaplaceDenom u T s) -
    u * z / besqLaplaceDenom u T s)

lemma besqBackwardLaplace_eq {ν u T s z : ℝ}
    (hD : 0 < besqLaplaceDenom u T s) :
    besqBackwardLaplace ν u T s z =
      (1 + 2 * u * (T - s)) ^ (-(ν + 1)) *
        Real.exp (-u * z / (1 + 2 * u * (T - s))) := by
  change _ = besqLaplaceDenom u T s ^ (-(ν + 1)) * _
  rw [besqBackwardLaplace, sub_eq_add_neg, Real.exp_add,
    Real.rpow_def_of_pos hD]
  congr 1 <;> dsimp [besqLaplaceDenom] <;> congr 1 <;> ring

lemma besqLaplaceDenom_one_le {u T s : ℝ} (hu : 0 ≤ u) (hs : s ≤ T) :
    1 ≤ besqLaplaceDenom u T s := by
  dsimp [besqLaplaceDenom]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hs)]

lemma besqBackwardLaplace_pos (ν u T s z : ℝ) :
    0 < besqBackwardLaplace ν u T s z := Real.exp_pos _

lemma besqBackwardLaplace_le_one {ν u T s z : ℝ}
    (hν : 0 ≤ ν) (hu : 0 ≤ u) (hs : s ≤ T) (hz : 0 ≤ z) :
    besqBackwardLaplace ν u T s z ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hD := besqLaplaceDenom_one_le hu hs
  have hl : 0 ≤ Real.log (besqLaplaceDenom u T s) := Real.log_nonneg hD
  have hd : 0 ≤ u * z / besqLaplaceDenom u T s := by positivity
  nlinarith [mul_nonneg (show 0 ≤ ν + 1 by linarith) hl]

lemma besqBackwardLaplace_terminal (ν u T z : ℝ) :
    besqBackwardLaplace ν u T T z = Real.exp (-u * z) := by
  simp [besqBackwardLaplace, besqLaplaceDenom]

lemma hasDerivAt_besqBackwardLaplace_space (ν u T s z : ℝ) :
    HasDerivAt (besqBackwardLaplace ν u T s)
      (-(u / besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s z) z := by
  convert (((hasDerivAt_const z (-(ν+1) * Real.log (besqLaplaceDenom u T s))).sub
    (((hasDerivAt_id z).const_mul u).div_const (besqLaplaceDenom u T s))).exp) using 1
  · rfl
  · dsimp [besqBackwardLaplace]
    ring

lemma hasDerivAt_besqBackwardLaplace_space' (ν u T s z : ℝ) :
    HasDerivAt (fun y => -(u / besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s y)
      ((u / besqLaplaceDenom u T s)^2 * besqBackwardLaplace ν u T s z) z := by
  convert (hasDerivAt_besqBackwardLaplace_space ν u T s z).const_mul
    (-(u / besqLaplaceDenom u T s)) using 1; ring

lemma hasDerivAt_besqBackwardLaplace_time {ν u T s z : ℝ}
    (hD : 0 < besqLaplaceDenom u T s) :
    HasDerivAt (fun r => besqBackwardLaplace ν u T r z)
      ((2*u*(ν+1)/besqLaplaceDenom u T s -
        2*u^2*z/(besqLaplaceDenom u T s)^2) * besqBackwardLaplace ν u T s z) s := by
  have hd : HasDerivAt (besqLaplaceDenom u T) (-2*u) s := by
    change HasDerivAt (fun r => 1+2*u*(T-r)) (-2*u) s
    convert (((hasDerivAt_id s).const_sub T).const_mul (2*u)).const_add 1 using 1
    · funext r; simp only [Function.id_def]
    · ring
  have h := (((hd.log hD.ne').const_mul (-(ν+1))).sub
    ((hasDerivAt_const s (u*z)).div hd hD.ne')).exp
  convert h using 1
  · rfl
  · dsimp [besqBackwardLaplace]
    ring

/-- The exact backward equation for generator `2*z*∂zz + 2*(ν+1)*∂z`. -/
theorem besqBackwardLaplace_pde {ν u T s z : ℝ}
    (hD : 0 < besqLaplaceDenom u T s) :
    deriv (fun r => besqBackwardLaplace ν u T r z) s +
      2*z * deriv (deriv (besqBackwardLaplace ν u T s)) z +
      2*(ν+1) * deriv (besqBackwardLaplace ν u T s) z = 0 := by
  have hd : deriv (besqBackwardLaplace ν u T s) =
      fun y => -(u/besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s y :=
    funext fun y => (hasDerivAt_besqBackwardLaplace_space ν u T s y).deriv
  rw [(hasDerivAt_besqBackwardLaplace_time hD).deriv, hd,
    (hasDerivAt_besqBackwardLaplace_space' ν u T s z).deriv]
  field_simp
  ring

/-- The open time-space domain on which the true backward test is smooth. -/
def besqBackwardDomain (u T : ℝ) : Set (ℝ × (Unit → ℝ)) :=
  {p | 0 < besqLaplaceDenom u T p.1}

lemma isOpen_besqBackwardDomain (u T : ℝ) : IsOpen (besqBackwardDomain u T) := by
  apply isOpen_lt continuous_const
  dsimp [besqLaplaceDenom]
  fun_prop

/-- Explicit separate C¹,² jets of the genuine backward test. -/
def besqBackwardJets (ν u T : ℝ) :
    Analysis.C12JetsOn (besqBackwardDomain u T)
      (fun s z => besqBackwardLaplace ν u T s (z ())) := by
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let D := fun p : ℝ × (Unit → ℝ) => besqLaplaceDenom u T p.1
  have hD : Continuous D := by dsimp [D, besqLaplaceDenom]; fun_prop
  have hDn : ∀ p ∈ besqBackwardDomain u T, D p ≠ 0 := fun p hp => ne_of_gt hp
  have hz : Continuous (fun p : ℝ × (Unit → ℝ) => p.2 ()) :=
    (continuous_apply ()).comp continuous_snd
  have hF : ContinuousOn (fun p : ℝ × (Unit → ℝ) =>
      besqBackwardLaplace ν u T p.1 (p.2 ())) (besqBackwardDomain u T) := by
    apply Real.continuous_exp.comp_continuousOn
    exact ((continuousOn_const.mul (hD.continuousOn.log hDn)).sub
      ((continuousOn_const.mul hz.continuousOn).div hD.continuousOn hDn))
  have hr : ContinuousOn (fun p => u / D p) (besqBackwardDomain u T) :=
    continuousOn_const.div hD.continuousOn hDn
  refine {
    time := fun s z => (2*u*(ν+1)/besqLaplaceDenom u T s -
      2*u^2*z ()/(besqLaplaceDenom u T s)^2) * besqBackwardLaplace ν u T s (z ())
    space := fun s z => (-(u/besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s (z ())) • e
    hessian := fun s z => ((u/besqLaplaceDenom u T s)^2 * besqBackwardLaplace ν u T s (z ())) • e.smulRight e
    continuous_value := hF
    continuous_time := ?_
    continuous_space := (hr.neg.mul hF).smul continuousOn_const
    continuous_hessian := ((hr.pow 2).mul hF).smul continuousOn_const
    hasDerivAt_time := fun s z hp => hasDerivAt_besqBackwardLaplace_time hp
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · exact ((continuousOn_const.div hD.continuousOn hDn).sub
      ((continuousOn_const.mul hz.continuousOn).div (hD.continuousOn.pow 2)
        (fun p hp => pow_ne_zero _ (hDn p hp)))).mul hF
  · intro s z _
    have h := (hasDerivAt_besqBackwardLaplace_space ν u T s (z ())).hasFDerivAt.comp z e.hasFDerivAt
    convert h using 1
    · rfl
    · ext v
      change (-(u/besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s (z ())) * v () =
        v () * (-(u/besqLaplaceDenom u T s) * besqBackwardLaplace ν u T s (z ()))
      ring
  · intro s z _
    have h := ((hasDerivAt_besqBackwardLaplace_space' ν u T s (z ())).hasFDerivAt.comp
      z e.hasFDerivAt).smul_const e
    convert h using 1
    · rfl
    · ext v w
      change ((u/besqLaplaceDenom u T s)^2 * besqBackwardLaplace ν u T s (z ())) *
        (v () * w ()) =
        (v () * ((u/besqLaplaceDenom u T s)^2 * besqBackwardLaplace ν u T s (z ()))) * w ()
      ring

section LocalBackwardMean
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l r x : ℝ} {H : ℝ≥0}

/-- A local backward solution has its initial mean at every deterministic
truncation of the actual compact exit. The global extension and martingale
are constructed by the pinned C¹,² theorem. -/
theorem backward_mean_prefix_local
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l r x H)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hH : 0 < H) (hlx : l < x) (hxr : x < r)
    (ha : ∀ z ∈ Icc l r, 0 ≤ a z)
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U) (t : ℝ≥0) (ht : t ≤ H)
    (hcarrier : scalarTimeSpaceCarrier l r t ⊆ U)
    (hgen : ∀ s ∈ Icc (0 : ℝ) t, ∀ y ∈ Icc l r,
      J.time s (fun _ => y) + J.partial () s (fun _ => y) * b y +
        J.secondPartial () () s (fun _ => y) * a y = 0) :
    Integrable (fun ω => F (min t (scalarInteriorExit S.path l r H ω))
      (fun _ => S.path (min t (scalarInteriorExit S.path l r H ω)) ω)) P ∧
    (∫ ω, F (min t (scalarInteriorExit S.path l r H ω))
      (fun _ => S.path (min t (scalarInteriorExit S.path l r H ω)) ω) ∂P) = F 0 (fun _ => x) := by
  obtain ⟨L⟩ := J.exists_extension hU (scalarTimeSpaceCarrier_compact l r t) hcarrier
  obtain ⟨C₁,C₂,h₁,h₂⟩ := L.bounded_partials
  obtain ⟨M,hMm,hMc,hM0,hrep⟩ := S.exit_c12_ito_representation C hC hH hlx hxr ha
    L.jets C₁ C₂ h₁ h₂
  obtain ⟨hMi,hmean⟩ := continuous_martingale_closed_exit_prefix_mean ℱ
    (scalarInteriorSensor S.path l r) (scalarInteriorSensor_adapted ℱ S.path l r S.adapted)
    (Eventually.of_forall fun ω => scalarInteriorSensor_continuous S.path l r ω (S.continuous_path ω))
    M hMm hMc H t ht
  let τ := fun ω => min t (scalarInteriorExit S.path l r H ω)
  change Integrable (fun ω => M (τ ω) ω) P at hMi
  change (∫ ω, M (τ ω) ω ∂P) = ∫ ω, M 0 ω ∂P at hmean
  have hmean0 : (∫ ω, M (τ ω) ω ∂P) = 0 := by
    rw [hmean, integral_congr_ae hM0, integral_zero]
  have hegen (s : ℝ≥0) (y : ℝ) (hs : s ≤ t) (hy : y ∈ Icc l r) :
      scalarC12Generator L.jets a b s y = 0 := by
    have hp := L.subset_neighborhood (mem_scalarTimeSpaceCarrier l r y t s hs hy)
    have h₀ := L.eqOn_time hp
    have h₁ := congrArg (fun A : (Unit → ℝ) →L[ℝ] ℝ => A (Pi.single () 1)) (L.eqOn_space hp)
    have h₂ := congrArg (fun A : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
      A (Pi.single () 1) (Pi.single () 1)) (L.eqOn_hessian hp)
    change L.jets.time s (fun _ => y) = J.time s (fun _ => y) at h₀
    change L.jets.partial () s (fun _ => y) = J.partial () s (fun _ => y) at h₁
    change L.jets.secondPartial () () s (fun _ => y) = J.secondPartial () () s (fun _ => y) at h₂
    rw [scalarC12Generator, h₀, h₁, h₂]
    exact hgen s ⟨s.coe_nonneg, by exact_mod_cast hs⟩ y hy
  have heq : (fun ω => F (τ ω) (fun _ => S.path (τ ω) ω)) =ᵐ[P]
      (fun ω => M (τ ω) ω + F 0 (fun _ => x)) := by
    filter_upwards [hrep] with ω hh
    have hτ : τ ω ≤ scalarInteriorExit S.path l r H ω := min_le_right _ _
    have hτt : τ ω ≤ t := min_le_left _ _
    have hi : (∫ s in Ioc (0 : ℝ) (τ ω : ℝ),
        scalarC12Generator L.jets a b s.toNNReal (S.path s.toNNReal ω)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      have hsc : s.toNNReal ≤ scalarInteriorExit S.path l r H ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hτ
      exact hegen s.toNNReal _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hτt)
        (S.prefix_bounds hH hlx hxr ω hsc)
    have h := hh (τ ω) hτ
    rw [hi, add_zero] at h
    have hv := L.eqOn_value (L.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l r _ t (τ ω) hτt (S.prefix_bounds hH hlx hxr ω hτ)))
    have h0 := L.eqOn_value (L.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l r x t 0 bot_le ⟨hlx.le,hxr.le⟩))
    change L.value (τ ω) (fun _ => S.path (τ ω) ω) = F (τ ω) (fun _ => S.path (τ ω) ω) at hv
    change L.value 0 (fun _ => x) = F 0 (fun _ => x) at h0
    rw [hv,h0] at h
    linarith only [h]
  refine ⟨(hMi.add (integrable_const _)).congr heq.symm, ?_⟩
  change (∫ ω, F (τ ω) (fun _ => S.path (τ ω) ω) ∂P) = _
  rw [integral_congr_ae heq, integral_add hMi (integrable_const _), hmean0]
  simp

/-- Conditional stopped backward increments, on the original Brownian past.
All martingale inputs are produced by the source C¹,² Itô theorem. -/
theorem backward_increment_prefix_local
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l r x H)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hH : 0 < H) (hlx : l < x) (hxr : x < r)
    (ha : ∀ z ∈ Icc l r, 0 ≤ a z)
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U) (s t : ℝ≥0) (hst : s ≤ t)
    (hcarrier : scalarTimeSpaceCarrier l r t ⊆ U)
    (hgen : ∀ v ∈ Icc (0 : ℝ) t, ∀ y ∈ Icc l r,
      J.time v (fun _ => y) + J.partial () v (fun _ => y) * b y +
        J.secondPartial () () v (fun _ => y) * a y = 0)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let τ v ω := min v (scalarInteriorExit S.path l r H ω)
    Integrable (fun ω => F (τ t ω) (fun _ => S.path (τ t ω) ω) -
      F (τ s ω) (fun _ => S.path (τ s ω) ω)) P ∧
    (∫ ω in A, F (τ t ω) (fun _ => S.path (τ t ω) ω) -
      F (τ s ω) (fun _ => S.path (τ s ω) ω) ∂P) = 0 := by
  let τ := fun v ω => min v (scalarInteriorExit S.path l r H ω)
  obtain ⟨L⟩ := J.exists_extension hU (scalarTimeSpaceCarrier_compact l r t) hcarrier
  obtain ⟨C₁,C₂,h₁,h₂⟩ := L.bounded_partials
  obtain ⟨M,hMm,hMc,hM0,hrep⟩ := S.exit_c12_ito_representation C hC hH hlx hxr ha
    L.jets C₁ C₂ h₁ h₂
  have hegen (v : ℝ≥0) (y : ℝ) (hv : v ≤ t) (hy : y ∈ Icc l r) :
      scalarC12Generator L.jets a b v y = 0 := by
    have hp := L.subset_neighborhood (mem_scalarTimeSpaceCarrier l r y t v hv hy)
    have h₀ := L.eqOn_time hp
    have h₁ := congrArg (fun Q : (Unit → ℝ) →L[ℝ] ℝ => Q (Pi.single () 1)) (L.eqOn_space hp)
    have h₂ := congrArg (fun Q : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
      Q (Pi.single () 1) (Pi.single () 1)) (L.eqOn_hessian hp)
    change L.jets.time v (fun _ => y) = J.time v (fun _ => y) at h₀
    change L.jets.partial () v (fun _ => y) = J.partial () v (fun _ => y) at h₁
    change L.jets.secondPartial () () v (fun _ => y) = J.secondPartial () () v (fun _ => y) at h₂
    rw [scalarC12Generator,h₀,h₁,h₂]
    exact hgen v ⟨v.coe_nonneg, by exact_mod_cast hv⟩ y hy
  have heq : ∀ᵐ ω ∂P, ∀ v ≤ t,
      F (τ v ω) (fun _ => S.path (τ v ω) ω) - F 0 (fun _ => x) = M (τ v ω) ω := by
    filter_upwards [hrep] with ω hh v hv
    have hc : τ v ω ≤ scalarInteriorExit S.path l r H ω := min_le_right _ _
    have hvt : τ v ω ≤ t := (min_le_left _ _).trans hv
    have hi : (∫ q in Ioc (0 : ℝ) (τ v ω : ℝ),
        scalarC12Generator L.jets a b q.toNNReal (S.path q.toNNReal ω)) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro q hq
      have hqc : q.toNNReal ≤ scalarInteriorExit S.path l r H ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hc
      exact hegen q.toNNReal _ ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hvt)
        (S.prefix_bounds hH hlx hxr ω hqc)
    have h := hh (τ v ω) hc
    rw [hi,add_zero] at h
    have hv' := L.eqOn_value (L.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l r _ t (τ v ω) hvt (S.prefix_bounds hH hlx hxr ω hc)))
    have h0 := L.eqOn_value (L.subset_neighborhood
      (mem_scalarTimeSpaceCarrier l r x t 0 bot_le ⟨hlx.le,hxr.le⟩))
    change L.value (τ v ω) (fun _ => S.path (τ v ω) ω) = F (τ v ω) (fun _ => S.path (τ v ω) ω) at hv'
    change L.value 0 (fun _ => x) = F 0 (fun _ => x) at h0
    rwa [hv',h0] at h
  have hm := continuous_martingale_closed_exit_prefix_setIntegral_increment_zero ℱ
    (scalarInteriorSensor S.path l r) (scalarInteriorSensor_adapted ℱ S.path l r S.adapted)
    (ae_of_all _ fun ω => scalarInteriorSensor_continuous S.path l r ω (S.continuous_path ω))
    M hMm hMc H s t hst A hA
  have he : (fun ω => F (τ t ω) (fun _ => S.path (τ t ω) ω) -
      F (τ s ω) (fun _ => S.path (τ s ω) ω)) =ᵐ[P]
      (fun ω => M (τ t ω) ω - M (τ s ω) ω) := by
    filter_upwards [heq] with ω hh
    linarith only [hh t le_rfl, hh s hst]
  exact ⟨hm.1.congr he.symm, (integral_congr_ae (ae_restrict_of_ae he)).trans hm.2⟩

end LocalBackwardMean

lemma besqBackwardJets_generator (ν u T s y : ℝ) :
    (besqBackwardJets ν u T).time s (fun _ => y) +
      (besqBackwardJets ν u T).partial () s (fun _ => y) * (2*(ν+1)) +
      (besqBackwardJets ν u T).secondPartial () () s (fun _ => y) * (2*y) = 0 := by
  simp only [besqBackwardJets, Analysis.C12JetsOn.partial, Analysis.C12JetsOn.secondPartial,
    _root_.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  field_simp
  ring

lemma besqBackward_carrier_subset {u : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) (l r : ℝ) :
    scalarTimeSpaceCarrier l r T ⊆ besqBackwardDomain u T := by
  rintro p ⟨q, hq, rfl⟩
  exact zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.1.2)

/-- The exact backward Laplace identity on a source BESQ compact prefix,
including its terminal integrability. -/
theorem besq_backward_mean_prefix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {ν l r x : ℝ} {H : ℝ≥0}
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*(2*z)))
      (fun _ => 2*(ν+1)) l r x H)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (hH : 0 < H) (hlx : l < x) (hxr : x < r) (hl : 0 ≤ l)
    {u : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) (hT : T ≤ H) :
    Integrable (fun ω => besqBackwardLaplace ν u T
      (min T (scalarInteriorExit S.path l r H ω))
      (S.path (min T (scalarInteriorExit S.path l r H ω)) ω)) P ∧
    (∫ ω, besqBackwardLaplace ν u T (min T (scalarInteriorExit S.path l r H ω))
      (S.path (min T (scalarInteriorExit S.path l r H ω)) ω) ∂P) =
        besqBackwardLaplace ν u T 0 x := by
  exact backward_mean_prefix_local S C hC hH hlx hxr
    (fun y hy => mul_nonneg (by norm_num) (hl.trans hy.1))
    (besqBackwardJets ν u T) (isOpen_besqBackwardDomain u T) T hT
    (besqBackward_carrier_subset hu T l r)
    (fun s _ y _ => besqBackwardJets_generator ν u T s y)

/-- Infinite lifetime removes the actual compact clocks. Thus every
constructed interior BESQ family has the ordinary BESQ Laplace marginal. -/
theorem integral_besqInteriorFamily_laplace {ν x : ℝ} (hν : 0 ≤ ν)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    {u : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) :
    Integrable (fun ω => Real.exp (-u * X.path T ω)) constructedScalarMeasure ∧
    (∫ ω, Real.exp (-u * X.path T ω) ∂constructedScalarMeasure) =
      besqBackwardLaplace ν u T 0 x := by
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers T
  let k := fun n : ℕ => n+N
  let τ := fun n ω => min T (X.clock (k n) ω)
  let G := fun n ω => besqBackwardLaplace ν u T (τ n ω)
    ((X.prefix_data (k n)).path (τ n ω) ω)
  have hl (n : ℕ) : 0 ≤ E.lower n := by
    exact (E.inside n ⟨le_rfl, (E.lower_initial n).le.trans (E.upper_initial n).le⟩).le
  have hMean (n : ℕ) : Integrable (G n) constructedScalarMeasure ∧
      (∫ ω, G n ω ∂constructedScalarMeasure) = besqBackwardLaplace ν u T 0 x := by
    exact besq_backward_mean_prefix (X.prefix_data (k n)) (X.noise_cap (k n))
      (X.noise_bound (k n)) (scalarInteriorHorizon_pos (k n))
      (E.lower_initial (k n)) (E.upper_initial (k n)) (hl (k n)) hu T
      (hN.le.trans (scalarInteriorHorizon_monotone (by dsimp [k]; omega)))
  have hCover : ∀ᵐ ω ∂constructedScalarMeasure, ∀ᶠ n in atTop, T < X.clock (k n) ω := by
    filter_upwards [X.consistency_event,hAlive] with ω hC hA
    obtain ⟨M,hM⟩ := (X.clock_lt_lifetime_coverage ω T).mp (hA ▸ WithTop.coe_lt_top T)
    filter_upwards [eventually_ge_atTop M] with n hn
    exact hM.trans_le (hC M (k n) (by dsimp [k]; omega)).1
  have hBound (n : ℕ) : ∀ ω, ‖G n ω‖ ≤ 1 := by
    intro ω
    have hstop : τ n ω ≤ X.clock (k n) ω := min_le_right _ _
    have hy := E.inside (k n) ((X.prefix_data (k n)).prefix_bounds
      (scalarInteriorHorizon_pos (k n)) (E.lower_initial (k n)) (E.upper_initial (k n)) ω hstop)
    rw [Real.norm_eq_abs, abs_of_pos (besqBackwardLaplace_pos _ _ _ _ _)]
    exact besqBackwardLaplace_le_one hν hu
      (by exact_mod_cast (min_le_left T (X.clock (k n) ω))) hy.le
  have hLim : Tendsto (fun n => ∫ ω, G n ω ∂constructedScalarMeasure) atTop
      (𝓝 (∫ ω, Real.exp (-u * X.path T ω) ∂constructedScalarMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun n => (hMean n).1.aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ (hBound n)
    · filter_upwards [hCover,X.path_prefix] with ω hSurv hp
      apply tendsto_const_nhds.congr'
      filter_upwards [hSurv] with n hn
      dsimp only [G,τ]
      rw [min_eq_left hn.le, ← hp (k n) T hn.le, besqBackwardLaplace_terminal]
  have hPos : ∀ᵐ ω ∂constructedScalarMeasure, 0 ≤ X.path T ω := by
    filter_upwards [hAlive,X.path_mem_before_lifetime] with ω hA hp
    exact (hp T (hA ▸ WithTop.coe_lt_top T)).le
  have hm : Measurable (fun ω => Real.exp (-u * X.path T ω)) := by
    have hx := ((X.path_adapted T).mono (constructedScalarFiltration.le T)).measurable
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hx)
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable 1 ?_, ?_⟩
  · filter_upwards [hPos] with ω hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hp)
  · have heq : (fun n => ∫ ω, G n ω ∂constructedScalarMeasure) =
        fun _ => besqBackwardLaplace ν u T 0 x := funext fun n => (hMean n).2
    rw [heq] at hLim
    exact tendsto_nhds_unique hLim tendsto_const_nhds

lemma besqBackwardLaplace_initial {ν u x : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) :
    besqBackwardLaplace ν u T 0 x =
      (1+2*(T:ℝ)*u)^(-ν-1) * Real.exp (-x*u/(1+2*(T:ℝ)*u)) := by
  rw [besqBackwardLaplace_eq (zero_lt_one.trans_le
    (besqLaplaceDenom_one_le hu T.coe_nonneg))]
  rw [show 1+2*u*((T:ℝ)-0)=1+2*(T:ℝ)*u by ring,
    show -(ν+1) = -ν-1 by ring, show -u*x = -x*u by ring]

/-- Identification of every ordinary one-time marginal of a conservative
constructed interior BESQ family with the explicit BESQ Markov kernel. -/
theorem map_besqInteriorFamily_eq_besqTransition {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) (T : ℝ≥0) :
    Measure.map (X.path T) constructedScalarMeasure = besqTransition ν T x := by
  have hm := ((X.path_adapted T).mono (constructedScalarFiltration.le T)).measurable
  have hPos : ∀ᵐ ω ∂constructedScalarMeasure, 0 ≤ X.path T ω := by
    filter_upwards [hAlive,X.path_mem_before_lifetime] with ω hA hp
    exact (hp T (hA ▸ WithTop.coe_lt_top T)).le
  have := isMarkovKernel_besqTransition hν T
  apply measure_eq_of_laplace_nonneg
    ((ae_map_iff hm.aemeasurable measurableSet_Ici).mpr hPos)
    (ae_nonneg_besqTransition hν hx T)
  intro u hu
  obtain ⟨hi,he⟩ := integral_besqInteriorFamily_laplace hν X hAlive hu T
  rw [lintegral_map (by fun_prop) hm,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun ω => (Real.exp_pos _).le)),
    he, besqBackwardLaplace_initial hu T, lintegral_besqTransition_laplace_all hν hx hu T]

/-- The constructed ordinary interior path marginal has the actual BESQ
Lebesgue density at every strictly positive time. -/
theorem besqInteriorFamily_hasDensity {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (T : ℝ≥0) (hT : 0 < T) :
    HasDensityOn (Measure.map (X.path T) constructedScalarMeasure) volume (Ioi 0)
      (besqDensity ν T x) := by
  rw [map_besqInteriorFamily_eq_besqTransition hν hx X hAlive T]
  exact hasDensityOn_besqTransition hν hx T hT

/-- Construction and identification together for every strictly positive
start, with no path-law premise. This does not assert the Markov property. -/
theorem exists_besq_conservative_interior_family_with_marginals
    {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E,
      StronglyAdapted constructedScalarFiltration X.path ∧
      (∀ ω, X.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) ∧
      (∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => X.path t ω) ∧ ∀ t, 0 < X.path t ω) ∧
      ∀ T, Measure.map (X.path T) constructedScalarMeasure =
        (besqMarkovSemigroup ν hν).kernel T x := by
  obtain ⟨E,X,ha,h0,hAlive,hPath⟩ := exists_besq_conservative_interior_family hν hx
  exact ⟨E,X,ha,h0,hAlive,hPath,
    fun T => map_besqInteriorFamily_eq_besqTransition hν hx.le X hAlive T⟩

section ConservativeBackward
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}

/-- A uniformly bounded local backward solution has zero conditional
increment along the ordinary conservative interior path. This generic
consumer constructs compact jet extensions and removes actual exit clocks.
It does not assume any transition law or martingale problem. -/
theorem backward_setIntegral_increment_of_conservative
    (X : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (hAlive : ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U) (s t : ℝ≥0) (hst : s ≤ t)
    (hDomain : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I, (q,fun _ => y) ∈ U)
    (hgen : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I,
      J.time q (fun _ => y) + J.partial () q (fun _ => y) * b y +
        J.secondPartial () () q (fun _ => y) * a y = 0)
    (C : ℝ≥0) (hbound : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I, ‖F q (fun _ => y)‖ ≤ (C : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => F t (fun _ => X.path t ω) - F s (fun _ => X.path s ω)) P ∧
    (∫ ω in A, F t (fun _ => X.path t ω) - F s (fun _ => X.path s ω) ∂P) = 0 := by
  let τ := fun n v ω => min v (X.clock n ω)
  let G := fun n ω => F (τ n t ω) (fun _ => (X.prefix_data n).path (τ n t ω) ω) -
    F (τ n s ω) (fun _ => (X.prefix_data n).path (τ n s ω) ω)
  let V := fun ω => F t (fun _ => X.path t ω) - F s (fun _ => X.path s ω)
  have hMean (n : ℕ) : Integrable (G n) P ∧ (∫ ω in A, G n ω ∂P) = 0 := by
    apply backward_increment_prefix_local (X.prefix_data n) (X.noise_cap n) (X.noise_bound n)
      (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
      (fun y hy => (R.positive y (E.inside n hy)).le) J hU s t hst
    · rintro p ⟨q,hq,rfl⟩
      exact hDomain q.1 hq.1 q.2 (E.inside n hq.2)
    · exact fun q hq y hy => hgen q hq y (E.inside n hy)
    · exact hA
  have hBound (n : ℕ) : ∀ ω, ‖G n ω‖ ≤ 2*(C : ℝ) := by
    intro ω
    have hv (v : ℝ≥0) (hvt : v ≤ t) :
        ‖F (τ n v ω) (fun _ => (X.prefix_data n).path (τ n v ω) ω)‖ ≤ (C : ℝ) := by
      apply hbound _ ⟨(τ n v ω).coe_nonneg, by exact_mod_cast (min_le_left v (X.clock n ω)).trans hvt⟩
      exact E.inside n ((X.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
        (E.lower_initial n) (E.upper_initial n) ω (min_le_right _ _))
    exact (norm_sub_le _ _).trans (by linarith [hv t le_rfl, hv s hst])
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, t < X.clock n ω := by
    filter_upwards [X.consistency_event,hAlive] with ω hC hL
    obtain ⟨N,hN⟩ := (X.clock_lt_lifetime_coverage ω t).mp (hL ▸ WithTop.coe_lt_top t)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (hC N n hn).1
  have hTend : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hCover,X.path_prefix] with ω hC hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hC] with n hn
    dsimp [G,V,τ]
    rw [min_eq_left hn.le, min_eq_left (hst.trans hn.le),
      ← hp n t hn.le, ← hp n s (hst.trans hn.le)]
  have hm : AEStronglyMeasurable V P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMean n).1.aestronglyMeasurable) hTend
  have hVB : ∀ᵐ ω ∂P, ‖V ω‖ ≤ 2*(C : ℝ) := by
    filter_upwards [hAlive,X.path_mem_before_lifetime] with ω hL hp
    have hv (v : ℝ≥0) (hv : v ≤ t) : ‖F v (fun _ => X.path v ω)‖ ≤ (C : ℝ) :=
      hbound v ⟨v.coe_nonneg, by exact_mod_cast hv⟩ _ (hp v (hL ▸ WithTop.coe_lt_top v))
    exact (norm_sub_le _ _).trans (by linarith [hv t le_rfl, hv s hst])
  refine ⟨Integrable.of_bound hm (2*(C : ℝ)) hVB, ?_⟩
  have hLim : Tendsto (fun n => ∫ ω in A, G n ω ∂P) atTop (𝓝 (∫ ω in A, V ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*(C : ℝ))
    · exact fun n => (hMean n).1.integrableOn.aestronglyMeasurable
    · exact integrableOn_const (measure_lt_top P A).ne
    · exact fun n => ae_of_all _ (hBound n)
    · exact ae_restrict_of_ae hTend
  have heq : (fun n => ∫ ω in A, G n ω ∂P) = fun _ => (0 : ℝ) := funext fun n => (hMean n).2
  rw [heq] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

/-- The unconditional terminal form of the generic conservative backward
consumer, convenient for a bounded eigenfunction or quotient test. -/
theorem backward_integral_eq_initial_of_conservative
    (X : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (R : ScalarDiffusionRegularOn a b I)
    (hAlive : ∀ᵐ ω ∂P, X.lifetime ω = ⊤)
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U) (t : ℝ≥0)
    (hDomain : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I, (q,fun _ => y) ∈ U)
    (hgen : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I,
      J.time q (fun _ => y) + J.partial () q (fun _ => y) * b y +
        J.secondPartial () () q (fun _ => y) * a y = 0)
    (C : ℝ≥0) (hbound : ∀ q ∈ Icc (0 : ℝ) t, ∀ y ∈ I, ‖F q (fun _ => y)‖ ≤ (C : ℝ)) :
    Integrable (fun ω => F t (fun _ => X.path t ω)) P ∧
    (∫ ω, F t (fun _ => X.path t ω) ∂P) = F 0 (fun _ => x) := by
  have h := backward_setIntegral_increment_of_conservative X R hAlive J hU 0 t bot_le
    hDomain hgen C hbound univ MeasurableSet.univ
  simp only [X.path_initial, Measure.restrict_univ, NNReal.coe_zero] at h
  have hi : Integrable (fun ω => F t (fun _ => X.path t ω)) P := by
    apply (h.1.add (integrable_const (F 0 (fun _ => x)))).congr
    exact ae_of_all _ fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨hi, ?_⟩
  have he := integral_sub hi (integrable_const (F 0 (fun _ => x)))
  simp only [integral_const, probReal_univ, one_smul] at he
  linarith only [he,h.2]

end ConservativeBackward

lemma besqBackwardLaplace_shift (ν u s t z : ℝ) :
    besqBackwardLaplace ν u (s+t) s z = besqBackwardLaplace ν u t 0 z := by
  simp only [besqBackwardLaplace,besqLaplaceDenom,add_sub_cancel_left,sub_zero]

/-- Conditional Laplace identity on every event in the actual Brownian
past; clocks are removed and the path is the ordinary constructed path. -/
theorem setIntegral_besqInteriorFamily_laplace {ν x : ℝ} (hν : 0 ≤ ν)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    {u : ℝ} (hu : 0 ≤ u) (s t : ℝ≥0) (A : Set ConstructedScalarSample)
    (hA : MeasurableSet[constructedScalarFiltration s] A) :
    Integrable (fun ω => besqBackwardLaplace ν u t 0 (X.path s ω)) constructedScalarMeasure ∧
    (∫ ω in A, Real.exp (-u * X.path (s+t) ω) ∂constructedScalarMeasure) =
      ∫ ω in A, besqBackwardLaplace ν u t 0 (X.path s ω) ∂constructedScalarMeasure := by
  have h := backward_setIntegral_increment_of_conservative X (besq_regularOn ν) hAlive
    (besqBackwardJets ν u (s+t)) (isOpen_besqBackwardDomain u (s+t)) s (s+t)
    (le_add_of_nonneg_right t.coe_nonneg)
    (fun q hq y _ => zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2))
    (fun q _ y _ => besqBackwardJets_generator ν u (s+t) q y)
    1 (fun q hq y hy => by
      rw [Real.norm_eq_abs, abs_of_pos (besqBackwardLaplace_pos _ _ _ _ _)]
      exact besqBackwardLaplace_le_one hν hu hq.2 hy.le) A hA
  simp only [besqBackwardLaplace_terminal, NNReal.coe_add, besqBackwardLaplace_shift] at h
  have hInt := (integral_besqInteriorFamily_laplace hν X hAlive hu (s+t)).1
  have hSecond : Integrable (fun ω => besqBackwardLaplace ν u t 0 (X.path s ω))
      constructedScalarMeasure := by
    apply (hInt.sub h.1).congr
    exact ae_of_all _ fun ω => by dsimp only [Pi.sub_apply]; ring
  refine ⟨hSecond, ?_⟩
  have hh := integral_sub (μ := constructedScalarMeasure.restrict A) hInt.integrableOn hSecond.integrableOn
  linarith only [h.2, hh]

/-- Conditional transition measure for the ordinary constructed path,
tested on every event in the original Brownian past. -/
theorem restrict_map_besqInteriorFamily_eq_comp {ν x : ℝ} (hν : 0 ≤ ν)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (s t : ℝ≥0) (A : Set ConstructedScalarSample)
    (hA : MeasurableSet[constructedScalarFiltration s] A) :
    (constructedScalarMeasure.restrict A).map (X.path (s+t)) =
      besqTransition ν t ∘ₘ (constructedScalarMeasure.restrict A).map (X.path s) := by
  have hm (r : ℝ≥0) := ((X.path_adapted r).mono (constructedScalarFiltration.le r)).measurable
  have hPos (r : ℝ≥0) : ∀ᵐ ω ∂constructedScalarMeasure.restrict A, 0 ≤ X.path r ω := by
    apply ae_restrict_of_ae
    filter_upwards [hAlive,X.path_mem_before_lifetime] with ω hL hp
    exact (hp r (hL ▸ WithTop.coe_lt_top r)).le
  have hMapPos (r : ℝ≥0) : ∀ᵐ y ∂(constructedScalarMeasure.restrict A).map (X.path r), 0 ≤ y :=
    (ae_map_iff (hm r).aemeasurable measurableSet_Ici).mpr (hPos r)
  have := isMarkovKernel_besqTransition hν t
  apply measure_eq_of_laplace_nonneg (hMapPos (s+t))
    (Measure.ae_comp_of_ae_ae measurableSet_Ici
      ((hMapPos s).mono fun y hy => ae_nonneg_besqTransition hν hy t))
  intro u hu
  have hEq := setIntegral_besqInteriorFamily_laplace hν X hAlive hu s t A hA
  have hInt := (integral_besqInteriorFamily_laplace hν X hAlive hu (s+t)).1
  have hae : (fun y => ∫⁻ z, ENNReal.ofReal (Real.exp (-u*z)) ∂besqTransition ν t y) =ᵐ[
      (constructedScalarMeasure.restrict A).map (X.path s)]
      (fun y => ENNReal.ofReal (besqBackwardLaplace ν u t 0 y)) := by
    filter_upwards [hMapPos s] with y hy
    rw [lintegral_besqTransition_laplace_all hν hy hu t, besqBackwardLaplace_initial hu t]
  calc
    _ = ENNReal.ofReal (∫ ω in A, Real.exp (-u*X.path (s+t) ω) ∂constructedScalarMeasure) := by
      rw [lintegral_map (by fun_prop) (hm (s+t))]
      exact (ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
        (ae_of_all _ fun ω => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (∫ ω in A, besqBackwardLaplace ν u t 0 (X.path s ω)
        ∂constructedScalarMeasure) := congrArg ENNReal.ofReal hEq.2
    _ = _ := by
      rw [Measure.lintegral_bind (besqTransition ν t).aemeasurable (by fun_prop),
        lintegral_congr_ae hae, lintegral_map (by unfold besqBackwardLaplace; fun_prop) (hm s)]
      exact ofReal_integral_eq_lintegral_ofReal hEq.1.integrableOn
        (ae_of_all _ fun ω => (besqBackwardLaplace_pos _ _ _ _ _).le)

/-- The constructed ordinary BESQ interior path has the exact Markov law
in its original Brownian filtration. -/
theorem hasMarkovLawIn_besqInteriorFamily {ν x : ℝ} (hν : 0 ≤ ν)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) :
    HasMarkovLawIn constructedScalarMeasure X.path (besqMarkovSemigroup ν hν)
      (fun s => constructedScalarFiltration s) := by
  refine ⟨constructedScalarMeasure_probability, fun r =>
    ((X.path_adapted r).mono (constructedScalarFiltration.le r)).measurable, ?_⟩
  intro s t A D hA hD
  have hm (r : ℝ≥0) := ((X.path_adapted r).mono (constructedScalarFiltration.le r)).measurable
  have h := congrArg (fun μ : Measure ℝ => μ D)
    (restrict_map_besqInteriorFamily_eq_comp hν X hAlive s t A hA)
  rw [Measure.map_apply (hm (s+t)) hD, Measure.restrict_apply ((hm (s+t)) hD),
    Measure.bind_apply hD (besqTransition ν t).aemeasurable,
    lintegral_map ((besqTransition ν t).measurable_coe hD) (hm s)] at h
  simpa only [inter_comm,besqMarkovSemigroup] using h

/-- The exact natural-filtration Markov law follows from the actual
Brownian-past law and strong adaptation of the constructed paths. -/
theorem hasMarkovLaw_besqInteriorFamily {ν x : ℝ} (hν : 0 ≤ ν)
    {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) :
    HasMarkovLaw constructedScalarMeasure X.path (besqMarkovSemigroup ν hν) := by
  apply (hasMarkovLawIn_besqInteriorFamily hν X hAlive).mono
  intro s
  apply iSup_le
  intro r
  exact ((X.path_adapted r.1).measurable.mono (constructedScalarFiltration.mono r.2) le_rfl).comap_le

/-- An actual conservative BESQ interior construction with the exact
natural Markov law and the explicit positive-time densities. The entrance
start zero is not supplied by this interior construction. -/
theorem exists_besq_conservative_interior_family_with_markovLaw
    {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    ∃ E : ScalarInteriorExhaustion (Ioi 0) x,
    ∃ X : ConstructedBesqInteriorFamily (fun y => 2*y) (fun _ => 2*(ν+1)) E,
      StronglyAdapted constructedScalarFiltration X.path ∧
      (∀ ω, X.path 0 ω = x) ∧
      (∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) ∧
      (∀ᵐ ω ∂constructedScalarMeasure,
        Continuous (fun t => X.path t ω) ∧ ∀ t, 0 < X.path t ω) ∧
      HasMarkovLaw constructedScalarMeasure X.path (besqMarkovSemigroup ν hν) ∧
      ∀ T, 0 < T → HasDensityOn (Measure.map (X.path T) constructedScalarMeasure)
        volume (Ioi 0) (besqDensity ν T x) := by
  obtain ⟨E,X,ha,h0,hAlive,hPath⟩ := exists_besq_conservative_interior_family hν hx
  exact ⟨E,X,ha,h0,hAlive,hPath,hasMarkovLaw_besqInteriorFamily hν X hAlive,
    fun T hT => besqInteriorFamily_hasDensity hν hx.le X hAlive T hT⟩

end MatrixBMDrift
