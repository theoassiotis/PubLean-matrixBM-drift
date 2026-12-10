module

public import MatrixBMDrift.BesqZeroOrdinary
public import MatrixBMDrift.BesqCanonicalPath
public import InterlacingDiffusions.Stochastic.TimeDependentItoC12Canonical
public import MatrixBougerol.ContinuousPredictableL2
import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open MatrixBougerol.ContinuousPredictableL2

namespace MatrixBMDrift

/-- The ordinary backward Laplace test read in the radius variable. -/
def besqZeroOrdinaryBackward (ν u T s r : ℝ) : ℝ :=
  besqBackwardLaplace ν u T s (r^2)

lemma besqZeroOrdinaryBackward_space (ν u T s r : ℝ) :
    HasDerivAt (besqZeroOrdinaryBackward ν u T s)
      ((-2 * (u / besqLaplaceDenom u T s) * r) * besqZeroOrdinaryBackward ν u T s r) r := by
  convert (hasDerivAt_besqBackwardLaplace_space ν u T s (r^2)).comp r
    ((hasDerivAt_id r).pow 2) using 1
  · funext y; rfl
  · simp only [besqZeroOrdinaryBackward, Function.id_def]; ring

lemma besqZeroOrdinaryBackward_space' (ν u T s r : ℝ) :
    HasDerivAt (fun y => (-2 * (u / besqLaplaceDenom u T s) * y) *
      besqZeroOrdinaryBackward ν u T s y)
      ((-2 * (u / besqLaplaceDenom u T s) +
        4 * (u / besqLaplaceDenom u T s)^2 * r^2) *
        besqZeroOrdinaryBackward ν u T s r) r := by
  convert (((hasDerivAt_id r).const_mul (-2 * (u / besqLaplaceDenom u T s))).mul
    (besqZeroOrdinaryBackward_space ν u T s r)) using 1
  · funext y; rfl
  · simp only [Function.id_def]; ring

/-- The genuine separate jets of the radius readout, including at radius zero. -/
def besqZeroOrdinaryBackwardJets (ν u T : ℝ) :
    Analysis.C12JetsOn (besqBackwardDomain u T)
      (fun s z => besqZeroOrdinaryBackward ν u T s (z ())) := by
  let e : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let D := fun p : ℝ × (Unit → ℝ) => besqLaplaceDenom u T p.1
  have hD : Continuous D := by dsimp [D, besqLaplaceDenom]; fun_prop
  have hDn : ∀ p ∈ besqBackwardDomain u T, D p ≠ 0 := fun p hp => ne_of_gt hp
  have hz : Continuous (fun p : ℝ × (Unit → ℝ) => p.2 ()) :=
    (continuous_apply ()).comp continuous_snd
  have hF : ContinuousOn (fun p : ℝ × (Unit → ℝ) =>
      besqZeroOrdinaryBackward ν u T p.1 (p.2 ())) (besqBackwardDomain u T) := by
    apply Real.continuous_exp.comp_continuousOn
    exact ((continuousOn_const.mul (hD.continuousOn.log hDn)).sub
      ((continuousOn_const.mul (hz.pow 2).continuousOn).div hD.continuousOn hDn))
  have hr : ContinuousOn (fun p => u / D p) (besqBackwardDomain u T) :=
    continuousOn_const.div hD.continuousOn hDn
  refine {
    time := fun s z => (2*u*(ν+1)/besqLaplaceDenom u T s -
      2*u^2*(z ())^2/(besqLaplaceDenom u T s)^2) * besqZeroOrdinaryBackward ν u T s (z ())
    space := fun s z => ((-2 * (u/besqLaplaceDenom u T s) * z ()) *
      besqZeroOrdinaryBackward ν u T s (z ())) • e
    hessian := fun s z => ((-2 * (u/besqLaplaceDenom u T s) +
      4 * (u/besqLaplaceDenom u T s)^2 * (z ())^2) *
      besqZeroOrdinaryBackward ν u T s (z ())) • e.smulRight e
    continuous_value := hF
    continuous_time := ?_
    continuous_space := (((continuousOn_const.mul hr).mul hz.continuousOn).mul hF).smul continuousOn_const
    continuous_hessian := (((continuousOn_const.mul hr).add
      ((continuousOn_const.mul (hr.pow 2)).mul (hz.pow 2).continuousOn)).mul hF).smul continuousOn_const
    hasDerivAt_time := fun s z hp => hasDerivAt_besqBackwardLaplace_time hp
    hasFDerivAt_space := ?_
    hasFDerivAt_hessian := ?_ }
  · exact ((continuousOn_const.div hD.continuousOn hDn).sub
      ((continuousOn_const.mul (hz.pow 2).continuousOn).div (hD.continuousOn.pow 2)
        (fun p hp => pow_ne_zero _ (hDn p hp)))).mul hF
  · intro s z _
    have h := (besqZeroOrdinaryBackward_space ν u T s (z ())).hasFDerivAt.comp z e.hasFDerivAt
    convert h using 1
    · rfl
    · ext v
      change ((-2 * (u/besqLaplaceDenom u T s) * z ()) * besqZeroOrdinaryBackward ν u T s (z ())) * v () =
        v () * ((-2 * (u/besqLaplaceDenom u T s) * z ()) * besqZeroOrdinaryBackward ν u T s (z ()))
      ring
  · intro s z _
    have h := ((besqZeroOrdinaryBackward_space' ν u T s (z ())).hasFDerivAt.comp
      z e.hasFDerivAt).smul_const e
    convert h using 1
    · rfl
    · ext v w
      change ((-2 * (u/besqLaplaceDenom u T s) + 4 * (u/besqLaplaceDenom u T s)^2 * (z ())^2) *
        besqZeroOrdinaryBackward ν u T s (z ())) * (v () * w ()) =
        (v () * ((-2 * (u/besqLaplaceDenom u T s) + 4 * (u/besqLaplaceDenom u T s)^2 * (z ())^2) *
          besqZeroOrdinaryBackward ν u T s (z ()))) * w ()
      ring

lemma besqZeroOrdinaryBackwardJets_generator (ν u T s r : ℝ) (hr : r ≠ 0) :
    (besqZeroOrdinaryBackwardJets ν u T).time s (fun _ => r) +
      (besqZeroOrdinaryBackwardJets ν u T).partial () s (fun _ => r) * (((2*ν+1)/2) * r⁻¹) +
      (1/2:ℝ) * (besqZeroOrdinaryBackwardJets ν u T).secondPartial () () s (fun _ => r) = 0 := by
  dsimp [besqZeroOrdinaryBackwardJets,Analysis.C12JetsOn.partial,Analysis.C12JetsOn.secondPartial]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply, mul_one]
  field_simp
  ring

section RadiusIto
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
  {c : ℝ} {R : ℝ≥0 → Ω → ℝ} (hRa : StronglyAdapted ℱ R)
  (hR : ∀ᵐ ω ∂P, InfiniteDyson.NonnegativeReciprocalPath c
    (fun t => B t ω) (fun t => R t ω))

include hB hBa hind hRa hR

/-- Bounded global C¹,² jets have genuine radial Itô martingales even though
its reciprocal drift is singular at the initial point. -/
theorem besqZeroOrdinary_radius_c12_ito {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12Jets F) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ s z i, ‖J.partial i s z‖ ≤ (C₁ : ℝ))
    (h₂ : ∀ s z i j, ‖J.secondPartial i j s z‖ ≤ (C₂ : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun s => M s ω)) ∧ M 0 =ᵐ[P] (fun _ => 0) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        F T (fun _ => R T ω) - F 0 (fun _ => 0) = M T ω +
          ∫ r in Ioc (0 : ℝ) (T : ℝ),
            J.time r.toNNReal (fun _ => R r.toNNReal ω) +
            J.partial () r.toNNReal (fun _ => R r.toNNReal ω) * (c*(R r.toNNReal ω)⁻¹) +
            (1/2:ℝ) * J.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω) := by
  let X := scalarVectorPath R
  let A : ℝ≥0 → Ω → Unit → ℝ := fun t ω _ => c * (R t ω)⁻¹
  let K : ℝ≥0 → Ω → Unit → ℝ := fun _ _ _ => 1
  let Z : Unit → Ω → StieltjesFunction ℝ≥0 := fun _ _ => 0
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R t ω) := hR.mono fun _ hr => hr.1
  have hXa : StronglyAdapted ℱ X := scalarVectorPath_adapted ℱ R hRa
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hRc.mono fun _ hc => continuous_pi fun _ => hc
  have ha (i : Unit) : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => A r.toNNReal ω i) volume s t := by
    filter_upwards [hR] with ω hr s t
    exact (besqZeroOrdinary_intervalIntegrable (f := fun t => (R t ω)⁻¹)
      (fun T => (hr.2.2.2 T).1) s t).const_mul c
  have hXI (i : Unit) (T : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) T ∧
      (fun ω => X T ω i-X 0 ω i-(∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω i)-
        (Z i ω T-Z i ω T)) =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H,hH,hI⟩ := besqZeroOrdinary_unit_terminal hB ℱ hBa hind T
    refine ⟨H,hH,?_⟩
    have he := besqZeroOrdinary_radius_equation hB ℱ hBa hind hR T
    filter_upwards [he,besqZeroOrdinary_unit_localIto hB ℱ hBa hind,hI] with ω he hi hI
    simpa only [X,scalarVectorPath,A,Z,sub_self,sub_zero] using (he.trans (hi T)).trans hI
  obtain ⟨I,hIs,hF⟩ := timeDependent_ito_C12_bounded_finiteVariation_continuous
    (fun _ : Unit => B) (fun _ => hB) ℱ (fun _ => hBa) (fun _ => hind)
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _)))
    X A K hXa hXc ha (fun _ _ => stronglyMeasurable_const)
    (fun _ => ae_of_all _ fun _ => continuous_const) (fun _ => 1)
    (fun _ => ae_of_all _ fun _ _ => by norm_num [K])
    Z Z (fun _ => ae_of_all _ fun _ => continuous_const)
    (fun _ => ae_of_all _ fun _ => continuous_const) hXI F J C₁ C₂
    (ae_of_all _ fun _ s i => h₁ s _ i) (ae_of_all _ fun _ s i j => h₂ s _ i j)
  have hM0 : I () 0 =ᵐ[P] (fun _ => 0) := by
    filter_upwards [hF] with ω hf
    simpa [X,scalarVectorPath,NNReal.coe_zero] using (hf 0).symm
  refine ⟨I (),(hIs ()).2.1,(hIs ()).2.2.1,hM0,?_⟩
  filter_upwards [hF,hR,hRc,ha ()] with ω hf hr hc hi T
  have hp : Continuous (fun s : ℝ≥0 => ((s:ℝ),fun _ : Unit => R s ω)) :=
    NNReal.continuous_coe.prodMk (continuous_pi fun _ => hc)
  have ht : IntegrableOn (fun r : ℝ => J.time r.toNNReal (fun _ => R r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
    ((J.continuous_time.comp hp).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd : IntegrableOn (fun r : ℝ => J.partial () r.toNNReal (fun _ => R r.toNNReal ω) *
      (c*(R r.toNNReal ω)⁻¹)) (Ioc 0 (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hi 0 T).continuousOn_mul (((J.continuous_partial ()).comp hp).comp continuous_real_toNNReal).continuousOn)
  have hq : IntegrableOn (fun r : ℝ => J.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
    (((J.continuous_secondPartial () ()).comp hp).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := hf T
  have h0 : R 0 ω = 0 := hr.2.2.1
  simp only [Fintype.sum_unique,c12LinearWeight,c12QuadraticWeight,c12TimeWeight,
    X,A,K,Z,sub_self,add_zero,mul_one,one_pow] at hh
  change F T (fun _ => R T ω) - F 0 (fun _ => R 0 ω) =
    I () T ω + (∫ r in Ioc (0:ℝ) (T:ℝ), J.time r.toNNReal (fun _ => R r.toNNReal ω)) +
      (∫ r in Ioc (0:ℝ) (T:ℝ), J.partial () r.toNNReal (fun _ => R r.toNNReal ω) * (c*(R r.toNNReal ω)⁻¹)) +
      (1/2:ℝ) * ∫ r in Ioc (0:ℝ) (T:ℝ), J.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω) at hh
  rw [h0] at hh
  have hs1 := integral_add ht hd
  have hs2 := integral_add (ht.add hd) (hq.const_mul (1/2:ℝ))
  simp only [Pi.add_apply] at hs1 hs2
  rw [hs2,hs1,integral_const_mul]
  linarith only [hh]

/-- Removing the actual radius exit caps yields conditional backward
identities from the zero entrance. The only stochastic input is the proved
reciprocal radius equation. -/
theorem besqZeroOrdinary_radius_backward_increment
    {U : Set (ℝ × (Unit → ℝ))} {F : ℝ → (Unit → ℝ) → ℝ}
    (J : Analysis.C12JetsOn U F) (hU : IsOpen U)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hDomain : ∀ q ∈ Icc (0:ℝ) t, ∀ y : ℝ, (q,fun _ => y) ∈ U)
    (hgen : ∀ q ∈ Icc (0:ℝ) t, ∀ y : ℝ, 0 < y →
      J.time q (fun _ => y) + J.partial () q (fun _ => y) * (c*y⁻¹) +
        (1/2:ℝ)*J.secondPartial () () q (fun _ => y) = 0)
    (C : ℝ≥0) (hbound : ∀ q ∈ Icc (0:ℝ) t, ∀ y : ℝ, 0 ≤ y → ‖F q (fun _ => y)‖ ≤ (C:ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => F t (fun _ => R t ω) - F s (fun _ => R s ω)) P ∧
      (∫ ω in A, F t (fun _ => R t ω) - F s (fun _ => R s ω) ∂P) = 0 := by
  classical
  by_cases ht : t = 0
  · have hs : s = 0 := le_antisymm (hst.trans_eq ht) bot_le
    subst t; subst s
    simp
  have htpos : 0 < t := pos_iff_ne_zero.mpr ht
  have hcarrier (n : ℕ) : scalarTimeSpaceCarrier (-1) (n+1:ℝ) t ⊆ U := by
    rintro p ⟨q,hq,rfl⟩
    exact hDomain q.1 hq.1 q.2
  let L (n : ℕ) := (J.exists_extension hU
    (scalarTimeSpaceCarrier_compact (-1) (n+1:ℝ) t) (hcarrier n)).some
  choose C₁ C₂ h₁ h₂ using fun n : ℕ => (L n).bounded_partials
  choose M hMm hMc hM0 hRep using fun n : ℕ =>
    besqZeroOrdinary_radius_c12_ito hB ℱ hBa hind hRa hR (L n).jets (C₁ n) (C₂ n) (h₁ n) (h₂ n)
  let clock := fun (n : ℕ) => scalarInteriorExit R (-1) (n+1:ℝ) t
  let τ := fun n v ω => min v (clock n ω)
  let G := fun n ω => F (τ n t ω) (fun _ => R (τ n t ω) ω) -
    F (τ n s ω) (fun _ => R (τ n s ω) ω)
  have hMatch (n : ℕ) : ∀ᵐ ω ∂P, ∀ v, v ≤ t →
      F (τ n v ω) (fun _ => R (τ n v ω) ω) - F 0 (fun _ => 0) = M n (τ n v ω) ω := by
    filter_upwards [hRep n,hR] with ω hr hpath v hvt
    have hc := hpath.1
    have h0 : R 0 ω = 0 := hpath.2.2.1
    have hstop : τ n v ω ≤ clock n ω := min_le_right _ _
    have hτt : τ n v ω ≤ t := (min_le_left _ _).trans hvt
    have hBounds (q : ℝ≥0) (hq : q ≤ clock n ω) : R q ω ∈ Icc (-1) (n+1:ℝ) :=
      scalarInteriorExit_bounds R (-1) (n+1:ℝ) t ω hc htpos
        (by rw [h0]; norm_num) (by rw [h0]; positivity) hq
    have hGen : (∫ r in Ioc (0:ℝ) (τ n v ω:ℝ),
        (L n).jets.time r.toNNReal (fun _ => R r.toNNReal ω) +
        (L n).jets.partial () r.toNNReal (fun _ => R r.toNNReal ω) * (c*(R r.toNNReal ω)⁻¹) +
        (1/2:ℝ) * (L n).jets.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,(hpath.2.2.2 (τ n v ω)).2.2] with r hrs hp
      have hrt : r.toNNReal ≤ τ n v ω := Real.toNNReal_le_iff_le_coe.mpr hrs.2
      have hmem := (L n).subset_neighborhood
        (mem_scalarTimeSpaceCarrier (-1) (n+1:ℝ) _ t r.toNNReal
          (hrt.trans hτt) (hBounds _ (hrt.trans hstop)))
      have h₀ := (L n).eqOn_time hmem
      have h₁ := congrArg (fun a : (Unit → ℝ) →L[ℝ] ℝ => a (Pi.single () 1)) ((L n).eqOn_space hmem)
      have h₂ := congrArg (fun a : (Unit → ℝ) →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) =>
        a (Pi.single () 1) (Pi.single () 1)) ((L n).eqOn_hessian hmem)
      change (L n).jets.time r.toNNReal (fun _ => R r.toNNReal ω) = J.time r.toNNReal (fun _ => R r.toNNReal ω) at h₀
      change (L n).jets.partial () r.toNNReal (fun _ => R r.toNNReal ω) = J.partial () r.toNNReal (fun _ => R r.toNNReal ω) at h₁
      change (L n).jets.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω) = J.secondPartial () () r.toNNReal (fun _ => R r.toNNReal ω) at h₂
      rw [h₀,h₁,h₂]
      exact hgen _ ⟨r.toNNReal.coe_nonneg,by exact_mod_cast hrt.trans hτt⟩ _ hp
    have hh := hr (τ n v ω)
    have hval := (L n).eqOn_value ((L n).subset_neighborhood
      (mem_scalarTimeSpaceCarrier (-1) (n+1:ℝ) _ t (τ n v ω) hτt (hBounds _ hstop)))
    have hinit := (L n).eqOn_value ((L n).subset_neighborhood
      (mem_scalarTimeSpaceCarrier (-1) (n+1:ℝ) 0 t 0 bot_le ⟨by norm_num,by positivity⟩))
    change (L n).value (τ n v ω) (fun _ => R (τ n v ω) ω) = F (τ n v ω) (fun _ => R (τ n v ω) ω) at hval
    change (L n).value 0 (fun _ => 0) = F 0 (fun _ => 0) at hinit
    rw [hGen,hval,hinit,add_zero] at hh
    exact hh
  have hMean (n : ℕ) : Integrable (G n) P ∧ (∫ ω in A, G n ω ∂P) = 0 := by
    have h := continuous_martingale_closed_exit_prefix_setIntegral_increment_zero ℱ
      (scalarInteriorSensor R (-1) (n+1:ℝ))
      (scalarInteriorSensor_adapted ℱ R (-1) (n+1:ℝ) hRa)
      (hR.mono fun ω hp => scalarInteriorSensor_continuous R (-1) (n+1:ℝ) ω hp.1)
      (M n) (hMm n) (hMc n) t s t hst A hA
    have he : G n =ᵐ[P] (fun ω => M n (τ n t ω) ω - M n (τ n s ω) ω) := by
      filter_upwards [hMatch n] with ω hh
      have h1 := hh t le_rfl
      have h2 := hh s hst
      dsimp only [G]
      linarith only [h1,h2]
    exact ⟨h.1.congr he.symm,(integral_congr_ae (ae_restrict_of_ae he)).trans h.2⟩
  have hBound (n : ℕ) : ∀ᵐ ω ∂P, ‖G n ω‖ ≤ 2*(C:ℝ) := by
    filter_upwards [hR] with ω hp
    have hb (v : ℝ≥0) (hvt : v ≤ t) : ‖F (τ n v ω) (fun _ => R (τ n v ω) ω)‖ ≤ (C:ℝ) :=
      hbound _ ⟨(τ n v ω).coe_nonneg,by exact_mod_cast (min_le_left v (clock n ω)).trans hvt⟩ _ (hp.2.1 _)
    exact (norm_sub_le _ _).trans (by linarith [hb t le_rfl,hb s hst])
  have hCover : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, clock n ω = t := by
    filter_upwards [hR] with ω hp
    obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ≥0) t)).exists_bound_of_continuousOn hp.1.continuousOn
    obtain ⟨N,hN⟩ := exists_nat_gt D
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb (q : ℝ≥0) (hq : q ≤ t) : 0 < scalarInteriorSensor R (-1) (n+1:ℝ) q ω := by
      dsimp only [scalarInteriorSensor]
      apply lt_min
      · linarith [hp.2.1 q]
      · have hd := (le_abs_self (R q ω)).trans (hD q ⟨bot_le,hq⟩)
        have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
    have hempty : {q : ℝ≥0 | q ≤ t ∧ scalarInteriorSensor R (-1) (n+1:ℝ) q ω ≤ 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact (not_le_of_gt (hb q hq.1)) hq.2
    simp only [clock,scalarInteriorExit,boundedClosedExitTime,hempty,empty_union,csInf_singleton]
  let V := fun ω => F t (fun _ => R t ω) - F s (fun _ => R s ω)
  have hTend : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hCover] with ω hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with n hn
    simp only [G,τ,hn,min_self,min_eq_left hst,V]
  have hVI : Integrable V P := by
    have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMean n).1.aestronglyMeasurable) hTend
    apply Integrable.of_bound hm (2*(C:ℝ))
    filter_upwards [hR] with ω hp
    exact (norm_sub_le _ _).trans (by
      linarith [hbound t ⟨t.coe_nonneg,le_rfl⟩ _ (hp.2.1 t),
        hbound s ⟨s.coe_nonneg,by exact_mod_cast hst⟩ _ (hp.2.1 s)])
  refine ⟨hVI,?_⟩
  have hLim : Tendsto (fun n => ∫ ω in A, G n ω ∂P) atTop (𝓝 (∫ ω in A, V ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2*(C:ℝ))
    · exact fun n => (hMean n).1.integrableOn.aestronglyMeasurable
    · exact integrableOn_const (measure_lt_top P A).ne
    · exact fun n => ae_restrict_of_ae (hBound n)
    · exact ae_restrict_of_ae hTend
  have heq : (fun n => ∫ ω in A, G n ω ∂P) = fun _ => (0:ℝ) := funext fun n => (hMean n).2
  rw [heq] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

/-- The conditional backward Laplace identity for the squared zero radius. -/
theorem setIntegral_besqZeroOrdinary_radius_laplace {ν : ℝ} (hν : 0 ≤ ν)
    (hc : c = (2*ν+1)/2) {u : ℝ} (hu : 0 ≤ u)
    (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Integrable (fun ω => besqBackwardLaplace ν u t 0 (R s ω ^ 2)) P ∧
    (∫ ω in A, Real.exp (-u * R (s+t) ω ^ 2) ∂P) =
      ∫ ω in A, besqBackwardLaplace ν u t 0 (R s ω ^ 2) ∂P := by
  have h := besqZeroOrdinary_radius_backward_increment hB ℱ hBa hind hRa hR
    (besqZeroOrdinaryBackwardJets ν u (s+t)) (isOpen_besqBackwardDomain u (s+t)) s (s+t)
    (le_add_of_nonneg_right t.coe_nonneg)
    (fun q hq y => zero_lt_one.trans_le (besqLaplaceDenom_one_le hu hq.2))
    (fun q hq y hy => by rw [hc]; exact besqZeroOrdinaryBackwardJets_generator ν u (s+t) q y hy.ne')
    1 (fun q hq y _ => by
      change ‖besqBackwardLaplace ν u (s+t) q (y^2)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (besqBackwardLaplace_pos _ _ _ _ _)]
      exact besqBackwardLaplace_le_one hν hu hq.2 (sq_nonneg y)) A hA
  simp only [besqZeroOrdinaryBackward,besqBackwardLaplace_terminal,NNReal.coe_add,
    besqBackwardLaplace_shift] at h
  have hFirst : Integrable (fun ω => Real.exp (-u * R (s+t) ω ^ 2)) P := by
    apply Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (((hRa (s+t)).mono (ℱ.le (s+t))).measurable.pow_const 2))).aestronglyMeasurable) 1
    exact ae_of_all _ fun ω => by
      change ‖Real.exp (-u * R (s+t) ω ^ 2)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _))
  have hSecond : Integrable (fun ω => besqBackwardLaplace ν u t 0 (R s ω ^ 2)) P := by
    apply (hFirst.sub h.1).congr
    exact ae_of_all _ fun ω => by dsimp only [Pi.sub_apply]; ring
  refine ⟨hSecond,?_⟩
  have hh := integral_sub (μ := P.restrict A) hFirst.integrableOn hSecond.integrableOn
  linarith only [h.2,hh]

/-- Conditional kernel identification for the actual zero-entrance square. -/
theorem restrict_map_besqZeroOrdinary_radius_eq_comp {ν : ℝ} (hν : 0 ≤ ν)
    (hc : c = (2*ν+1)/2) (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (fun ω => R (s+t) ω ^ 2) =
      besqTransition ν t ∘ₘ (P.restrict A).map (fun ω => R s ω ^ 2) := by
  have hm (r : ℝ≥0) : Measurable (fun ω => R r ω ^ 2) :=
    (((hRa r).mono (ℱ.le r)).measurable.pow_const 2)
  have hMapPos (r : ℝ≥0) : ∀ᵐ y ∂(P.restrict A).map (fun ω => R r ω ^ 2), 0 ≤ y :=
    (ae_map_iff (hm r).aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun _ => sq_nonneg _)
  have := isMarkovKernel_besqTransition hν t
  apply measure_eq_of_laplace_nonneg (hMapPos (s+t))
    (Measure.ae_comp_of_ae_ae measurableSet_Ici
      ((hMapPos s).mono fun y hy => ae_nonneg_besqTransition hν hy t))
  intro u hu
  have hEq := setIntegral_besqZeroOrdinary_radius_laplace hB ℱ hBa hind hRa hR hν hc hu s t A hA
  have hInt : Integrable (fun ω => Real.exp (-u * R (s+t) ω ^ 2)) P := by
    apply Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (hm (s+t)))).aestronglyMeasurable) 1
    exact ae_of_all _ fun ω => by
      change ‖Real.exp (-u * R (s+t) ω ^ 2)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _))
  have hae : (fun y => ∫⁻ z, ENNReal.ofReal (Real.exp (-u*z)) ∂besqTransition ν t y) =ᵐ[
      (P.restrict A).map (fun ω => R s ω ^ 2)]
      (fun y => ENNReal.ofReal (besqBackwardLaplace ν u t 0 y)) := by
    filter_upwards [hMapPos s] with y hy
    rw [lintegral_besqTransition_laplace_all hν hy hu t,besqBackwardLaplace_initial hu t]
  calc
    _ = ENNReal.ofReal (∫ ω in A, Real.exp (-u*R (s+t) ω ^ 2) ∂P) := by
      rw [lintegral_map (by fun_prop) (hm (s+t))]
      exact (ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
        (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (∫ ω in A, besqBackwardLaplace ν u t 0 (R s ω ^ 2) ∂P) :=
      congrArg ENNReal.ofReal hEq.2
    _ = _ := by
      rw [Measure.lintegral_bind (besqTransition ν t).aemeasurable (by fun_prop),
        lintegral_congr_ae hae,lintegral_map (by unfold besqBackwardLaplace; fun_prop) (hm s)]
      exact ofReal_integral_eq_lintegral_ofReal hEq.1.integrableOn
        (ae_of_all _ fun _ => (besqBackwardLaplace_pos _ _ _ _ _).le)

/-- The ordinary BESQ kernel is the actual transition law of the constructed
zero-entrance square in its original Brownian filtration. -/
theorem hasMarkovLawIn_besqZeroOrdinary_radius {ν : ℝ} (hν : 0 ≤ ν)
    (hc : c = (2*ν+1)/2) :
    HasMarkovLawIn P (fun t ω => R t ω ^ 2) (besqMarkovSemigroup ν hν) (fun s => ℱ s) := by
  have hm (r : ℝ≥0) : Measurable (fun ω => R r ω ^ 2) :=
    (((hRa r).mono (ℱ.le r)).measurable.pow_const 2)
  refine ⟨inferInstance,hm,?_⟩
  intro s t A D hA hD
  have h := congrArg (fun μ : Measure ℝ => μ D)
    (restrict_map_besqZeroOrdinary_radius_eq_comp hB ℱ hBa hind hRa hR hν hc s t A hA)
  rw [Measure.map_apply (hm (s+t)) hD,Measure.restrict_apply ((hm (s+t)) hD),
    Measure.bind_apply hD (besqTransition ν t).aemeasurable,
    lintegral_map ((besqTransition ν t).measurable_coe hD) (hm s)] at h
  simpa only [inter_comm,besqMarkovSemigroup] using h

/-- Exact natural-history Markov law of the zero-entrance square. -/
theorem hasMarkovLaw_besqZeroOrdinary_radius {ν : ℝ} (hν : 0 ≤ ν)
    (hc : c = (2*ν+1)/2) :
    HasMarkovLaw P (fun t ω => R t ω ^ 2) (besqMarkovSemigroup ν hν) := by
  apply (hasMarkovLawIn_besqZeroOrdinary_radius hB ℱ hBa hind hRa hR hν hc).mono
  intro s
  apply iSup_le
  intro r
  exact (((hRa r.1).pow 2).measurable.mono (ℱ.mono r.2) le_rfl).comap_le

end RadiusIto

end MatrixBMDrift
