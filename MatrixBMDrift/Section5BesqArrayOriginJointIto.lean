module

public import MatrixBMDrift.Section5BesqArrayOriginJointContinuous
public import InterlacingDiffusions.Stochastic.InitialContactItoAttachment

/-! The original uniform sums and the continuous local Itô integral on
centered BESQ array paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
open ContinuousPathHorizon
open MatrixBougerol.CanonicalItoTimeShift
namespace MatrixBMDrift

local notation "Path" n => C(Time,BesqArrayJointRecord n)

private abbrev jointX {n : ℕ} (i : Particle n) (t : Time) (p : Path n) : ℝ := (p t).1 i.1 i.2
private abbrev jointW {n : ℕ} (i : Particle n) (t : Time) (p : Path n) : ℝ := (p t).2.2.2 i
private abbrev jointL {n : ℕ} (i : Particle n) (t : Time) (p : Path n) : ℝ := (p t).2.1 i
private abbrev jointU {n : ℕ} (i : Particle n) (t : Time) (p : Path n) : ℝ := (p t).2.2.1 i
private abbrev jointK {n : ℕ} (i : Particle n) (t : Time) (p : Path n) : ℝ :=
  Real.sqrt (2 * (2 * jointX i t p))

/-- The actual level drift has a finite continuous extension to the
physical endpoint zero, including the even/odd dual drift. -/
theorem besqOrigin_levelDrift_continuousOn_nonnegative {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (k : Level n) :
    ContinuousOn (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
      (fun i => μ.val i/2) k) (Ici 0) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  unfold levelDrift
  split_ifs with h hk
  all_goals try exact continuousOn_const
  all_goals
    let θ := μ.val ⟨k.val/2+k.val%2,h⟩/2
    have hθ : 0 ≤ θ := div_nonneg (μ.property.1 _) (by norm_num)
    have hD := (contDiff_besselPhi hν θ).continuous_deriv (by simp)
    have hWide : ContinuousOn (wideDrift (fun z => 2*z) (fun _ => δ)
        (besselPhi (δ/2-1) θ)) (Ici 0) := by
      unfold wideDrift
      apply continuousOn_const.add
      have hA : ContinuousOn (fun x : ℝ => 2*(2*x)) (Ici 0) := by fun_prop
      exact (hA.mul hD.continuousOn).div (contDiff_besselPhi hν θ).continuous.continuousOn
        (fun x hx => (besselPhi_pos hν hθ hx).ne')
  · exact hWide
  · have ha : deriv (fun z : ℝ => 2*z) = (fun _ => 2) := by
      funext x
      exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by simp)
    rw [ha]
    exact continuousOn_const.sub hWide

private theorem measurable_besqOrigin_levelDrift {n : ℕ} (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (k : Level n) :
    Measurable (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2) k) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  unfold levelDrift
  split_ifs with h hk
  all_goals try exact measurable_const
  all_goals
    let θ := μ.val ⟨k.val/2+k.val%2,h⟩/2
    have hD := (contDiff_besselPhi hν θ).continuous_deriv (by simp)
    have hWide : Measurable (wideDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1) θ)) := by
      unfold wideDrift
      exact measurable_const.add (((measurable_id.const_mul 2).const_mul 2).mul hD.measurable |>.div
        (contDiff_besselPhi hν θ).continuous.measurable)
  · exact hWide
  · exact (measurable_deriv _).sub hWide

private def jointA {n : ℕ} (b : Level n → ℝ → ℝ) (i : Particle n) (t : Time) (p : Path n) : ℝ :=
  ∫ r in (0:ℝ)..(t:ℝ), b i.1 (jointX i r.toNNReal p)

private def jointD {n : ℕ} (b : Level n → ℝ → ℝ) (i : Particle n) (t : Time) (p : Path n) : ℝ :=
  jointX i t p-jointX i 0 p-jointA b i t p-jointL i t p+jointU i t p

private theorem measurable_jointA {n : ℕ} {b : Level n → ℝ → ℝ} (i : Particle n)
    (hb : Measurable (b i.1)) (t : Time) : Measurable (jointA b i t) := by
  unfold jointA
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hm : Continuous (fun z : (Path n) × ℝ => jointX i z.2.toNNReal z.1) := by
    unfold jointX
    fun_prop
  exact (hb.comp hm.measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_jointD {n : ℕ} {b : Level n → ℝ → ℝ} (i : Particle n)
    (hb : Measurable (b i.1)) (t : Time) : Measurable (jointD b i t) := by
  unfold jointD jointX jointL jointU
  apply Measurable.add
  · apply Measurable.sub
    · apply Measurable.sub
      · fun_prop
      · exact measurable_jointA i hb t
    · exact (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).snd.fst
  · exact (measurable_pi_apply i).comp (ContinuousMap.measurable_eval t).snd.snd.fst

private theorem measurable_jointItoSum {n : ℕ} (i : Particle n) (t : Time) (m : ℕ) :
    Measurable (itoSum (jointK i) (jointW i) t m) := by
  unfold itoSum jointK jointX jointW
  exact Finset.measurable_sum _ fun l _ => by fun_prop

private theorem besqOrigin_native_joint_sums {n : ℕ} {hn : 0<n} (δ : ℝ) (hδ : 2≤δ)
    (μ : ClosedChamber n) {a : PositiveTime} (A : BesqGibbsArrayTail hn δ μ a)
    (R : BesqGibbsArraySample n → Path n) (hRm : Measurable R)
    (hR : ∀ᵐ ω ∂A.measure, ∀ t,
      R ω t=besqArrayJointValue A.position A.driver A.lowerPush A.upperPush t ω)
    (i : Particle n) (t : Time) :
    TendstoInMeasure (A.measure.map R) (itoSum (jointK i) (jointW i) t) atTop
      (jointD (levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)) i t) := by
  let : IsProbabilityMeasure A.measure := A.reflected.1
  apply tendstoInMeasure_map_of_comp hRm (measurable_jointItoSum i t)
    (measurable_jointD i (measurable_besqOrigin_levelDrift δ hδ μ i.1) t)
  apply (A.reflected.2.2.2.2.2.2.2.2 i t).congr
  · intro m
    filter_upwards [hR] with ω hh
    simp only [Function.comp_apply,itoSum,jointK,jointX,jointW,hh,besqArrayJointValue]
  · filter_upwards [hR] with ω hh
    simp only [Function.comp_apply,jointD,jointA,jointX,jointL,jointU,hh,besqArrayJointValue]

private theorem tendstoInMeasure_joint_comp {n : ℕ} {Q : Measure (Path n)} [IsProbabilityMeasure Q]
    {T : (Path n) → (Path n)} (hT : Measurable T) {S : ℕ → (Path n) → ℝ} {D : (Path n) → ℝ}
    (hS : ∀ m, Measurable (S m)) (hD : Measurable D) (h : TendstoInMeasure (Q.map T) S atTop D) :
    TendstoInMeasure Q (fun m => S m ∘ T) atTop (D ∘ T) := by
  let : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [tendstoInMeasure_iff_measureReal_dist] at h ⊢
  intro ε hε
  have he (m : ℕ) : (Q.map T).real {p | ε ≤ dist (S m p) (D p)} =
      Q.real {p | ε ≤ dist ((S m ∘ T) p) ((D ∘ T) p)} := by
    rw [measureReal_def,measureReal_def,Measure.map_apply hT
      (measurableSet_le measurable_const ((hS m).dist hD))]
    rfl
  exact (h ε hε).congr he

/-- Canonical uniform Itô sums for the original array converge through
time zero once the Brownian increments are independent of the joint past.
The limit is the original coordinate minus its drift and two pushes. -/
theorem besq_array_origin_joint_ito_sums {n : ℕ} {hn : 0<n}
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n)
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → Path n) (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (Q : Measure (Path n)) [IsProbabilityMeasure Q]
    (hZero : ∀ᵐ p ∂Q, (p 0).1=0 ∧ (p 0).2=0)
    (hGeo : ∀ᵐ p ∂Q, ∀ t : PositiveTime, InHalfArray (p t.val).1)
    (hTail : ∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a))
    (i : Particle n)
    (hB : IsBrownianReal (fun t (p : Path n) => (p t).2.2.2 i) Q)
    (hInd : ∀ s t : Time, s ≤ t → Indep
      (MeasurableSpace.comap (fun (p : Path n) => (p t).2.2.2 i-(p s).2.2.2 i) inferInstance)
      (canonicalFiltration (E := BesqArrayJointRecord n) s) Q) :
    ∀ t : Time, TendstoInMeasure Q
      (itoSum (fun r p => Real.sqrt (2*(2*(p r).1 i.1 i.2))) (fun r p => (p r).2.2.2 i) t) atTop
      (fun p => (p t).1 i.1 i.2-(p 0).1 i.1 i.2-
        (∫ r in (0:ℝ)..(t:ℝ), levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1))
          (fun k => μ.val k/2) i.1 ((p r.toNNReal).1 i.1 i.2))-(p t).2.1 i+(p t).2.2.1 i) := by
  let ℱ := canonicalFiltration (E := BesqArrayJointRecord n)
  let b := levelDrift (fun z => 2*z) (fun _ => δ) (besselPhi (δ/2-1)) (fun i => μ.val i/2)
  let K := jointK i
  let X := jointX i
  let W := jointW i
  let L := jointL i
  let U := jointU i
  let XA := jointA b i
  let D := jointD b i
  have hBa : StronglyAdapted ℱ W := canonicalFiltration_adapted
    (⟨fun x => x.2.2.2 i,(continuous_apply i).comp continuous_snd.snd.snd⟩ : C(BesqArrayJointRecord n,ℝ))
  have hKa : StronglyAdapted ℱ K := canonicalFiltration_adapted
    (⟨fun x => Real.sqrt (2*(2*x.1 i.1 i.2)),by fun_prop⟩ : C(BesqArrayJointRecord n,ℝ))
  have hKc : ∀ᵐ p ∂Q, Continuous (fun t => K t p) := ae_of_all _ fun p => by
    dsimp [K,jointK,jointX]
    fun_prop
  have hPathb : ∀ᵐ p ∂Q, Continuous (fun t => b i.1 (X t p)) := by
    filter_upwards [hZero,hGeo] with p hp hg
    apply (besqOrigin_levelDrift_continuousOn_nonnegative δ hδ μ i.1).comp_continuous
    · dsimp [X,jointX]
      fun_prop
    · intro t
      by_cases ht : 0 < t
      · exact ((hg ⟨t,ht⟩).1 i.1 |>.1 i.2).le
      · have hz : t=0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
        subst t
        change 0 ≤ (p 0).1 i.1 i.2
        rw [hp.1]
        rfl
  have hFunctions : ∀ᵐ p ∂Q, Continuous (fun t => X t p) ∧ Continuous (fun t => XA t p) ∧
      Continuous (fun t => L t p) ∧ Continuous (fun t => U t p) := by
    filter_upwards [hPathb] with p hp
    refine ⟨?_,?_,?_,?_⟩
    · dsimp [X,jointX]
      fun_prop
    · exact (intervalIntegral.continuous_primitive
        (fun u v => (hp.comp continuous_real_toNNReal).intervalIntegrable u v) 0).comp continuous_subtype_val
    · dsimp [L,jointL]
      fun_prop
    · dsimp [U,jointU]
      fun_prop
  let a := besqJointRestartTime
  have hlim := InterlacingDiffusions.Reflection.initialContactTime_tendsto
  have hGlobal := continuousLocalIto_equation_of_delayed_restarts (hB := hB) (hBa := hBa) (hind := hInd)
    K hKa hKc X XA L U hFunctions a hlim (by
      intro k
      let T : (Path n) → (Path n) := shiftCentered (a k)
      let r : PositiveTime := ⟨a k,besqJointRestartTime_pos k⟩
      have hT : Measurable T := measurable_shiftCentered _
      let W' := shiftedBrownian W (a k)
      let K' := shiftedIntegrand K (a k)
      have hsum (t : Time) : TendstoInMeasure Q (itoSum K' W' t) atTop (D t ∘ T) := by
        have h := besqOrigin_native_joint_sums δ hδ μ (A r) (R r) (hRm r) (hR r) i t
        rw [← hTail r] at h
        have h' := tendstoInMeasure_joint_comp hT (measurable_jointItoSum i t)
          (measurable_jointD i (measurable_besqOrigin_levelDrift δ hδ μ i.1) t) h
        apply h'.congr_left
        intro m
        apply ae_of_all
        intro p
        simp only [Function.comp_apply,itoSum,K',W',shiftedBrownian,shiftedIntegrand,
          jointX,jointK,jointW,K,W,T,shiftCentered,recenter_apply,shift_apply,add_zero,
          Prod.snd_sub,Pi.sub_apply]
      have hShiftA (p : Path n) (hp : Continuous (fun t => b i.1 (X t p))) (t : Time) :
          jointA b i t (T p)=XA (a k+t) p-XA (a k) p := by
        have hh := scalarDriftIntegral_timeShift (fun t => b i.1 (X t p)) hp (a k) t
        unfold jointA at ⊢
        dsimp only [XA,jointA,T,shiftCentered,recenter_apply,shift_apply,X,jointX] at ⊢
        simp_rw [intervalIntegral.integral_of_le (NNReal.zero_le_coe)]
        exact hh.symm
      have hDc : ∀ᵐ p ∂Q, Continuous (fun t => D t (T p)) := by
        filter_upwards [hPathb,hFunctions] with p hp hc
        have he : (fun t => jointA b i t (T p)) = fun t => XA (a k+t) p-XA (a k) p :=
          funext (hShiftA p hp)
        have hA' : Continuous (fun t => jointA b i t (T p)) := by
          rw [he]
          exact (hc.2.1.comp (continuous_const.add continuous_id)).sub continuous_const
        have hx : Continuous (fun t => jointX i t (T p)) := by unfold jointX; fun_prop
        have hl : Continuous (fun t => jointL i t (T p)) := by unfold jointL; fun_prop
        have hu : Continuous (fun t => jointU i t (T p)) := by unfold jointU; fun_prop
        exact (((hx.sub continuous_const).sub hA').sub hl).add hu
      have hIto := ae_eq_continuousLocalIto_of_itoSum (shiftedBrownian_isBrownian hB (a k))
        (shiftedFiltration ℱ (a k)) (shiftedBrownian_adapted ℱ W hBa (a k))
        (shiftedBrownian_increment_indep ℱ W hInd (a k))
        (shiftedIntegrand_adapted ℱ K hKa (a k)) (shiftedIntegrand_continuous K hKc (a k)) hDc hsum
      filter_upwards [hIto,hPathb] with p hi hb t
      have ht := hi t
      change X (a k+t) p-X (a k+0) p-jointA b i t (T p)-
        (L (a k+t) p-L (a k+0) p)+(U (a k+t) p-U (a k+0) p) = _ at ht
      simp only [add_zero] at ht
      rw [hShiftA p hb t] at ht
      linarith only [ht])
  intro t
  have hIto := MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
    hB ℱ hBa hInd K hKa hKc t
  rw [← itoSum_eq_randomLeftSum] at hIto
  apply hIto.congr_right
  filter_upwards [hGlobal,hZero] with p hp hz
  have hzL : L 0 p=0 := congrArg (fun z : BesqArrayAdditiveRecord n => z.1 i) hz.2
  have hzU : U 0 p=0 := congrArg (fun z : BesqArrayAdditiveRecord n => z.2.1 i) hz.2
  have hzA : XA 0 p=0 := intervalIntegral.integral_same
  have ht := hp t
  change _ = D t p
  unfold D jointD
  change _ = X t p-X 0 p-XA t p-L t p+U t p
  linarith only [ht,hzL,hzU,hzA]

end MatrixBMDrift
