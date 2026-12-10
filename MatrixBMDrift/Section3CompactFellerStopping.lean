module

public import MatrixBMDrift.Section3CompactFellerScalar
public import InterlacingDiffusions.Stochastic.StoppedConditionalMean

/-! Positive residual-time compact tests suffice for collision stopping.
The observation horizon is approached from below after conditional
expectation has replaced the truncated backward value by its terminal test. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

namespace MatrixBMDrift

def section3TruncatedBackward {Ω : Type*} {n : ℕ}
    (Q : MarkovSemigroup ℝ) (T S : Time) (F : Row n → ℝ)
    (X : Time → Ω → Row n) (s : Time) (ω : Ω) : ℝ :=
  independentTransitionAction (fun t x => Q.kernel t x) (T-min s S) F (X (min s S) ω)

theorem section3TruncatedBackward_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X)
    (Q : MarkovSemigroup ℝ) (T S : Time) (hST : S ≤ T)
    (F : Row n → ℝ) (hF : Continuous F)
    (hmarkov : ∀ s, s ≤ T → P[fun ω => F (X T ω) | ℱ s] =ᵐ[P]
      fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T-s) F (X s ω)) :
    Martingale (section3TruncatedBackward Q T S F X) ℱ P := by
  let R := independentSemigroup (fun _ : Fin n => Q)
  have hact (t : Time) : StronglyMeasurable
      (independentTransitionAction (fun t x => Q.kernel t x) t F) := by
    unfold independentTransitionAction
    have h := hF.measurable.stronglyMeasurable.integral_kernel (κ := R.kernel t)
    simpa only [R,independentSemigroup_kernel,independentTransitionAction] using h
  have hMa : StronglyAdapted ℱ (section3TruncatedBackward Q T S F X) := by
    intro s
    exact (hact _).comp_measurable
      (((hXa (min s S)).mono (ℱ.mono (min_le_left _ _))).measurable)
  have hMi (s : Time) : Integrable (section3TruncatedBackward Q T S F X s) P := by
    have he : section3TruncatedBackward Q T S F X s =ᵐ[P]
        P[fun ω => F (X T ω) | ℱ (min s S)] :=
      (hmarkov (min s S) ((min_le_right _ _).trans hST)).symm
    exact integrable_condExp.congr he.symm
  refine ⟨hMa,?_⟩
  intro i j hij
  by_cases hi : i ≤ S
  · have hj := (hmarkov (min j S) ((min_le_right _ _).trans hST)).symm
    have htower := condExp_condExp_of_le (μ := P) (f := fun ω => F (X T ω))
      (ℱ.mono (le_min hij hi)) (ℱ.le (min j S))
    exact (condExp_congr_ae (m := ℱ i) hj).trans (htower.trans (by
      change P[fun ω => F (X T ω) | ℱ i] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T-min i S) F (X (min i S) ω)
      rw [min_eq_left hi]
      exact hmarkov i (hi.trans hST)))
  · have hiS : S ≤ i := (lt_of_not_ge hi).le
    have he : section3TruncatedBackward Q T S F X j = section3TruncatedBackward Q T S F X i := by
      funext ω
      simp only [section3TruncatedBackward,min_eq_right hiS,min_eq_right (hiS.trans hij)]
    rw [he]
    exact (condExp_of_stronglyMeasurable (ℱ.le i) (hMa i) (hMi i)).eventuallyEq

theorem section3TruncatedBackward_continuous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (F : Row n →ᵇ ℝ) (X : Time → Ω → Row n)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (T S : Time) (hST : S < T) :
    ∀ᵐ ω ∂P, Continuous (fun s => section3TruncatedBackward Q T S F X s ω) := by
  filter_upwards [hc,hI] with ω hcω hIω
  exact continuous_truncated_backward_of_scalarPositiveTime _
    (fun t x _ => by let := Q.isMarkov t; infer_instance) hscalar F
    (fun t => X t ω) hcω hIω T S hST

/-- A collision observed strictly before the terminal horizon contributes
zero to the alternating terminal test. Only positive residual-time Feller
continuity along the actual interior path is used. -/
theorem section3_collision_before_terminal_alternating_integral_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T S : Time) (hST : S < T) (f : Row n → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : Function.support f ⊆ strictChamber n)
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T-s)
          (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in collisionEvent X S, chamberAlternatingExtension f (X T ω) ∂P) = 0 := by
  let A := chamberAlternatingExtension f
  have hA : Continuous A := continuous_chamberAlternatingExtension_of_support f hf hfs
  have hAc : HasCompactSupport A := hasCompactSupport_chamberAlternatingExtension_of_support f hfc hfs
  let F : Row n →ᵇ ℝ := (⟨⟨A,hA⟩,hAc⟩ : C_c(Row n,ℝ)).toBoundedContinuousFunction
  obtain ⟨C,hC⟩ := hAc.exists_bound_of_continuous hA
  have hC0 : 0 ≤ C := (norm_nonneg (A 0)).trans (hC _)
  let M := section3TruncatedBackward Q T S A X
  have hm : Martingale M ℱ P := section3TruncatedBackward_martingale P ℱ X hXa Q T S hST.le
    A hA hmarkov
  have hmc : ∀ᵐ ω ∂P, Continuous (fun s => M s ω) :=
    section3TruncatedBackward_continuous Q hscalar F X (ae_of_all _ hc) hI T S hST
  have hclock := cappedCollisionTime_isStoppingTime ℱ X hXa hc S
  obtain ⟨_,_,he⟩ := continuous_martingale_bounded_stopping_mean ℱ M hm hmc
    (cappedCollisionTime X S) hclock S (cappedCollisionTime_le X S)
  have he0 : (∫ ω, M 0 ω ∂P) = ∫ ω, A (X T ω) ∂P := by
    have h0 := hmarkov 0 bot_le
    calc
      _ = ∫ ω, P[fun ω => A (X T ω) | ℱ 0] ω ∂P := by
        apply integral_congr_ae
        filter_upwards [h0] with ω hω
        simpa only [M,section3TruncatedBackward,zero_min,tsub_zero] using hω.symm
      _ = _ := integral_condExp (ℱ.le 0)
  have hCS : MeasurableSet[ℱ S] (collisionEvent X S) := measurableSet_collisionEvent ℱ X hXa hc S
  have hCSm : MeasurableSet (collisionEvent X S) := ℱ.le S _ hCS
  let : ∀ t x, IsProbabilityMeasure (Q.kernel t x) := fun t x => by
    let := Q.isMarkov t
    infer_instance
  have hval : (fun ω => M (cappedCollisionTime X S ω) ω) =ᵐ[P]
      (collisionEvent X S)ᶜ.indicator (M S) := by
    apply ae_of_all
    intro ω
    by_cases hω : ω ∈ collisionEvent X S
    · rw [indicator_of_notMem (show ω ∉ (collisionEvent X S)ᶜ from not_not_intro hω)]
      change independentTransitionAction _ (T-min (cappedCollisionTime X S ω) S) A
        (X (min (cappedCollisionTime X S ω) S) ω) = 0
      rw [min_eq_left (cappedCollisionTime_le X S ω)]
      exact integral_chamberAlternatingExtension_product_eq_zero _ f
        (not_injective_at_cappedCollisionTime X S ω (hc ω) hω)
    · rw [indicator_of_mem (show ω ∈ (collisionEvent X S)ᶜ from hω)]
      change M (cappedCollisionTime X S ω) ω = M S ω
      rw [cappedCollisionTime_eq_terminal_of_no_collision X S ω (hc ω) hω]
  rw [integral_congr_ae hval,integral_indicator hCSm.compl] at he
  have hAi : Integrable (fun ω => A (X T ω)) P :=
    Integrable.of_bound (hA.measurable.comp (((hXa T).mono (ℱ.le T)).measurable)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have hcnd : (∫ ω in (collisionEvent X S)ᶜ, M S ω ∂P) =
      ∫ ω in (collisionEvent X S)ᶜ, A (X T ω) ∂P := by
    calc
      _ = ∫ ω in (collisionEvent X S)ᶜ, P[fun ω => A (X T ω) | ℱ S] ω ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hmarkov S hST.le)] with ω hω
        simpa only [M,section3TruncatedBackward,min_self] using hω.symm
      _ = _ := setIntegral_condExp (ℱ.le S) hAi hCS.compl
  have hsplit := integral_add_compl hCSm hAi
  rw [hcnd,he0] at he
  linarith only [hsplit,he]

/-- Approaching the collision horizon from below loses no alternating mass:
if the first collision occurs exactly at the terminal time, the terminal
alternating test itself is zero. -/
theorem section3_collision_terminal_alternating_integral_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T : Time) (hT : 0 < T) (f : Row n → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : Function.support f ⊆ strictChamber n)
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T-s)
          (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in collisionEvent X T, chamberAlternatingExtension f (X T ω) ∂P) = 0 := by
  let S (k : ℕ) : Time := T*((k:Time)/(k+1))
  have hS (k : ℕ) : S k < T := by
    apply mul_lt_of_lt_one_right hT
    exact (div_lt_one (by positivity : (0:Time) < k+1)).mpr (by simp)
  have hSLim : Tendsto S atTop (𝓝 T) := by
    simpa only [S,mul_one] using (tendsto_const_nhds (x := T)).mul (tendsto_natCast_div_add_atTop (1:Time))
  let Z := fun ω => chamberAlternatingExtension f (X T ω)
  let G (k : ℕ) := (collisionEvent X (S k)).indicator Z
  have hA : Continuous (chamberAlternatingExtension f) := continuous_chamberAlternatingExtension_of_support f hf hfs
  obtain ⟨C,hC⟩ := (hasCompactSupport_chamberAlternatingExtension_of_support f hfc hfs).exists_bound_of_continuous hA
  have hC0 : 0 ≤ C := (norm_nonneg (chamberAlternatingExtension f 0)).trans (hC _)
  have hZm : Measurable Z := hA.measurable.comp (((hXa T).mono (ℱ.le T)).measurable)
  have hCm (t : Time) : MeasurableSet (collisionEvent X t) :=
    ℱ.le t _ (measurableSet_collisionEvent ℱ X hXa hc t)
  have hGm (k : ℕ) : AEStronglyMeasurable (G k) P := (hZm.indicator (hCm _)).aestronglyMeasurable
  have hBound (k : ℕ) (ω : Ω) : ‖G k ω‖ ≤ C := by
    by_cases hh : ω ∈ collisionEvent X (S k)
    · simpa only [G,indicator_of_mem hh] using hC (X T ω)
    · simpa only [G,indicator_of_notMem hh,norm_zero] using hC0
  have hConv (ω : Ω) : Tendsto (fun k => G k ω) atTop
      (𝓝 ((collisionEvent X T).indicator Z ω)) := by
    by_cases hInj : Function.Injective (X T ω)
    · by_cases hColl : ω ∈ collisionEvent X T
      · obtain ⟨r,hr,hbad⟩ := hColl
        have hrT : r < T := lt_of_le_of_ne hr (by rintro rfl; exact hbad hInj)
        have hSoon : ∀ᶠ k in atTop, r < S k := (tendsto_order.mp hSLim).1 r hrT
        rw [indicator_of_mem (show ω ∈ collisionEvent X T from ⟨r,hr,hbad⟩)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hSoon] with k hk
        exact (indicator_of_mem (show ω ∈ collisionEvent X (S k) from ⟨r,hk.le,hbad⟩) Z).symm
      · have hz (k : ℕ) : G k ω = 0 := indicator_of_notMem (by
          rintro ⟨r,hr,hbad⟩
          exact hColl ⟨r,hr.trans (hS k).le,hbad⟩) Z
        simp only [G] at hz
        simp only [indicator_of_notMem hColl]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hz k).symm)
    · have hz : Z ω = 0 := chamberAlternatingExtension_eq_zero_of_not_injective f hInj
      have he : (fun k => G k ω) = fun _ => (0:ℝ) := by
        funext k
        by_cases hh : ω ∈ collisionEvent X (S k) <;> simp [G,hh,hz]
      have he' : (collisionEvent X T).indicator Z ω = 0 := by
        by_cases hh : ω ∈ collisionEvent X T <;> simp [hh,hz]
      rw [he,he']
      exact tendsto_const_nhds
  have hLim : Tendsto (fun k => ∫ ω, G k ω ∂P) atTop
      (𝓝 (∫ ω, (collisionEvent X T).indicator Z ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) hGm (integrable_const _)
      (fun k => ae_of_all _ (hBound k)) (ae_of_all _ hConv)
  have hMean (k : ℕ) : (∫ ω, G k ω ∂P) = 0 := by
    rw [integral_indicator (hCm _)]
    exact section3_collision_before_terminal_alternating_integral_zero P ℱ X hXa hc Q hI hscalar
      T (S k) (hS k) f hf hfc hfs hmarkov
  simp_rw [hMean] at hLim
  have he := tendsto_nhds_unique hLim tendsto_const_nhds
  rwa [integral_indicator (hCm T)] at he

/-- The exact pinned alternating-test collision identity requires only
positive-time interior Feller continuity, since stopping precedes the
terminal horizon before the final bounded limit. -/
theorem section3_killed_terminal_integral_eq_alternating_of_positiveTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X : Time → Ω → Row n) (hXa : StronglyAdapted ℱ X)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (Q : MarkovSemigroup ℝ) {I : Set ℝ}
    (hI : ∀ᵐ ω ∂P, ∀ t i, X t ω i ∈ I)
    (hscalar : ScalarPositiveTimeJointFellerOn (fun t x => Q.kernel t x) I)
    (T : Time) (hT : 0 < T) (x : Row n) (hx : StrictMono x)
    (hinit : ∀ᵐ ω ∂P, X 0 ω = x)
    (f : Row n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : Function.support f ⊆ strictChamber n)
    (hmarkov : ∀ s, s ≤ T →
      P[fun ω => chamberAlternatingExtension f (X T ω) | ℱ s] =ᵐ[P]
        fun ω => independentTransitionAction (fun t x => Q.kernel t x) (T-s)
          (chamberAlternatingExtension f) (X s ω)) :
    (∫ ω in (collisionEvent X T)ᶜ, f (X T ω) ∂P) =
      ∫ ω, chamberAlternatingExtension f (X T ω) ∂P := by
  have hzero := section3_collision_terminal_alternating_integral_zero P ℱ X hXa hc Q hI hscalar T hT
    f hf hfc hfs hmarkov
  have hA := continuous_chamberAlternatingExtension_of_support f hf hfs
  obtain ⟨C,hC⟩ := (hasCompactSupport_chamberAlternatingExtension_of_support f hfc hfs).exists_bound_of_continuous hA
  have hAi : Integrable (fun ω => chamberAlternatingExtension f (X T ω)) P :=
    Integrable.of_bound (hA.measurable.comp (((hXa T).mono (ℱ.le T)).measurable)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have hCS : MeasurableSet (collisionEvent X T) := ℱ.le T _ (measurableSet_collisionEvent ℱ X hXa hc T)
  have hs := integral_add_compl hCS hAi
  rw [hzero,zero_add] at hs
  refine (integral_congr_ae ?_).trans hs
  filter_upwards [ae_restrict_of_ae hinit,ae_restrict_mem hCS.compl] with ω hω0 hω
  apply (chamberAlternatingExtension_eq f ?_).symm
  exact strictMono_of_no_collision (fun s => X s ω) (hc ω) (hω0.symm ▸ hx) T (by
    intro s hs
    by_contra hbad
    exact hω ⟨s,hs,hbad⟩)

end MatrixBMDrift
