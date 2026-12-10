module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelFellerLiveRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowGlobal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowAgreement

/-! A moving lower wall replaces the scalar left Feller test. The stopped
right-test localization follows the public prefix-mean interface underlying
`MultilevelFellerLiveRow` at Interlacing Diffusions aa15237. No hypothesis on
the scalar lower Feller integral is used. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBuildRowCompact

namespace MatrixBMDrift

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {I : Set ℝ} {c : ℝ} {n : ℕ}
  {G : MultilevelBuildRowGeometry I I c n none none}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {ξ : Ω → ι → ℝ} {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ}
  (F : MultilevelBuildRowCompact P B hB ℱ hBa hind
    (fun z => Real.sqrt (2*a z)) b G w ξ Y)

private theorem right_clearance_pair (R : ScalarDiffusionRegularOn a b I) (j : ℕ) :
    ∃ p q : ℝ, p ∈ I ∧ q ∈ I ∧ p < q ∧ G.lower.charts.upper j < p := by
  let E := G.lower.charts
  have he := ((E.lower_initial j).trans (E.upper_initial j)).le
  have hu := E.inside j (show E.upper j ∈ Icc (E.lower j) (E.upper j) from ⟨he,le_rfl⟩)
  obtain ⟨l,u,hl,hu,hI⟩ := scalar_open_interval_margin R.isOpen hu
  exact ⟨(2*E.upper j+u)/3,(E.upper j+2*u)/3,
    hI ⟨by linarith,by linarith⟩,hI ⟨by linarith,by linarith⟩,
    by linarith,by change E.upper j < _; linarith⟩

include F in
private theorem right_contact_before_clearance
    {j k : ℕ} {i : ι} {ω : Ω} {t : ℝ≥0}
    (hClock : 0 < F.clock k ω) (hLower : 0 < F.lowerClock j ω)
    (ht : t ≤ F.clock k ω) (htj : t ≤ F.lowerClock j ω)
    {p : ℝ} (hClear : G.lower.charts.upper j < p)
    (hWall : F.path k t ω i = F.lower k i ω t ∨
      F.path k t ω i = F.upper k i ω t) : F.path k t ω i < p := by
  have hy (r : Fin (n+1)) : F.Z t ω r ∈
      Icc (G.lower.charts.lower j) (G.lower.charts.upper j) := by
    rw [← G.lower.frozen_eq F.Z j ω hLower htj]
    exact (G.lower.frozen_mem F.Z F.Z_continuous F.Z_order j ω t).2 r
  have hr : ∃ r, F.path k t ω i = F.Z t ω r := by
    rcases hWall with hl | hu
    · rcases F.lower_contact_of_eq k i ω hClock t ht hl with ⟨r,_,hr⟩ | ⟨e,_,he,_⟩
      · exact ⟨r,hr⟩
      · cases he
    · rcases F.upper_contact_of_eq k i ω hClock t ht hu with ⟨r,_,hr⟩ | ⟨e,_,he,_⟩
      · exact ⟨r,hr⟩
      · cases he
  obtain ⟨r,hr⟩ := hr
  exact hr.trans_lt ((hy r).2.trans_lt hClear)

include F in
private theorem right_localized_feller_mean
    (R : ScalarDiffusionRegularOn a b I) {k v p q : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (j : ℕ) (i : ι) (hClear : G.lower.charts.upper j < p) :
    let A := {ω | 0 < F.clock j ω}
    let f := fellerCutoffTest a b c k v p q false
    let Z (m : ℕ) (ω : Ω) := F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i
    ∃ M : ℝ, ∀ m, Integrable (A.indicator (fun ω => f (Z m ω))) P ∧
      (∫ ω, A.indicator (fun ω => f (Z m ω)) ω ∂P) ≤ M := by
  intro A f Z
  let r (m : ℕ) (t : ℝ≥0) (ω : Ω) := min (F.jointSensor m t ω) (F.q j t ω)
  let qA (m : ℕ) := multilevelInitialEventSensor A (r m)
  let T (m : ℕ) := min (scalarInteriorHorizon m) (scalarInteriorHorizon j)
  let τ (m : ℕ) := boundedClosedExitTime (qA m) (T m)
  have hA : MeasurableSet[ℱ 0] A := F.clock_pos_event j
  have hAm : MeasurableSet A := ℱ.le 0 A hA
  have hqa (m : ℕ) : StronglyAdapted ℱ (qA m) :=
    multilevelInitialEventSensor_adapted ℱ hA fun t =>
      (continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((F.jointSensor_adapted m t).prodMk (F.q_adapted j t))
  have hqc (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => qA m t ω) :=
    .of_forall fun ω => multilevelInitialEventSensor_continuous
      ((F.jointSensor_continuous m ω).min (F.q_continuous j ω))
  have hEval (m : ℕ) (ω : Ω) :
      τ m ω = A.indicator (fun v => min (F.clock m v) (F.lowerClock j v)) ω := by
    rw [show τ m ω = _ from multilevelInitialEventSensor_exit A (r m) (T m) ω]
    by_cases hm : ω ∈ A
    · simp only [indicator_of_mem hm,F.clock_eq m]
      exact boundedClosedExitTime_min_sensor_horizon (F.jointSensor m) (F.q j) _ _ ω
    · simp only [indicator_of_notMem hm]
  have hCut (m : ℕ) (ω : Ω) : τ m ω ≤ F.clock m ω := by
    rw [hEval]
    by_cases hm : ω ∈ A
    · rw [indicator_of_mem hm]
      exact min_le_left _ _
    · rw [indicator_of_notMem hm]
      exact bot_le
  have hWall (m : ℕ) : ∀ᵐ ω ∂P, 0 < τ m ω → ∀ t ≤ τ m ω,
      (F.path m t ω i = F.lower m i ω t ∨ F.path m t ω i = F.upper m i ω t) →
        F.path m t ω i < p := by
    apply Eventually.of_forall
    intro ω h t ht hw
    have hω : ω ∈ A := by
      by_contra hn
      rw [hEval,indicator_of_notMem hn] at h
      exact (lt_irrefl (0 : ℝ≥0)) h
    have hT : t ≤ F.lowerClock j ω := by
      rw [hEval,indicator_of_mem hω] at ht
      exact ht.trans (min_le_right _ _)
    exact right_contact_before_clearance F (h.trans_le (hCut m ω))
      (hω.trans_le (F.clock_le_lower j ω)) (ht.trans (hCut m ω)) hT hClear hw
  obtain ⟨C,hC⟩ := F.exists_feller_test_prefix_means R hc hk hv hp hq hpq
    (fun _ h => by cases h) (fun _ h => by cases h) false rfl i qA hqa hqc T hCut hWall
  obtain ⟨U,_,hUD,hTest,_⟩ := feller_test_regular_on_domain
    (G := G) R hc hk hv hp hq hpq false rfl
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hTest.continuousOn.mono ((G.outer_mem j).trans hUD))
  refine ⟨max M 0 + (C : ℝ)*(scalarInteriorHorizon j : ℝ),?_⟩
  intro m
  have hOff : ∀ ω, ω ∉ A → f (F.path m (τ m ω) ω i) = f (F.path m 0 ω i) := by
    intro ω h
    rw [hEval,indicator_of_notMem h]
  obtain ⟨hInt,hMean⟩ := multilevel_initialEvent_mean_le hAm (hC m).2.1 (hC m).1
    (.of_forall hOff) ((C : ℝ)*(T m : ℝ)) (hC m).2.2
  have he : A.indicator (fun ω => f (F.path m (τ m ω) ω i)) =
      A.indicator (fun ω => f (Z m ω)) := by
    ext ω
    by_cases h : ω ∈ A
    · simp only [indicator_of_mem h,hEval,Z]
    · simp only [indicator_of_notMem h]
  rw [he] at hInt hMean
  refine ⟨hInt,hMean.trans (add_le_add ?_ ?_)⟩
  · have hBound : A.indicator (fun ω => f (F.path m 0 ω i)) ≤ᵐ[P] fun _ => max M 0 := by
      filter_upwards [F.ae_initial_mem_outer_of_positive_clock j] with ω hb
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (le_abs_self _).trans ((hM _ (hb h m i)).trans (le_max_left _ _))
      · rw [indicator_of_notMem h]
        exact le_max_right _ _
    have hm := integral_mono_ae ((hC m).1.indicator hAm) (integrable_const (max M 0)) hBound
    rwa [integral_const,probReal_univ,one_smul] at hm
  · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _)) C.coe_nonneg

variable {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (L : ℝ≥0) (K : ℕ → ℝ≥0)
  (hb : ∀ j, LipschitzOnWith L b (Icc (G.outerLower j) (G.outerUpper j)))
  (hNoise : ∀ j, ∀ x ∈ Icc (G.outerLower j) (G.outerUpper j),
    ∀ y ∈ Icc (G.outerLower j) (G.outerUpper j), x ≠ y →
      (Real.sqrt (2*a x)-Real.sqrt (2*a y))^2 ≤ (K j : ℝ)*ρ |x-y|)

/-- Each moving lower wall excludes left chart escape. Only the scalar
right Feller test is required for the exact glued original row. -/
theorem ae_lifetime_eq_top_of_right_feller_and_all_moving_lower
    (R : ScalarDiffusionRegularOn a b I) {k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigmaU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hMoving : ∀ i, ∃ r, w.lower i = some r) :
    ∀ᵐ ω ∂P, (F.toStages hρ L K hb hNoise).lifetime ω = ⊤ := by
  classical
  choose p q hp hq hpq hClear using fun j => right_clearance_pair (G := G) R j
  let A (j : ℕ) : Set Ω := {ω | 0 < F.clock j ω}
  let f (j : ℕ) := fellerCutoffTest a b c k v (p j) (q j) false
  let Z (j : ℕ) (i : ι) (m : ℕ) (ω : Ω) :=
    F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i
  let d (j : ℕ) (_ : ι) (m : ℕ) := f j (fellerCutoffEnd G.inner false m)
  let W (j : ℕ) (i : ι) (m : ℕ) := (A j).indicator fun ω => f j (Z j i m ω)
  change ∀ᵐ ω ∂P, (⨆ m, (F.clock m ω : WithTop ℝ≥0)) = ⊤
  apply ae_multilevel_lifetime_eq_top_of_localized_feller A W d F.clock F.lowerClock
    F.ae_exists_positive_clock_and_lowerClock_gt
  · intro j i
    exact right_localized_feller_mean F R hc hk hv (hp j) (hq j) (hpq j) j i (hClear j)
  · intro j i m
    obtain ⟨_,_,_,_,hPos⟩ := feller_test_regular_on_domain
      (G := G) R hc hk hv (hp j) (hq j) (hpq j) false rfl
    apply Eventually.of_forall
    intro ω
    by_cases hω : ω ∈ A j
    · rw [show W j i m ω = f j (Z j i m ω) from indicator_of_mem hω _]
      exact hPos _ (G.outer_mem m ((F.family m).domain i ω _))
    · rw [show W j i m ω = 0 from indicator_of_notMem hω _]
      exact le_rfl
  · intro j i
    exact fellerCutoffTest_tendsto G.inner R hc hk hv (hp j) (hq j) (hpq j) false hSigmaU
  · intro j
    filter_upwards [F.ae_eventually_artificial_hit_of_early j,
      F.ae_clock_monotone hρ L K hb hNoise] with ω hHit hMono hA hEarly
    filter_upwards [hHit hA hEarly,eventually_ge_atTop j] with m hm hjm
    obtain ⟨i,hi⟩ := hm
    have hPositive : 0 < F.clock m ω := hA.trans_le (hMono hjm)
    have hLower : 0 < F.lowerClock j ω := hA.trans_le (F.clock_le_lower j ω)
    rcases hi with ⟨_,hx⟩ | ⟨_,hx⟩
    · obtain ⟨r,hr⟩ := hMoving i
      have hBound := (F.path_bounds m i ω (F.clock m ω) le_rfl).1
      rw [F.lowerWall_eq m i ω (F.clock m ω)
        (hPositive.trans_le (F.clock_le_lower m ω)) (F.clock_le_lower m ω),hr,
        Option.elim_some] at hBound
      have hY : G.lower.charts.lower j ≤ F.Z (F.clock m ω) ω r := by
        rw [← G.lower.frozen_eq F.Z j ω hLower (hEarly m).le]
        exact ((G.lower.frozen_mem F.Z F.Z_continuous F.Z_order j ω (F.clock m ω)).2 r).1
      have hBad := hY.trans (hBound.trans_eq hx)
      exact ((G.inner.lower_antitone hjm).trans_lt (G.lower_padding j).1).not_ge hBad |>.elim
    · refine ⟨i,?_⟩
      change _ ≤ (A j).indicator (fun v => f j (Z j i m v)) ω
      rw [indicator_of_mem hA]
      change f j (G.inner.upper m) ≤
        f j (F.path m (min (F.clock m ω) (F.lowerClock j ω)) ω i)
      rw [min_eq_left (hEarly m).le,hx]

/-- The cofinal row has original coordinate equations and both original
adapted regulators on every requested finite or random prefix. -/
theorem exists_originalRowPrefix_of_right_feller_and_all_moving_lower
    (R : ScalarDiffusionRegularOn a b I) {k v : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hSigmaU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hMoving : ∀ i, ∃ r, w.lower i = some r)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (r : Ω → ℝ≥0) :
    let S := F.toStages hρ L K hb hNoise
    ∃ Q : MultilevelOriginalRowPrefix P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b w none none
      S.path Y S.lowerPush S.upperPush r,
      (∀ i, StronglyAdapted ℱ (fun t ω => (Q.equation i).lowerPush ω t) ∧
        StronglyAdapted ℱ (fun t ω => (Q.equation i).upperPush ω t)) ∧
      ∀ᵐ ω ∂P, ∀ t i, (Q.equation i).lowerPush ω t = S.lowerPush t ω i ∧
        (Q.equation i).upperPush ω t = S.upperPush t ω i := by
  let S := F.toStages hρ L K hb hNoise
  have hLife := ae_lifetime_eq_top_of_right_feller_and_all_moving_lower
    F hρ L K hb hNoise R hc hk hv hSigmaU hMoving
  exact S.exists_originalRowPrefix_with_adaptedPushes hLife hNull hY
    (fun _ h => by cases h) (fun _ h => by cases h) r

end MatrixBMDrift
