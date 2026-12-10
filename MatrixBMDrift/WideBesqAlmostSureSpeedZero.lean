module
public import MatrixBMDrift.WideBesqAlmostSureSpeed
public import MatrixBMDrift.WideBesqAlmostSureSpeedEndpointAC
public import MatrixBMDrift.BesqVandermondeRestart
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import InterlacingDiffusions.Kernel.MarkovInitialMixtureDensity
/-! Zero-start extension by absolute continuity of the true future path
law after time one. The Radon--Nikodym tilt changes only the actual initial
endpoint distribution; all chronological transition laws are retained. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Absolute continuity of initial marginals lifts to full continuous-path
laws for processes having the same actual Markov transitions. -/
theorem continuousPathLaw_absolutelyContinuous_of_initial
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {R : Measure Ξ} {X : Time → Ω → ℝ} {Y : Time → Ξ → ℝ}
    {Q : MarkovSemigroup ℝ} (hX : HasMarkovLaw P X Q) (hY : HasMarkovLaw R Y Q)
    (hInit : R.map (Y 0) ≪ P.map (X 0))
    (F : Ω → C(Time,ℝ)) (hF : Measurable F) (G : Ξ → C(Time,ℝ)) (hG : Measurable G)
    (hFX : ∀ t, (X t) =ᵐ[P] fun ω => F ω t)
    (hGY : ∀ t, (Y t) =ᵐ[R] fun ω => G ω t) : R.map G ≪ P.map F := by
  letI : IsProbabilityMeasure P := hX.1
  letI : IsProbabilityMeasure R := hY.1
  let w := (R.map (Y 0)).rnDeriv (P.map (X 0))
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  let V := P.withDensity (w ∘ X 0)
  have hSm := fun t => (hX.2.1 t).stronglyMeasurable
  have hNat : HasNaturalMarkovProperty P X hSm Q.transitionFamily := by
    intro s t hst f hf C hC
    exact hX.condExp_bounded f hf C hC hst
  have hV := hasMarkovFiniteDimensionalLaws_withDensity_initial P X hSm Q.transitionFamily hNat w hw
  have hRN : (P.map (X 0)).withDensity w = R.map (Y 0) :=
    Measure.withDensity_rnDeriv_eq _ _ hInit
  rw [hRN] at hV
  have hVmap : V.map (X 0) = R.map (Y 0) := hV.initial
  letI : IsProbabilityMeasure (V.map (X 0)) := hVmap ▸ inferInstance
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_of_map (hX.2.1 0).aemeasurable
  have hAC : V ≪ P := withDensity_absolutelyContinuous _ _
  have hEq := map_continuousPath_eq_of_common_finite_markov_laws V R F hF G hG
    X hX.2.1 Y hY.2.1 id measurable_id
    (fun t => hAC.ae_le (hFX t)) hGY (R.map (Y 0)) Q.transitionFamily hV
    (section5_markovFDD_of_hasMarkovLaw hY)
  rw [← hEq]
  exact hAC.map hF

/-- Actual time-one future record. -/
def wideBesqTimeOnePath (w : RealPath) : C(Time,ℝ) :=
  ⟨fun t => w.val (1+t),w.property.comp (continuous_const.add continuous_id)⟩

theorem measurable_wideBesqTimeOnePath : Measurable wideBesqTimeOnePath :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply (1+t)).comp measurable_subtype_coe

/-- For every pair of nonnegative starts, their complete future continuous
laws after time one are mutually absolutely continuous. -/
theorem IsWideBESQ.timeOnePath_absolutelyContinuous {δ rate x y : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L)
    (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x) (hy : 0≤y) :
    (L x).map wideBesqTimeOnePath ≪ (L y).map wideBesqTimeOnePath := by
  apply continuousPathLaw_absolutelyContinuous_of_initial
    ((h.hasMarkovLaw_canonical hδ hr hy).shift 1)
    ((h.hasMarkovLaw_canonical hδ hr hx).shift 1)
    (by simpa only [add_zero] using h.endpoint_absolutelyContinuous hδ hr hx hy 1 (by norm_num))
    wideBesqTimeOnePath measurable_wideBesqTimeOnePath wideBesqTimeOnePath measurable_wideBesqTimeOnePath
  · intro t; exact ae_of_all _ fun _ => rfl
  · intro t; exact ae_of_all _ fun _ => rfl

private theorem tendsto_time_one_add_iff (f : Time → ℝ) (a : ℝ) :
    Tendsto (fun t => f (1+t)) atTop (𝓝 a) ↔ Tendsto f atTop (𝓝 a) := by
  constructor
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨1+T,fun t ht => ?_⟩
    have h1 : (1:Time)≤t := le_self_add.trans ht
    have hsub : T≤t-1 := (le_tsub_iff_right h1).mpr (by simpa only [add_comm] using ht)
    have hEq : 1+(t-1)=t := add_tsub_cancel_of_le h1
    simpa only [hEq] using hT (t-1) hsub
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp h ε hε
    exact ⟨T,fun t ht => hT (1+t) (ht.trans le_add_self)⟩

private theorem measurableSet_timeOne_speed (a : ℝ) :
    MeasurableSet {f : C(Time,ℝ) | Tendsto (fun t : Time => f t/((1:Time)+t:ℝ)^2) atTop (𝓝 a)} := by
  have hEq (f : C(Time,ℝ)) :
      Tendsto (fun t : Time => f t/((1:Time)+t:ℝ)^2) atTop (𝓝 a) ↔
        ∀ m : ℕ, ∃ N : ℕ, ∀ t : Time, (N:Time)≤t →
          dist (f t/((1:Time)+t:ℝ)^2) a ≤ 1/((m:ℝ)+1) := by
    rw [Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff]
    simp only [true_imp_iff,Metric.mem_closedBall]
    constructor
    · intro h m
      obtain ⟨T,hT⟩ := eventually_atTop.mp (h m)
      obtain ⟨N,hN⟩ := exists_nat_ge T
      exact ⟨N,fun t ht => hT t (hN.trans ht)⟩
    · intro h m
      obtain ⟨N,hN⟩ := h m
      exact eventually_atTop.mpr ⟨(N:Time),hN⟩
  simp only [hEq,Set.ofPred_forall,Set.ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _ht
  exact isClosed_le (((continuous_eval_const t).div_const (((1:Time)+t:ℝ)^2)).dist continuous_const) continuous_const

/-- Source Eq.(16) at zero, in the entrance-compatible dimension range:
the true continuous-time future law is dominated by a positive-start law. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_zero {δ rate : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L)
    (hδ : 2≤δ) (hr : 0≤rate) :
    ∀ᵐ w ∂L 0, Tendsto (fun t : Time => w.val t/(t:ℝ)^2) atTop (𝓝 (2*rate)) := by
  have hPositive := h.ae_tendsto_quadratic_speed hδ hr (by norm_num : (0:ℝ)<1)
  have hFuture : ∀ᵐ f ∂(L 1).map wideBesqTimeOnePath,
      Tendsto (fun t : Time => f t/((1:Time)+t:ℝ)^2) atTop (𝓝 (2*rate)) := by
    apply (ae_map_iff measurable_wideBesqTimeOnePath.aemeasurable (measurableSet_timeOne_speed (2*rate))).mpr
    filter_upwards [hPositive] with w hw
    exact (tendsto_time_one_add_iff (fun t => w.val t/(t:ℝ)^2) (2*rate)).mpr hw
  have hZero := (h.timeOnePath_absolutelyContinuous hδ hr (by norm_num : (0:ℝ)≤0)
    (by norm_num : (0:ℝ)≤1)).ae_le hFuture
  have hRead := (ae_map_iff measurable_wideBesqTimeOnePath.aemeasurable (measurableSet_timeOne_speed (2*rate))).mp hZero
  filter_upwards [hRead] with w hw
  exact (tendsto_time_one_add_iff (fun t => w.val t/(t:ℝ)^2) (2*rate)).mp hw

/-- All nonnegative starts in the dimension range supported by the checked
wide-BESQ entrance construction, including a zero smallest rate. -/
theorem IsWideBESQ.ae_tendsto_quadratic_speed_nonnegative {δ rate x : ℝ}
    {L : ℝ → Measure RealPath} (h : IsWideBESQ δ rate L)
    (hδ : 2≤δ) (hr : 0≤rate) (hx : 0≤x) :
    ∀ᵐ w ∂L x, Tendsto (fun t : Time => w.val t/(t:ℝ)^2) atTop (𝓝 (2*rate)) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    exact h.ae_tendsto_quadratic_speed_zero hδ hr
  · exact h.ae_tendsto_quadratic_speed hδ hr hx

end MatrixBMDrift
