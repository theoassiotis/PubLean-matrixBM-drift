module

public import MatrixBMDrift.Section5BesqDriftedExitLaw
public import MatrixBMDrift.BesqTraceExit
public import Mathlib.MeasureTheory.Measure.Real

/-! Quantitative finite-horizon exit comparison using normalization and
local continuity of the exact gauge ratio. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- A normalized density close to one on a high-probability event controls
every other event; its values outside that event need no upper bound. -/
theorem normalized_tilt_event_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞)
    [IsProbabilityMeasure (P.withDensity f)] {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hlo : ∀ ω ∈ B, ENNReal.ofReal (1-η) ≤ f ω)
    (hhi : ∀ ω ∈ B, f ω ≤ ENNReal.ofReal (1+η)) :
    (P.withDensity f).real A ≤ (1+η) * P.real A + η + P.real Bᶜ := by
  let Q := P.withDensity f
  have hL : ENNReal.ofReal (1-η) * P B ≤ Q B := by
    rw [show Q B = ∫⁻ ω in B, f ω ∂P from withDensity_apply _ hB]
    calc
      _ = ∫⁻ _ω in B, ENNReal.ofReal (1-η) ∂P := by
        rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_mem hB).mono fun ω hω => hlo ω hω)
  have hU : Q (A∩B) ≤ ENNReal.ofReal (1+η) * P A := by
    rw [show Q (A∩B) = ∫⁻ ω in A∩B, f ω ∂P from withDensity_apply _ (hA.inter hB)]
    calc
      _ ≤ ∫⁻ _ω in A∩B, ENNReal.ofReal (1+η) ∂P :=
        lintegral_mono_ae ((ae_restrict_mem (hA.inter hB)).mono fun ω hω => hhi ω hω.2)
      _ = ENNReal.ofReal (1+η) * P (A∩B) := by
        rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) zero_le
  have hLreal := ENNReal.toReal_mono (measure_ne_top Q B) hL
  have hUreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)) hU
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hη₁)] at hLreal
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ 1+η)] at hUreal
  change (1-η)*P.real B ≤ Q.real B at hLreal
  change Q.real (A∩B) ≤ (1+η)*P.real A at hUreal
  have hPartition : Q.real A ≤ Q.real (A∩B) + Q.real Bᶜ :=
    (measureReal_mono (show A ⊆ (A∩B) ∪ Bᶜ by tauto)).trans (measureReal_union_le _ _)
  have hQc := measureReal_add_measureReal_compl (μ := Q) hB
  have hPc := measureReal_add_measureReal_compl (μ := P) hB
  rw [probReal_univ] at hQc hPc
  have hNon : 0 ≤ P.real Bᶜ := measureReal_nonneg
  dsimp only [Q] at *
  nlinarith

/-- Continuity through the origin makes the exact real terminal/initial
ratio uniformly close to one when time and both spectra are small. -/
theorem exists_besqDrift_ratio_near_one {n : ℕ} {ν η : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
      ∀ (t : Time) (x y : ClosedChamber n), t < T → ‖x.val‖ < r → ‖y.val‖ < r →
        |Real.exp (-(∑ i, μ.val i)*(t:ℝ)/2) *
          besqDriftGauge ν μ.val y.val / besqDriftGauge ν μ.val x.val - 1| < η := by
  let zero : ClosedChamber n := ⟨0,⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩⟩
  let z₀ : Time × (ClosedChamber n × ClosedChamber n) := (0,(zero,zero))
  let F (z : Time × (ClosedChamber n × ClosedChamber n)) : ℝ :=
    Real.exp (-(∑ i, μ.val i)*(z.1:ℝ)/2) *
      besqDriftGauge ν μ.val z.2.2.val / besqDriftGauge ν μ.val z.2.1.val
  have hg : Continuous (fun x : ClosedChamber n => besqDriftGauge ν μ.val x.val) :=
    (continuousOn_besqDriftGauge hν μ.val hμ).comp_continuous continuous_subtype_val
      (fun x => x.property.2)
  have hF : Continuous F := by
    apply Continuous.div
    · exact (Real.continuous_exp.comp (by fun_prop)).mul (hg.comp (continuous_snd.comp continuous_snd))
    · exact hg.comp (continuous_fst.comp continuous_snd)
    · intro z
      exact (besqDriftGauge_pos_closed hν μ.val hμ μ.property.1 z.2.1).ne'
  have hF₀ : F z₀ = 1 := by
    dsimp [F,z₀]
    rw [mul_zero,zero_div,Real.exp_zero,one_mul,
      div_self (besqDriftGauge_pos_closed hν μ.val hμ μ.property.1 zero).ne']
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hF.continuousAt η hη
  let T : Time := Real.toNNReal (r/2)
  have hT : 0 < T := Real.toNNReal_pos.mpr (by linarith)
  refine ⟨r,hr,T,hT,?_⟩
  intro t x y ht hx hy
  have htR : (t:ℝ) < r := by
    have h := NNReal.coe_lt_coe.mpr ht
    rw [Real.coe_toNNReal _ (by linarith : 0 ≤ r/2)] at h
    linarith
  have hdt : dist t 0 < r := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg t)]
    exact htR
  have hd : dist (t,(x,y)) z₀ < r := by
    simp only [z₀,Prod.dist_eq,max_lt_iff,Subtype.dist_eq,zero,dist_zero_right]
    exact ⟨hdt,⟨hx,hy⟩⟩
  have h := hnear hd
  rw [hF₀,Real.dist_eq] at h
  exact h

/-- Quantitative exit control under the normalized terminal tilt. Central
control at the exit radius and at the gauge-continuity radius suffices. -/
theorem besqDriftHorizon_exit_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν η r : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (P : Measure C(Time,Chamber n))
    (hP : HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν))
    (hstart : ∀ᵐ p ∂P, p 0 = x) (hx : ‖x.val‖ < r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (T : Time)
    (hratio : ∀ a b : ClosedChamber n, ‖a.val‖ < r → ‖b.val‖ < r →
      |Real.exp (-(∑ i, μ.val i)*(T:ℝ)/2) *
        besqDriftGauge ν μ.val b.val / besqDriftGauge ν μ.val a.val - 1| < η)
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hExit : P (PositiveTimePathLaw.elapsedExit
      (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 ε T) ≤ ENNReal.ofReal δ)
    (hNear : P (PositiveTimePathLaw.elapsedExit
      (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 r T) ≤ ENNReal.ofReal δ) :
    besqDriftHorizonMeasure P ν μ.val T (PositiveTimePathLaw.elapsedExit
      (⟨Subtype.val,continuous_subtype_val⟩ : C(Chamber n,Row n)) 0 ε T) ≤
        ENNReal.ofReal ((2+η)*δ+η) := by
  letI := hP.1
  let H := besqDriftHorizonMeasure P ν μ.val T
  letI : IsProbabilityMeasure H :=
    (besqDriftHorizon_probability_and_consistency hν μ hμ S P hP).1 T
  let incl : C(Chamber n,Row n) := ⟨Subtype.val,continuous_subtype_val⟩
  let A := PositiveTimePathLaw.elapsedExit incl 0 ε T
  let B := {p : C(Time,Chamber n) | ‖(p 0).val‖ < r ∧ ‖(p T).val‖ < r}
  let f := processDoobDensity (fun t (p : C(Time,Chamber n)) => p t)
    (besqDriftGaugeWeight ν μ.val) (besqDriftDiscount μ.val) T
  have hB : MeasurableSet B := by
    apply MeasurableSet.inter
    · exact measurableSet_lt
        ((measurable_norm.comp measurable_subtype_coe).comp (ContinuousMap.measurable_eval 0)) measurable_const
    · exact measurableSet_lt
        ((measurable_norm.comp measurable_subtype_coe).comp (ContinuousMap.measurable_eval T)) measurable_const
  have hf (p : C(Time,Chamber n)) : f p = ENNReal.ofReal
      (Real.exp (-(∑ i, μ.val i)*(T:ℝ)/2) *
        besqDriftGauge ν μ.val (p T).val / besqDriftGauge ν μ.val (p 0).val) := by
    dsimp [f,processDoobDensity,besqDriftGaugeWeight,besqDriftDiscount]
    rw [ENNReal.ofReal_div_of_pos
      (besqDriftGauge_pos_closed hν μ.val hμ μ.property.1
        ⟨(p 0).val,⟨fun i => ((p 0).property.1 i).le,(p 0).property.2.monotone⟩⟩),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hBounds (p : C(Time,Chamber n)) (hp : p ∈ B) :
      ENNReal.ofReal (1-η) ≤ f p ∧ f p ≤ ENNReal.ofReal (1+η) := by
    have h := hratio
      ⟨(p 0).val,⟨fun i => ((p 0).property.1 i).le,(p 0).property.2.monotone⟩⟩
      ⟨(p T).val,⟨fun i => ((p T).property.1 i).le,(p T).property.2.monotone⟩⟩ hp.1 hp.2
    rw [hf]
    constructor <;> apply ENNReal.ofReal_le_ofReal
    · linarith [neg_abs_le (Real.exp (-(∑ i, μ.val i)*(T:ℝ)/2) *
        besqDriftGauge ν μ.val (p T).val / besqDriftGauge ν μ.val (p 0).val - 1)]
    · linarith [le_abs_self (Real.exp (-(∑ i, μ.val i)*(T:ℝ)/2) *
        besqDriftGauge ν μ.val (p T).val / besqDriftGauge ν μ.val (p 0).val - 1)]
  have hC : P Bᶜ ≤ P (PositiveTimePathLaw.elapsedExit incl 0 r T) := by
    apply measure_mono_ae
    filter_upwards [hstart] with p hp hn
    refine ⟨T,le_rfl,?_⟩
    change r ≤ dist (p T).val 0
    rw [dist_zero_right]
    apply le_of_not_gt
    intro hb
    exact hn ⟨by rw [hp]; exact hx,hb⟩
  haveI : IsProbabilityMeasure (P.withDensity f) := inferInstanceAs (IsProbabilityMeasure H)
  have hbound := normalized_tilt_event_bound P f hη hη₁ A B
    (PositiveTimePathLaw.measurableSet_elapsedExit _ _ _ _) hB
    (fun p hp => (hBounds p hp).1) (fun p hp => (hBounds p hp).2)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hExit
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC.trans hNear)
  rw [ENNReal.toReal_ofReal hδ] at he hn
  change P.real A ≤ δ at he
  change P.real Bᶜ ≤ δ at hn
  have hreal : H.real A ≤ (2+η)*δ+η := by
    change H.real A ≤ (1+η)*P.real A+η+P.real Bᶜ at hbound
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top H A)]
  exact ENNReal.ofReal_le_ofReal hreal

end MatrixBMDrift
