module

public import MatrixBMDrift.Section5BesqArrayOriginJointAttachment
public import MatrixBMDrift.Section5BesqArrayOriginPushAbsolute
public import MatrixBMDrift.Section5BesqArrayOriginPushContactBound
public import InterlacingDiffusions.Stochastic.EqualPositiveTimeCoincidence

/-! The zero-start BESQ array has a continuous joint law with both actual
regulators and the independent vector Brownian driver. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw

namespace MatrixBMDrift

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The uniform Gibbs curvature bound controls each original lower and upper
push on every actual restart shell. -/
theorem besqOrigin_native_linear_push_bound
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ A : ∀ a : PositiveTime, BesqGibbsArrayTail (Nat.succ_pos j) δ μ a,
        BesqJointNativeLinearPushBound A C := by
  obtain ⟨C,hC,hCost⟩ := AppendixB.exists_zeroEntranceArrayLaw_curvature_bound j δ hδ μ hμ
  refine ⟨C,hC,?_⟩
  intro A lower i k
  let a : PositiveTime := ⟨besqJointRestartTime (k+1),besqJointRestartTime_pos (k+1)⟩
  let d : Time := besqJointRestartTime k-besqJointRestartTime (k+1)
  let B := A a
  let : IsProbabilityMeasure B.measure := B.reflected.1
  have hadd : a.val+d=besqJointRestartTime k :=
    add_tsub_cancel_of_le (InterlacingDiffusions.Reflection.initialContactTime_antitone (Nat.le_succ k))
  have htime : besqJointRestartTime k ≤ 1 := by
    calc
      besqJointRestartTime k ≤ besqJointRestartTime 0 :=
        InterlacingDiffusions.Reflection.initialContactTime_antitone (Nat.zero_le k)
      _ = 1 := by simp [besqJointRestartTime,InterlacingDiffusions.Reflection.initialContactTime]
  have hLaw (r : Time) : B.measure.map (B.position r) =
      besqZeroEntranceGibbs (Nat.succ_pos j) δ μ (a.val+r) :=
    proposition57_besq_zero _ δ hδ μ hμ B.measure B.position B.driver B.lowerPush B.upperPush
      a.val r a.property B.initial_law B.reflected
  have hBound (v : Particle (j+1)) (hv : lowerNeighbor i = some (v.1.val,v.2.val) ∨
      upperNeighbor i = some (v.1.val,v.2.val)) (ε : ℝ) (hε : 0 < ε) (r : Time) (hr : r ≤ d) :
      (∫⁻ x, ENNReal.ofReal (besqGapHalfCurvatureCost ε (x i.1 i.2) (x v.1 v.2))
        ∂besqZeroEntranceGibbs (Nat.succ_pos j) δ μ (a.val+r)) ≤ C :=
    hCost (a.val+r) (a.property.trans_le (show a.val ≤ a.val+r from le_self_add))
      ((add_le_add_right hr a.val).trans (hadd ▸ htime)) ε hε i v hv
  change (∫⁻ ω, ENNReal.ofReal (if lower then B.lowerPush d ω i.1 i.2 else B.upperPush d ω i.1 i.2)
    ∂B.measure) ≤ C * (d : ℝ≥0∞)
  cases lower
  · simp only [Bool.false_eq_true,if_false]
    cases hN : upperNeighbor i with
    | none =>
      have hZero : ∀ᵐ ω ∂B.measure, ENNReal.ofReal (B.upperPush d ω i.1 i.2)=0 := by
        filter_upwards [B.reflected.2.2.2.2.2.2.2.1] with ω hg
        have h := (hg.2.2 i).2.2.2.2.1 (by simp [hN]) d
        simpa only [ENNReal.ofReal_zero] using congrArg ENNReal.ofReal h
      rw [lintegral_congr_ae hZero,lintegral_zero]
      exact zero_le
    | some v =>
      obtain ⟨p,hv,hlt⟩ := upperNeighbor_particle_exists i v hN
      rw [hv] at hN
      have hip : i ≠ p := fun h => (lt_irrefl i.1.val) (h ▸ hlt)
      simpa only [ENNReal.ofReal_coe_nnreal] using
        B.reflected.besq_entrance_upper_absolute_push_expectation _ δ hδ μ hμ
          a.val a.property hLaw i p hip hN d C (hBound p (Or.inr hN))
  · simp only [ite_true]
    cases hN : lowerNeighbor i with
    | none =>
      have hZero : ∀ᵐ ω ∂B.measure, ENNReal.ofReal (B.lowerPush d ω i.1 i.2)=0 := by
        filter_upwards [B.reflected.2.2.2.2.2.2.2.1] with ω hg
        have h := (hg.2.2 i).1.2.2.2.1 (by simp [hN]) d
        simpa only [ENNReal.ofReal_zero] using congrArg ENNReal.ofReal h
      rw [lintegral_congr_ae hZero,lintegral_zero]
      exact zero_le
    | some v =>
      obtain ⟨p,hv,hlt⟩ := lowerNeighbor_particle_exists i v hN
      rw [hv] at hN
      have hip : i ≠ p := fun h => (lt_irrefl i.1.val) (h ▸ hlt)
      simpa only [ENNReal.ofReal_coe_nnreal] using
        B.reflected.besq_entrance_lower_absolute_push_expectation _ δ hδ μ hμ
          a.val a.property hLaw i p hip hN d C (hBound p (Or.inl hN))

/-- A continuous array is determined by its positive-time restriction. -/
theorem measurableEmbedding_besqOrigin_puncture (n : ℕ) :
    MeasurableEmbedding (puncture (E := HalfArray n)) := by
  apply measurable_puncture.measurableEmbedding
  intro f g h
  apply ContinuousMap.ext
  intro t
  by_cases ht : 0 < t
  · exact DFunLike.congr_fun h (⟨t,ht⟩ : PositiveTime)
  · have ht0 : t=0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    let : NeBot zeroGerm := zeroGerm_neBot
    have htime : Tendsto (Subtype.val : PositiveTime → Time) zeroGerm (𝓝 0) := tendsto_comap
    have hf := (f.continuous.continuousAt (x := 0)).tendsto.comp htime
    have hg := (g.continuous.continuousAt (x := 0)).tendsto.comp htime
    exact tendsto_nhds_unique hf (hg.congr (fun t => (DFunLike.congr_fun h t).symm))

/-- The continuous zero-start law carries the actual positions, each
separate regulator and the driver. Every positive centered joint tail
agrees with its original reflected Gibbs-started solution. -/
theorem exists_besq_array_origin_joint_continuous
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) :
    ∃ (P : Measure C(Time,HalfArray (j+1)))
      (A : ∀ a : PositiveTime, BesqGibbsArrayTail (Nat.succ_pos j) δ μ a)
      (R : ∀ a : PositiveTime, BesqGibbsArraySample (j+1) → C(Time,BesqArrayJointRecord (j+1)))
      (Q : Measure C(Time,BesqArrayJointRecord (j+1)))
      (G : ConstructedBrownianDriverSpace (Particle (j+1)) → C(Time,Particle (j+1) → ℝ)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, (p 0).1=0 ∧ (p 0).2=0 ∧ BesqJointPushMonotone p ∧
        ∀ t : PositiveTime, InHalfArray (p t.val).1) ∧
      Q.map besqArrayPositionRecord=P ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val)=besqZeroEntranceGibbs (Nat.succ_pos j) δ μ a.val) ∧
      (∀ a, Measurable (R a)) ∧
      (∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
        R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω) ∧
      (∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) ∧
      Measurable G ∧
      (∀ᵐ ω ∂constructedBrownianDriverMeasure (Particle (j+1)), ∀ t i,
        G ω t i=constructedBrownianDriver (Particle (j+1)) i t ω) ∧
      Q.map besqArrayDriverRecord=(constructedBrownianDriverMeasure (Particle (j+1))).map G := by
  obtain ⟨C,hC,hBound⟩ := besqOrigin_native_linear_push_bound j δ hδ μ hμ
  obtain ⟨P,A,R,ν,hP,hGeo,_,hMarg,hRm,hR,hν,hAnchor,hTail,hProj⟩ :=
    exists_besq_array_origin_joint_punctured (Nat.succ_pos j) δ hδ μ hμ
  let : IsProbabilityMeasure ν := hν
  obtain ⟨G,D,hGm,hG,hDm,hDlaw,hD0,hD⟩ :=
    besq_array_origin_joint_attach_driver A R hRm hR ν hAnchor hTail
  have hLimit : ∀ᵐ (q : C(PositiveTime,HalfArray (j+1))) ∂P.map puncture,
      Tendsto q zeroGerm (𝓝 (0 : HalfArray (j+1))) := by
    apply (measurableEmbedding_besqOrigin_puncture (j+1)).ae_map_iff.mpr
    filter_upwards [hGeo] with p hp
    change Tendsto (fun t : PositiveTime => p t.val) zeroGerm (𝓝 0)
    have htime : Tendsto (Subtype.val : PositiveTime → Time) zeroGerm (𝓝 0) := tendsto_comap
    simpa only [Function.comp_def,hp.1] using (p.continuous.continuousAt (x := 0)).tendsto.comp htime
  rw [← hProj] at hLimit
  have hPosLim := ae_of_ae_map measurable_besqArrayPositionRecord.aemeasurable hLimit
  obtain ⟨F,hFm,hF,hFTail,hFDriver⟩ :=
    besq_array_origin_joint_attach_of_linear_tail_bound A R hRm hR ν hTail hPosLim D hDm hD0 hD C hC (hBound A)
  let Q := ν.map F
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).mpr hν
  have hQpos : Q.map besqArrayPositionRecord = P := by
    apply (measurableEmbedding_besqOrigin_puncture (j+1)).map_injective
    rw [Measure.map_map measurable_puncture measurable_besqArrayPositionRecord,
      Measure.map_map (measurable_puncture.comp measurable_besqArrayPositionRecord) hFm,← hProj]
    apply Measure.map_congr
    filter_upwards [hF] with p hp
    exact ContinuousMap.ext fun t => hp.2.2.2.1 t
  have hSupport : ∀ᵐ p ∂Q, (p 0).1=0 ∧ (p 0).2=0 ∧ BesqJointPushMonotone p := by
    apply (ae_map_iff hFm.aemeasurable ?_).mpr
    · exact hF.mono fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩
    · have hPos : MeasurableSet {p : C(Time,BesqArrayJointRecord (j+1)) | (p 0).1=0} :=
        (ContinuousMap.measurable_eval 0).fst measurableSet_eq
      have hAdd : MeasurableSet {p : C(Time,BesqArrayJointRecord (j+1)) | (p 0).2=0} :=
        (ContinuousMap.measurable_eval 0).snd measurableSet_eq
      exact hPos.inter (hAdd.inter isClosed_besqJointPushMonotone.measurableSet)
  have hQgeo : ∀ᵐ p ∂Q, ∀ t : PositiveTime, InHalfArray (p t.val).1 := by
    have hGeo' := hGeo.mono fun _ hp => hp.2
    rw [← hQpos] at hGeo'
    exact ae_of_ae_map measurable_besqArrayPositionRecord.aemeasurable hGeo'
  refine ⟨P,A,R,Q,G,hP,hQ,?_,hQpos,hMarg,hRm,hR,hFTail,hGm,hG,?_⟩
  · filter_upwards [hSupport,hQgeo] with p hp hg
    exact ⟨hp.1,hp.2.1,hp.2.2,hg⟩
  · rw [Measure.map_map measurable_besqArrayDriverRecord hFm,← hDlaw]
    apply Measure.map_congr
    exact ae_of_all _ fun p => ContinuousMap.ext (hFDriver p)

end MatrixBMDrift
