module
public import MatrixBMDrift.Section5BesqArrayOriginJoint
public import MatrixBMDrift.Section5BesqArrayRestartNoise
public import MatrixBMDrift.Section5RightEdgeLawContinuous
public import MatrixBougerol.PicardLawTransportBrownian

/-! Actual countable centered driver tails recover the full zero-initial
continuous Brownian vector on the joint punctured record. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
namespace MatrixBMDrift
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

private theorem brownianVector_continuousLaw_eq
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → Time → Ω → ℝ} {C : ι → Time → Ξ → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hC : ∀ i, IsBrownianReal (C i) Q)
    (hmB : ∀ i t, Measurable (B i t)) (hmC : ∀ i t, Measurable (C i t))
    (hiB : iIndepFun (fun i ω t => B i t ω) P) (hiC : iIndepFun (fun i ω t => C i t ω) Q)
    {F : Ω → C(Time,ι → ℝ)} {G : Ξ → C(Time,ι → ℝ)} (hF : Measurable F) (hG : Measurable G)
    (hFR : ∀ᵐ ω ∂P, ∀ t i, F ω t i=B i t ω)
    (hGR : ∀ᵐ ω ∂Q, ∀ t i, G ω t i=C i t ω) : P.map F=Q.map G := by
  have hFam := MatrixBougerol.PicardLawTransportBrownian.brownian_family_identDistrib
    (fun i => (hB i).toIsPreBrownianReal) (fun i => (hC i).toIsPreBrownianReal) hmB hmC hiB hiC
  let reorder (p : ι → Time → ℝ) (t : Time) (i : ι) := p i t
  have hm : Measurable reorder := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact section5RightEdge_continuousRecordLaw_eq_of_identDistrib (hFam.comp hm) hF hG
    (hFR.mono fun _ hh t => funext (hh t)) (hGR.mono fun _ hh t => funext (hh t))

/-- The actual joint punctured law carries a measurable full continuous
zero-initial driver. Its whole law is the original finite independent
constructed Brownian law, and it recovers every anchored punctured value. -/
theorem besq_array_origin_joint_attach_driver
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n)) [IsProbabilityMeasure ν]
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨InterlacingDiffusions.Reflection.initialContactTime 0,
      InterlacingDiffusions.Reflection.initialContactTime_pos 0⟩).2=0)
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a)) :
    ∃ (F : ConstructedBrownianDriverSpace (Particle n) → C(Time,Particle n → ℝ))
      (D : C(PositiveTime,BesqArrayJointRecord n) → C(Time,Particle n → ℝ)),
      Measurable F ∧
      (∀ᵐ ω ∂constructedBrownianDriverMeasure (Particle n), ∀ t i,
        F ω t i=constructedBrownianDriver (Particle n) i t ω) ∧
      Measurable D ∧ ν.map D=(constructedBrownianDriverMeasure (Particle n)).map F ∧
      (∀ p, D p 0=0) ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, (p t).2.2.2=D p t.val-D p (InterlacingDiffusions.Reflection.initialContactTime 0)) := by
  obtain ⟨F,hFm,hFR,hZero,hStation⟩ := exists_constructedBrownianDriver_continuousLaw (Particle n)
  let β := (constructedBrownianDriverMeasure (Particle n)).map F
  letI : IsProbabilityMeasure (constructedBrownianDriverMeasure (Particle n)) :=
    constructedBrownianDriverMeasure_probability (Particle n)
  let ℱ := constructedBrownianDriverFiltration (Particle n)
  have hC := constructedBrownianDrivers_contract (Particle n)
  have hCm (i : Particle n) (t : Time) : Measurable (constructedBrownianDriver (Particle n) i t) :=
    ((hC.2.1 i t).mono (ℱ.le t)).measurable
  have hNative (a : PositiveTime) :
      ((A a).measure.map (R a)).map besqArrayDriverRecord=β := by
    letI : IsProbabilityMeasure (A a).measure := (A a).reflected.1
    rw [Measure.map_map measurable_besqArrayDriverRecord (hRm a)]
    apply brownianVector_continuousLaw_eq (A a).reflected.2.2.2.1 hC.1
      (fun i t => (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp ((A a).reflected.2.1 t)))
      hCm (A a).reflected.2.2.2.2.1 (constructedBrownianDrivers_iIndepFun_paths (Particle n))
      (measurable_besqArrayDriverRecord.comp (hRm a)) hFm ?_ hFR
    filter_upwards [hR a] with ω hr t i
    exact congrArg (fun x : BesqArrayJointRecord n => x.2.2.2 i) (hr t)
  let a := InterlacingDiffusions.Reflection.initialContactTime
  have ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  have hA : ∀ᵐ p ∂ν, (p ⟨a 0,ha 0⟩).2.2.2=0 := by
    filter_upwards [hAnchor] with p hp
    exact congrArg (fun z : BesqArrayAdditiveRecord n => z.2.2) hp
  have hT (k : ℕ) : (ν.map (restrictCentered ⟨a k,ha k⟩)).map besqArrayDriverRecord=
      β.map (elapsedAdditive (a k)) := by
    rw [hTail]
    exact (hNative _).trans (hStation _).symm
  obtain ⟨D,hDm,hDlaw,hD0,hD⟩ := besqArrayJointRecord_attach_driver_of_centered_tails
    a InterlacingDiffusions.Reflection.initialContactTime_antitone
    InterlacingDiffusions.Reflection.initialContactTime_tendsto ha ν β hZero hA hT
  exact ⟨F,D,hFm,hFR,hDm,hDlaw,hD0,hD⟩

end MatrixBMDrift
