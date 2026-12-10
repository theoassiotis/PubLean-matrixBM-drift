module
public import MatrixBMDrift.Section5BesqArrayOriginJointTails
public import MatrixBMDrift.Section5BesqArrayOriginFull

/-! Actual joint punctured BESQ-array law with exact centered native tails.
Position projection equals the existing continuous zero-start law. No
near-zero finiteness of either separate regulator is asserted. -/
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

/-- Centered restriction commutes exactly with a later centered shift. -/
theorem besqJoint_restrictCentered_shift {n : ℕ} (a b : PositiveTime) (hab : a.val≤b.val)
    (p : C(PositiveTime,BesqArrayJointRecord n)) :
    shiftCentered (b.val-a.val) (restrictCentered a p)=restrictCentered b p := by
  apply ContinuousMap.ext
  intro t
  have hT : (⟨a.val+(b.val-a.val+t),by exact a.property.trans_le (show (a.val : Time)≤a.val+(b.val-a.val+t) from le_self_add)⟩ : PositiveTime)=
      ⟨b.val+t,by exact b.property.trans_le (show (b.val : Time)≤b.val+t from le_self_add)⟩ := by
    apply Subtype.ext
    exact (add_assoc _ _ _).symm.trans (congrArg (· + t) (add_tsub_cancel_of_le hab))
  have h0 : (⟨a.val+(b.val-a.val),by exact a.property.trans_le (show (a.val : Time)≤a.val+(b.val-a.val) from le_self_add)⟩ : PositiveTime)=b :=
    Subtype.ext (add_tsub_cancel_of_le hab)
  simp only [shiftCentered,recenter_apply,shift_apply,restrictCentered,PositiveTimePathLaw.restrict_apply,
    add_zero,hT,h0]
  congr 1
  abel

/-- Every actual positive Gibbs tail is retained in one joint punctured
law, with the two pushes and driver centered at each restart. -/
theorem exists_besq_array_origin_joint_punctured_of_tails
    {n : ℕ} (hn : 0<n) (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a) :
    ∃ (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
      (ν : Measure C(PositiveTime,BesqArrayJointRecord n)),
      (∀ a, Measurable (R a)) ∧
      (∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
        R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω) ∧
      IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, (p ⟨InterlacingDiffusions.Reflection.initialContactTime 0,
        InterlacingDiffusions.Reflection.initialContactTime_pos 0⟩).2=0) ∧
      (∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a)) := by
  choose R hRm hR using fun a => (A a).reflected.exists_jointRecord
  let J (a : PositiveTime) : BesqGibbsArrayJointTail hn δ μ a := ⟨A a,R a,hRm a,hR a⟩
  let a := InterlacingDiffusions.Reflection.initialContactTime
  let ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  have hAnti := InterlacingDiffusions.Reflection.initialContactTime_antitone
  have hLim := InterlacingDiffusions.Reflection.initialContactTime_tendsto
  let B (k : ℕ) : PositiveTime := ⟨a k,ha k⟩
  let M (b : PositiveTime) := (A b).measure.map (R b)
  letI (b : PositiveTime) : IsProbabilityMeasure (A b).measure := (A b).reflected.1
  letI (b : PositiveTime) : IsProbabilityMeasure (M b) :=
    (Measure.isProbabilityMeasure_map_iff (hRm b).aemeasurable).mpr inferInstance
  have hCons (b c : PositiveTime) (hbc : b.val≤c.val) :
      (M b).map (shiftCentered (c.val-b.val))=M c :=
    (J b).centered_shift_law hδ hμ hbc (J c)
  obtain ⟨ν,hν,hAnchor,hTails⟩ := exists_measure_of_consistent_centered_tails a hAnti hLim ha
    (fun k => M (B k)) (fun k l hkl => hCons (B l) (B k) (hAnti hkl))
  refine ⟨R,ν,hRm,hR,hν,hAnchor,?_⟩
  intro b
  obtain ⟨k,hk⟩ := exists_restart_lt a hLim b
  have hShift : restrictCentered (E := HalfArray n) (G := BesqArrayAdditiveRecord n) b =
      shiftCentered (b.val-a k) ∘ restrictCentered (B k) := by
    funext p
    exact (besqJoint_restrictCentered_shift (B k) b hk.le p).symm
  rw [hShift,← Measure.map_map (measurable_shiftCentered _) (measurable_restrictCentered _),hTails]
  exact hCons (B k) b hk.le

/-- Exact position tails identify the joint law's position projection with
the puncturing of the existing continuous position law. -/
theorem besq_array_origin_joint_position_law
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n)) [IsProbabilityMeasure ν]
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a))
    (P : Measure C(Time,HalfArray n))
    (hP : ∀ a : PositiveTime, P.map (PositiveTimePathLaw.restrict a ∘ puncture)=(A a).measure.map (A a).path) :
    ν.map besqArrayPositionRecord=P.map puncture := by
  let a := InterlacingDiffusions.Reflection.initialContactTime
  have hLim := InterlacingDiffusions.Reflection.initialContactTime_tendsto
  have ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  apply measure_eq_of_restrict_eq a hLim ha
  intro k
  let b : PositiveTime := ⟨a k,ha k⟩
  have he : (PositiveTimePathLaw.restrict b : C(PositiveTime,HalfArray n) → C(Time,HalfArray n)) ∘
      besqArrayPositionRecord = besqArrayPositionRecord ∘ restrictCentered b := by
    funext p
    rfl
  rw [Measure.map_map (PositiveTimePathLaw.measurable_restrict _) measurable_besqArrayPositionRecord,he,
    ← Measure.map_map measurable_besqArrayPositionRecord (measurable_restrictCentered _),hTail,
    Measure.map_map (PositiveTimePathLaw.measurable_restrict _) measurable_puncture,hP]
  exact (BesqGibbsArrayJointTail.position_law (⟨A b,R b,hRm b,hR b⟩ : BesqGibbsArrayJointTail hn δ μ b))

/-- An actual joint punctured law of zero-BESQ half-array positions, separate
push increments and original drivers. Its position projection is EXACTLY the
puncturing of a continuous zero-start array law with the original Gibbs
marginals. Every positive centered tail is an actual native strong solution. -/
theorem exists_besq_array_origin_joint_punctured
    {n : ℕ} (hn : 0<n) (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ (P : Measure C(Time,HalfArray n))
      (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
      (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
      (ν : Measure C(PositiveTime,BesqArrayJointRecord n)),
      IsProbabilityMeasure P ∧
      (∀ᵐ p ∂P, p 0=0 ∧ ∀ t : PositiveTime, InHalfArray (p t.val)) ∧
      (∀ a, P.map (PositiveTimePathLaw.restrict a ∘ puncture)=(A a).measure.map (A a).path) ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val)=besqZeroEntranceGibbs hn δ μ a.val) ∧
      (∀ a, Measurable (R a)) ∧
      (∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
        R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω) ∧
      IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, (p ⟨InterlacingDiffusions.Reflection.initialContactTime 0,
        InterlacingDiffusions.Reflection.initialContactTime_pos 0⟩).2=0) ∧
      (∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a)) ∧
      ν.map besqArrayPositionRecord=P.map puncture := by
  obtain ⟨P,A,Q,hQ,hP,hGeo,hPTails,hMarg,hFDD⟩ :=
    exists_besq_halfArray_originPathLaw hn δ hδ μ hμ
  obtain ⟨R,ν,hRm,hR,hν,hAnchor,hTails⟩ :=
    exists_besq_array_origin_joint_punctured_of_tails hn δ hδ μ hμ A
  letI : IsProbabilityMeasure ν := hν
  exact ⟨P,A,R,ν,hP,hGeo,hPTails,hMarg,hRm,hR,hν,hAnchor,hTails,
    besq_array_origin_joint_position_law A R hRm hR ν hTails P hPTails⟩

end MatrixBMDrift
