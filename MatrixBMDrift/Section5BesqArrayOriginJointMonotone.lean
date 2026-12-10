module
public import MatrixBMDrift.Section5BesqArrayOriginJoint

/-! Actual punctured lower and upper pushes are separately monotone.
This says nothing about their finiteness at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic PositiveTimePathLaw
namespace MatrixBMDrift
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

def BesqJointPushMonotone {T : Type*} [TopologicalSpace T] [Preorder T] {n : ℕ}
    (p : C(T,BesqArrayJointRecord n)) : Prop :=
  ∀ i : Particle n, Monotone (fun t => (p t).2.1 i) ∧ Monotone (fun t => (p t).2.2.1 i)

theorem isClosed_besqJointPushMonotone {T : Type*} [TopologicalSpace T] [Preorder T]
    [LocallyCompactSpace T] {n : ℕ} :
    IsClosed {p : C(T,BesqArrayJointRecord n) | BesqJointPushMonotone p} := by
  simp only [BesqJointPushMonotone,Set.setOf_forall,Set.setOf_and]
  apply isClosed_iInter
  intro i
  apply IsClosed.inter
  · simp only [Monotone,Set.setOf_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro hst
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp only [Monotone,Set.setOf_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro hst
    exact isClosed_le (by fun_prop) (by fun_prop)

/-- Exact actual centered tails imply separate monotonicity of the two
punctured regulators. Near-zero limits remain a different estimate. -/
theorem besq_array_origin_joint_push_monotone
    {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (ν : Measure C(PositiveTime,BesqArrayJointRecord n))
    (hTail : ∀ a, ν.map (restrictCentered a)=(A a).measure.map (R a)) :
    ∀ᵐ p ∂ν, BesqJointPushMonotone p := by
  have hNative (a : PositiveTime) : ∀ᵐ p ∂ν, BesqJointPushMonotone (restrictCentered a p) := by
    have hm : MeasurableSet {p : C(Time,BesqArrayJointRecord n) | BesqJointPushMonotone p} :=
      isClosed_besqJointPushMonotone.measurableSet
    have hN : ∀ᵐ p ∂(A a).measure.map (R a), BesqJointPushMonotone p := by
      apply (ae_map_iff (hRm a).aemeasurable hm).mpr
      filter_upwards [hR a,(A a).reflected.2.2.2.2.2.2.2.1] with ω hr hg i
      constructor
      · intro s t hst
        simpa only [hr,besqArrayJointValue] using (hg.2.2 i).1.2.2.1 hst
      · intro s t hst
        simpa only [hr,besqArrayJointValue] using (hg.2.2 i).2.2.2.1 hst
    rw [← hTail a] at hN
    exact (ae_map_iff (measurable_restrictCentered a).aemeasurable hm).mp hN
  let a := InterlacingDiffusions.Reflection.initialContactTime
  have ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  have hLim := InterlacingDiffusions.Reflection.initialContactTime_tendsto
  have hSeq := ae_all_iff.mpr (fun k : ℕ => hNative ⟨a k,ha k⟩)
  filter_upwards [hSeq] with p hp i
  have he (k : ℕ) (r : PositiveTime) (hr : a k≤r.val) :
      (⟨a k+(r.val-a k),by exact (ha k).trans_le (show (a k : Time)≤a k+(r.val-a k) from le_self_add)⟩ : PositiveTime)=r :=
    Subtype.ext (add_tsub_cancel_of_le hr)
  constructor
  · intro s t hst
    obtain ⟨k,hk⟩ := exists_restart_lt a hLim s
    have hh := (hp k i).1 (tsub_le_tsub_right (show s.val≤t.val from hst) (a k))
    simp only [restrictCentered,recenter_apply,PositiveTimePathLaw.restrict_apply,add_zero,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub] at hh
    change (p ⟨a k+(s.val-a k),_⟩).2.1 i-(p ⟨a k,ha k⟩).2.1 i ≤
      (p ⟨a k+(t.val-a k),_⟩).2.1 i-(p ⟨a k,ha k⟩).2.1 i at hh
    rw [he k s hk.le,he k t (hk.le.trans hst)] at hh
    linarith
  · intro s t hst
    obtain ⟨k,hk⟩ := exists_restart_lt a hLim s
    have hh := (hp k i).2 (tsub_le_tsub_right (show s.val≤t.val from hst) (a k))
    simp only [restrictCentered,recenter_apply,PositiveTimePathLaw.restrict_apply,add_zero,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub] at hh
    change (p ⟨a k+(s.val-a k),_⟩).2.2.1 i-(p ⟨a k,ha k⟩).2.2.1 i ≤
      (p ⟨a k+(t.val-a k),_⟩).2.2.1 i-(p ⟨a k,ha k⟩).2.2.1 i at hh
    rw [he k s hk.le,he k t (hk.le.trans hst)] at hh
    linarith

end MatrixBMDrift
