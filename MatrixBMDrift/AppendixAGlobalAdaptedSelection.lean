module
public import MatrixBMDrift.AppendixAGlobalMeasurability

/-! # Measurable selection among surviving compact charts -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixSelectorPredicate {Ω : Type*} (p : ℕ → Ω → Prop) : ℕ → Ω → Prop
  | 0,ω => ¬ ∃ k, p k ω
  | k+1,ω => p k ω

lemma appendixSelector_exists {Ω : Type*} (p : ℕ → Ω → Prop) (ω : Ω) :
    ∃ k, appendixSelectorPredicate p k ω := by
  by_cases h : ∃ k, p k ω
  · obtain ⟨k,hk⟩ := h
    exact ⟨k+1,hk⟩
  · exact ⟨0,h⟩

def appendixSelectChart {Ω : Type*} {n : ℕ} (p : ℕ → Ω → Prop) (Y : ℕ → Ω → Row n) (ω : Ω) : Row n := by
  classical
  exact match Nat.find (appendixSelector_exists p ω) with
  | 0 => 0
  | k+1 => Y k ω

lemma appendixSelectChart_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (p : ℕ → Ω → Prop) (Y : ℕ → Ω → Row n)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) (hY : ∀ k, StronglyMeasurable (Y k)) :
    StronglyMeasurable (appendixSelectChart p Y) := by
  classical
  have hq (k) : MeasurableSet {ω | appendixSelectorPredicate p k ω} := by
    cases k with
    | zero =>
        convert (MeasurableSet.iUnion hp).compl using 1
        ext ω
        simp only [appendixSelectorPredicate,mem_compl_iff,mem_iUnion,mem_setOf_eq]
    | succ k => exact hp k
  let f : ℕ → Ω → Row n := fun k => match k with | 0 => 0 | j+1 => Y j
  have hf (k) : Measurable (f k) := by
    cases k with
    | zero => exact measurable_const
    | succ j => exact (hY j).measurable
  have hm := (Measurable.find hf hq (appendixSelector_exists p)).stronglyMeasurable
  convert hm using 1
  funext ω
  simp only [appendixSelectChart,f]
  cases Nat.find (appendixSelector_exists p ω) <;> rfl

lemma appendixSelectChart_eq {Ω : Type*} {n : ℕ} (p : ℕ → Ω → Prop) (Y : ℕ → Ω → Row n)
    (ω : Ω) (v : Row n) (hyes : ∀ k, p k ω → Y k ω = v)
    (hno : (¬ ∃ k, p k ω) → v = 0) : appendixSelectChart p Y ω = v := by
  classical
  have h := Nat.find_spec (appendixSelector_exists p ω)
  unfold appendixSelectChart
  cases he : Nat.find (appendixSelector_exists p ω) with
  | zero =>
      rw [he] at h
      exact (hno h).symm
  | succ k =>
      rw [he] at h
      exact hyes k h

/-- The original-filtration prefix detector is exactly the strict survival
test for the capped raw closed-exit clock, on each continuous path. -/
lemma appendix_survival_iff {Ω : Type*} (f : Time → Ω → ℝ) (T t : Time) (ω : Ω)
    (hc : Continuous (fun s => f s ω)) :
    (t < T ∧ ω ∉ closedPrefixEvent f t) ↔ t < boundedClosedExitTime f T ω := by
  constructor
  · rintro ⟨ht,hn⟩
    by_contra! hq
    have htouch := boundedClosedExitTime_touch f T ω hc (hq.trans_lt ht)
    exact hn ((closedPrefixEvent_iff f t ω hc).mpr ⟨_,hq,htouch⟩)
  · intro ht
    refine ⟨ht.trans_le (boundedClosedExitTime_le f T ω),?_⟩
    intro hm
    obtain ⟨s,hs,hfs⟩ := (closedPrefixEvent_iff f t ω hc).mp hm
    exact (not_lt_of_ge hfs) (boundedClosedExitTime_before f T ω s (hs.trans_lt ht))

end MatrixBMDrift
