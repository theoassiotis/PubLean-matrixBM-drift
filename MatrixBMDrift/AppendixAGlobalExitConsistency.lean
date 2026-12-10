module
public import MatrixBMDrift.AppendixAGlobalCrossChart

/-! # Exact comparison of the genuine compact-chart exit clocks -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

lemma appendix_boundedExit_min {Ω : Type*} (f g : Time → Ω → ℝ) (T : Time) (ω : Ω) :
    boundedClosedExitTime (fun t ω => min (f t ω) (g t ω)) T ω =
      min (boundedClosedExitTime f T ω) (boundedClosedExitTime g T ω) := by
  let q := boundedClosedExitTime (fun t ω => min (f t ω) (g t ω)) T ω
  have hle (h : Time → Ω → ℝ) (hh : ∀ t, min (f t ω) (g t ω) ≤ h t ω) :
      q ≤ boundedClosedExitTime h T ω := by
    apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
    intro s hs
    apply csInf_le ⟨0,fun _ _ => bot_le⟩
    rcases hs with hs | hs
    · exact Or.inl ⟨hs.1,(hh s).trans hs.2⟩
    · exact Or.inr hs
  apply le_antisymm (le_min (hle f (fun _ => min_le_left _ _)) (hle g (fun _ => min_le_right _ _)))
  apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
  intro s hs
  rcases hs with hs | hs
  · rcases (min_le_iff).mp hs.2 with hf | hg
    · exact (min_le_left _ _).trans (csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hs.1,hf⟩))
    · exact (min_le_right _ _).trans (csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hs.1,hg⟩))
  · exact (min_le_left _ _).trans ((boundedClosedExitTime_le f T ω).trans_eq (mem_singleton_iff.mp hs).symm)

/-- Equality of continuous sensors through their first common exit forces the
individual raw exit clocks to agree. -/
lemma appendix_boundedExit_eq_of_prefix {Ω : Type*} (f g : Time → Ω → ℝ) (T : Time) (ω : Ω)
    (hf : Continuous (fun t => f t ω)) (hg : Continuous (fun t => g t ω))
    (he : ∀ s ≤ min (boundedClosedExitTime f T ω) (boundedClosedExitTime g T ω), f s ω = g s ω) :
    boundedClosedExitTime f T ω = boundedClosedExitTime g T ω := by
  have hnot (a b : Time → Ω → ℝ) (ha : Continuous (fun t => a t ω))
      (hab : ∀ s ≤ min (boundedClosedExitTime a T ω) (boundedClosedExitTime b T ω), a s ω = b s ω) :
      ¬ boundedClosedExitTime a T ω < boundedClosedExitTime b T ω := by
    intro hlt
    have ht := boundedClosedExitTime_touch a T ω ha (hlt.trans_le (boundedClosedExitTime_le b T ω))
    have hp := boundedClosedExitTime_before b T ω _ hlt
    rw [← hab _ (le_min le_rfl hlt.le)] at hp
    exact (not_lt_of_ge ht) hp
  exact le_antisymm (le_of_not_gt (hnot g f hg (fun s hs => (he s (by simpa only [min_comm] using hs)).symm)))
    (le_of_not_gt (hnot f g hf he))

/-- Agreement through the first common chart exit yields agreement through
each individual exit, and equality of those exit clocks. -/
theorem appendixCompactExit_eq_and_prefix {Ω : Type*} {n : ℕ} (K : Set (Row n))
    (X Y : Time → Ω → Row n) (T : Time) (ω : Ω)
    (hx : Continuous (fun t => X t ω)) (hy : Continuous (fun t => Y t ω))
    (he : ∀ s ≤ min (appendixCompactExit K X T ω) (appendixCompactExit K Y T ω), X s ω = Y s ω) :
    appendixCompactExit K X T ω = appendixCompactExit K Y T ω ∧
      ∀ s ≤ appendixCompactExit K X T ω, X s ω = Y s ω := by
  have hclock := appendix_boundedExit_eq_of_prefix
    (fun t ω => Metric.infDist (X t ω) Kᶜ) (fun t ω => Metric.infDist (Y t ω) Kᶜ) T ω
    ((Metric.continuous_infDist_pt _).comp hx) ((Metric.continuous_infDist_pt _).comp hy)
    (fun s hs => congrArg (fun x => Metric.infDist x Kᶜ) (he s hs))
  change appendixCompactExit K X T ω = appendixCompactExit K Y T ω at hclock
  refine ⟨hclock,?_⟩
  intro s hs
  apply he s
  rw [← hclock,min_self]
  exact hs

end MatrixBMDrift
