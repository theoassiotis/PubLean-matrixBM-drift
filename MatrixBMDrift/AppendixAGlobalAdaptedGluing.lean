module
public import MatrixBMDrift.AppendixAGlobalAdaptedSelection

/-! # An original-filtration adapted version of the glued path -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixSurvivingChart {Ω : Type*} {n : ℕ} (K : ℕ → Set (Row n))
    (Y : ℕ → Time → Ω → Row n) (t : Time) (k : ℕ) (ω : Ω) : Prop :=
  t < (k:Time)+1 ∧ ω ∉ closedPrefixEvent (fun s ω => Metric.infDist (Y k s ω) (K k)ᶜ) t

def appendixAdaptedGluedPath {Ω : Type*} {n : ℕ} (K : ℕ → Set (Row n))
    (Y : ℕ → Time → Ω → Row n) (t : Time) : Ω → Row n :=
  appendixSelectChart (appendixSurvivingChart K Y t) (fun k => Y k t)

lemma appendixSurvivingChart_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration Time mΩ) (K : ℕ → Set (Row n)) (Y : ℕ → Time → Ω → Row n)
    (hY : ∀ k, StronglyAdapted ℱ (Y k)) (t : Time) (k : ℕ) :
    MeasurableSet[ℱ t] {ω | appendixSurvivingChart K Y t k ω} := by
  have hm := (closedPrefixEvent_measurable ℱ
    (fun s ω => Metric.infDist (Y k s ω) (K k)ᶜ)
    (fun s => (Metric.continuous_infDist_pt _).comp_stronglyMeasurable (hY k s)) t).compl
  by_cases ht : t < (k:Time)+1
  · convert hm using 1
    ext ω
    simp only [appendixSurvivingChart,ht,true_and,mem_compl_iff,mem_setOf_eq]
  · simp only [appendixSurvivingChart,ht,false_and,ofPred_false,MeasurableSet.empty]

lemma appendixAdaptedGluedPath_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration Time mΩ) (K : ℕ → Set (Row n)) (Y : ℕ → Time → Ω → Row n)
    (hY : ∀ k, StronglyAdapted ℱ (Y k)) : StronglyAdapted ℱ (appendixAdaptedGluedPath K Y) :=
  fun t => appendixSelectChart_stronglyMeasurable _ _
    (appendixSurvivingChart_measurable ℱ K Y hY t) (fun k => hY k t)

/-- The measurable prefix detector makes an adapted glued process that agrees
with the raw path at all times on one probability-one event. No right-continuity
or completion assumption on the original filtration is added. -/
theorem appendixAdaptedGluedPath_indistinguishable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} (K : ℕ → Set (Row n)) (Y : ℕ → Time → Ω → Row n)
    (hY : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Y k t ω))
    (hcons : ∀ᵐ ω ∂P, ∀ k l, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (Y k) (k+1) ω, Y k t ω = Y l t ω) :
    let τ := fun k => appendixCompactExit (K k) (Y k) (k+1)
    ∀ᵐ ω ∂P, ∀ t, appendixAdaptedGluedPath K Y t ω = appendixGluedPath Y τ t ω := by
  dsimp only
  let τ := fun k => appendixCompactExit (K k) (Y k) (k+1)
  filter_upwards [ae_all_iff.mpr hY,hcons] with ω hcontinuous hc t
  have hsurv (k) : appendixSurvivingChart K Y t k ω ↔ t < τ k ω :=
    appendix_survival_iff _ (k+1) t ω ((Metric.continuous_infDist_pt _).comp (hcontinuous k))
  apply appendixSelectChart_eq
  · intro k hk
    have ht := (hsurv k).mp hk
    exact (appendixGluedPath_eq Y τ ω hc k t ht.le
      ((lt_appendixLifetime_iff τ ω t).mpr ⟨k,ht⟩)).symm
  · intro hn
    have hex : ¬ ∃ k, t < τ k ω := fun h => hn (by obtain ⟨k,hk⟩ := h; exact ⟨k,(hsurv k).mpr hk⟩)
    classical
    exact dif_neg hex

/-- The same measurable survival selector glues any compatible adapted chart
process, in particular the retained canonical stochastic integrals. -/
def appendixAdaptedChartProcess {Ω : Type*} {n : ℕ} (K : ℕ → Set (Row n))
    (Y Z : ℕ → Time → Ω → Row n) (t : Time) : Ω → Row n :=
  appendixSelectChart (appendixSurvivingChart K Y t) (fun k => Z k t)

lemma appendixAdaptedChartProcess_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration Time mΩ) (K : ℕ → Set (Row n)) (Y Z : ℕ → Time → Ω → Row n)
    (hY : ∀ k, StronglyAdapted ℱ (Y k)) (hZ : ∀ k, StronglyAdapted ℱ (Z k)) :
    StronglyAdapted ℱ (appendixAdaptedChartProcess K Y Z) :=
  fun t => appendixSelectChart_stronglyMeasurable _ _
    (appendixSurvivingChart_measurable ℱ K Y hY t) (fun k => hZ k t)

theorem appendixAdaptedChartProcess_indistinguishable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} (K : ℕ → Set (Row n)) (Y Z : ℕ → Time → Ω → Row n)
    (hY : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => Y k t ω))
    (hcons : ∀ᵐ ω ∂P, ∀ k l, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (Y k) (k+1) ω, Z k t ω = Z l t ω) :
    let τ := fun k => appendixCompactExit (K k) (Y k) (k+1)
    ∀ᵐ ω ∂P, ∀ t, appendixAdaptedChartProcess K Y Z t ω = appendixGluedPath Z τ t ω := by
  dsimp only
  let τ := fun k => appendixCompactExit (K k) (Y k) (k+1)
  filter_upwards [ae_all_iff.mpr hY,hcons] with ω hcontinuous hc t
  have hsurv (k) : appendixSurvivingChart K Y t k ω ↔ t < τ k ω :=
    appendix_survival_iff _ (k+1) t ω ((Metric.continuous_infDist_pt _).comp (hcontinuous k))
  apply appendixSelectChart_eq
  · intro k hk
    have ht := (hsurv k).mp hk
    exact (appendixGluedPath_eq Z τ ω hc k t ht.le
      ((lt_appendixLifetime_iff τ ω t).mpr ⟨k,ht⟩)).symm
  · intro hn
    have hex : ¬ ∃ k, t < τ k ω := fun h => hn (by obtain ⟨k,hk⟩ := h; exact ⟨k,(hsurv k).mpr hk⟩)
    classical
    exact dif_neg hex

end MatrixBMDrift
