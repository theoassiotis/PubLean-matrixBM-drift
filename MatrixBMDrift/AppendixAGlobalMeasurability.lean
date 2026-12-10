module
public import MatrixBMDrift.AppendixAGlobalMaximality

/-! # Honest measurable versions of the raw lifetime and glued state -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Raw closed-exit clocks are almost-everywhere measurable by their actual
countable stopping-clock approximations. -/
theorem appendix_boundedExit_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration Time mΩ) (f : Time → Ω → ℝ)
    (ha : StronglyAdapted ℱ f) (hc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω)) (T : Time) :
    AEMeasurable (boundedClosedExitTime f T) P := by
  have hm (k : ℕ) : Measurable (prefixGridExitTime f T k) := by
    have h := ((prefixGridExitTime_measurable ℱ f ha T k).mono (ℱ.le T) le_rfl).untopA
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using h
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun k => (hm k).aemeasurable)
    (hc.mono (fun ω h => prefixGridExitTime_tendsto f T ω h))

lemma appendixCompactExit_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} (ℱ : Filtration Time mΩ) (K : Set (Row n))
    (Y : Time → Ω → Row n) (ha : StronglyAdapted ℱ Y)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (T : Time) :
    AEMeasurable (appendixCompactExit K Y T) P :=
  appendix_boundedExit_aemeasurable ℱ _
    (fun t => (Metric.continuous_infDist_pt Kᶜ).comp_stronglyMeasurable (ha t))
    (hc.mono (fun _ h => (Metric.continuous_infDist_pt Kᶜ).comp h)) T

lemma appendixLifetime_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (τ : ℕ → Ω → Time) (hτ : ∀ k, AEMeasurable (τ k) P) :
    AEMeasurable (appendixLifetime τ) P :=
  AEMeasurable.iSup (fun k => ENNReal.continuous_coe.measurable.comp_aemeasurable (hτ k))

/-- The actual glued state is AE strongly measurable at every fixed time. The
statement deliberately retains ambient measurability rather than assuming
unproved adaptation of a raw closed-exit clock. -/
theorem appendixGluedPath_aestronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} (Y : ℕ → Time → Ω → Row n) (τ : ℕ → Ω → Time)
    (hY : ∀ k t, AEStronglyMeasurable (Y k t) P) (hτ : ∀ k, AEMeasurable (τ k) P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun k => τ k ω))
    (hcons : ∀ᵐ ω ∂P, ∀ k l, k ≤ l → ∀ s ≤ τ k ω, Y k s ω = Y l s ω) (t : Time) :
    AEStronglyMeasurable (appendixGluedPath Y τ t) P := by
  classical
  let V := fun k ω => if t < τ k ω then Y k t ω else 0
  have hm (k) : AEStronglyMeasurable (V k) P := by
    exact AEStronglyMeasurable.piecewise (nullMeasurableSet_lt (α := Time) aemeasurable_const (hτ k))
      (hY k t).restrict aestronglyMeasurable_const
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [hmono,hcons] with ω hmon hc
  by_cases hex : ∃ k, t < τ k ω
  · obtain ⟨j,hj⟩ := hex
    have he : ∀ᶠ k in atTop, V k ω = appendixGluedPath Y τ t ω := by
      filter_upwards [eventually_ge_atTop j] with k hk
      have ht := hj.trans_le (hmon hk)
      dsimp only [V]
      rw [if_pos ht]
      exact (appendixGluedPath_eq Y τ ω hc k t ht.le
        ((lt_appendixLifetime_iff τ ω t).mpr ⟨k,ht⟩)).symm
    exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))
  · have he : ∀ k, V k ω = appendixGluedPath Y τ t ω := by
      intro k
      simp only [V,if_neg (fun h => hex ⟨k,h⟩),appendixGluedPath,dif_neg hex]
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun k => (he k).symm))

end MatrixBMDrift
