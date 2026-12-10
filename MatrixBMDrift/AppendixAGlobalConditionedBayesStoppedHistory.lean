module
public import MatrixBMDrift.AppendixAGlobalConditionedBayes

/-! # Exact Bayes transport on the full stopped row-history sigma algebra -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The canonical joint compact-exit clock is an actual original-filtration
stopping time: canonical ensemble paths are everywhere continuous. -/
theorem appendixCompactExit_isStoppingTime {n : ℕ} (K : Set (Row n)) (T : Time) :
    IsStoppingTime (appendixObservationFiltration n)
      (fun w : EnsemblePath n => (appendixCompactExit K observe T w : WithTop Time)) := by
  let sensor := fun t (w : EnsemblePath n) => Metric.infDist (observe t w) Kᶜ
  apply appendix_closed_exit_isStoppingTime (appendixObservationFiltration n) sensor
  · intro t
    exact (Metric.continuous_infDist_pt _).comp_stronglyMeasurable
      (measurable_observe_naturalPast (n:=n) le_rfl).stronglyMeasurable
  · intro w
    exact (Metric.continuous_infDist_pt _).comp (continuous_pi (fun i => (w i).property))

/-- Countable optional sampling tests against any bounded variable measurable
at an earlier stopping time, including arbitrary events of the stopped history. -/
theorem appendix_countable_stopped_history_weight_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (W : Time → Ω → ℝ) (hW : Martingale W ℱ P)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime ℱ τ) (T : Time)
    (hT : ∀ w, τ w ≤ T) (hcount : (range τ).Countable)
    (F : Ω → ℝ) (hF : StronglyMeasurable[hτ.measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C) :
    (∫ w, W T w * F w ∂P) = ∫ w, stoppedValue W τ w * F w ∂P := by
  have hi : Integrable (W T * F) P := (hW.integrable T).mul_bdd
    ((hF.mono (hτ.measurableSpace_le_of_le hT)).aestronglyMeasurable) (ae_of_all _ hC)
  have hce := condExp_mul_of_stronglyMeasurable_right hF hi (hW.integrable T)
  have hopt := hW.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  calc
    _ = ∫ w, P[W T * F | hτ.measurableSpace] w ∂P :=
      (integral_condExp (hτ.measurableSpace_le_of_le hT)).symm
    _ = _ := integral_congr_ae (hce.trans (hopt.symm.mul EventuallyEq.rfl))

/-- Exact actual conditional-law Bayes on the entire stopped row history.
The observable is any bounded variable measurable at the genuine joint chart
exit, rather than only a function of the endpoint row. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_history_integral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKch : K ⊆ orderedIn D.interval n) (T : Time)
    (F : EnsemblePath n → ℝ)
    (hF : StronglyMeasurable[(appendixCompactExit_isStoppingTime K T).measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let q := appendixCompactExit K observe T
    Integrable F Q ∧ Integrable (fun w => appendixPhysicalSurvivalLikelihood D rate x (q w) w * F w) P ∧
      (∫ w, F w ∂Q) = ∫ w, appendixPhysicalSurvivalLikelihood D rate x (q w) w * F w ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  let ℱ := appendixObservationFiltration n
  let W := appendixPhysicalSurvivalLikelihood D rate x
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  have hq := appendixCompactExit_isStoppingTime K T
  let sensor := fun t (w : EnsemblePath n) => Metric.infDist (observe t w) Kᶜ
  let τ := fun k w => (prefixGridExitTime sensor T k w : WithTop Time)
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable
      (measurable_observe_naturalPast (n:=n) le_rfl).stronglyMeasurable
  have hsc (w : EnsemblePath n) : Continuous (fun t => sensor t w) :=
    (Metric.continuous_infDist_pt _).comp (continuous_pi (fun i => (w i).property))
  have hτ (k) : IsStoppingTime ℱ (τ k) := prefixGridExitTime_isStoppingTime ℱ sensor hsa T k
  have hτT (k) (w) : τ k w ≤ T := WithTop.coe_le_coe.mpr (prefixGridExitTime_le sensor T k w)
  have hcount (k) : (range (τ k)).Countable := prefixGridExitTime_countable sensor T k
  have hqτ (k) : (fun w => (q w : WithTop Time)) ≤ τ k := fun w =>
    WithTop.coe_le_coe.mpr (prefixGridExitTime_bounds sensor T k w (hsc w)).1
  have hFT : StronglyMeasurable[ℱ T] F := hF.mono (hq.measurableSpace_le_of_le_const (fun w => WithTop.coe_le_coe.mpr (appendixCompactExit_le K observe T w)))
  have hFm : StronglyMeasurable F := hFT.mono (ℱ.le T)
  have hFi : Integrable F Q := (integrable_const C).mono' hFm.aestronglyMeasurable (ae_of_all _ hC)
  have hW := hD.appendixPhysicalSurvivalLikelihood_martingale hAO rate horder hr x hx
  have hWlim : ∀ᵐ w ∂P, Tendsto (fun k => stoppedValue W (τ k) w) atTop (𝓝 (W (q w) w)) := by
    filter_upwards [independentLaw_ae_start hD hr hx.1] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have hc := hD.appendixPhysicalSurvivalLikelihood_continuousAt_prefix rate x hr w (q w)
      (fun s hs => hKch (hstay s hs))
    have hh := hc.tendsto.comp (prefixGridExitTime_tendsto sensor T w (hsc w))
    simpa only [W,Function.comp_def,τ,stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh
  obtain ⟨hWi,_,_⟩ := bounded_countable_stopped_limit ℱ W hW τ hτ T hτT hcount _ hWlim
  have hWFi : Integrable (fun w => W (q w) w * F w) P :=
    hWi.mul_bdd hFm.aestronglyMeasurable (ae_of_all _ hC)
  obtain ⟨B,hB⟩ := hD.appendixPhysicalSurvivalLikelihood_bound hAO rate horder hr x hx
  have hmeas (k) : AEStronglyMeasurable (fun w => stoppedValue W (τ k) w * F w) P :=
    (bounded_countable_stopped_integrable ℱ W hW (τ k) (hτ k) T (hτT k) (hcount k)).aestronglyMeasurable.mul hFm.aestronglyMeasurable
  have hb (k) : ∀ᵐ w ∂P, ‖stoppedValue W (τ k) w * F w‖ ≤ B*C := by
    apply ae_of_all
    intro w
    rw [norm_mul]
    exact mul_le_mul (hB _ w) (hC w) (norm_nonneg _) ((norm_nonneg (W 0 w)).trans (hB 0 w))
  have hl := tendsto_integral_of_dominated_convergence (fun _ => B*C) hmeas (integrable_const _) hb
    (hWlim.mono (fun w hw => hw.mul_const (F w)))
  have he (k) : (∫ w, F w ∂Q) = ∫ w, stoppedValue W (τ k) w * F w ∂P :=
    (hD.appendixConditioned_history_integral hAO rate horder hr x hx T F hFT.measurable).trans
      (appendix_countable_stopped_history_weight_integral P ℱ W hW (τ k) (hτ k) T (hτT k) (hcount k)
        F (hF.mono (hq.measurableSpace_mono (hτ k) (hqτ k))) C hC)
  have hcst : Tendsto (fun k => ∫ w, stoppedValue W (τ k) w*F w ∂P) atTop (𝓝 (∫ w, F w ∂Q)) := by
    simp_rw [← he]
    exact tendsto_const_nhds
  exact ⟨hFi,hWFi,tendsto_nhds_unique hcst hl⟩

/-- Every event in the stopped natural row history satisfies the exact
random-time physical Bayes identity used in the stopped-generator martingale
argument. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_history_setIntegral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKch : K ⊆ orderedIn D.interval n) (T : Time)
    (F : EnsemblePath n → ℝ)
    (hF : StronglyMeasurable[(appendixCompactExit_isStoppingTime K T).measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C)
    (A : Set (EnsemblePath n))
    (hA : MeasurableSet[(appendixCompactExit_isStoppingTime K T).measurableSpace] A) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let q := appendixCompactExit K observe T
    (∫ w in A, F w ∂Q) =
      ∫ w in A, appendixPhysicalSurvivalLikelihood D rate x (q w) w * F w ∂P := by
  dsimp only
  have hAm : MeasurableSet A := (appendixCompactExit_isStoppingTime K T).measurableSpace_le A hA
  have hb (w : EnsemblePath n) : ‖A.indicator F w‖ ≤ max C 0 := by
    by_cases hw : w ∈ A
    · simpa only [indicator_of_mem hw] using (hC w).trans (le_max_left C 0)
    · simp only [indicator_of_notMem hw,norm_zero]
      exact le_max_right C 0
  have he := (hD.appendixConditioned_stopped_history_integral hAO rate horder hr x K hK hxK hKch T
    (A.indicator F) (hF.indicator hA) (max C 0) hb).2.2
  rw [integral_indicator hAm] at he
  have hind : (fun w : EnsemblePath n => appendixPhysicalSurvivalLikelihood D rate x
      (appendixCompactExit K observe T w) w * A.indicator F w) =
      A.indicator (fun w => appendixPhysicalSurvivalLikelihood D rate x
        (appendixCompactExit K observe T w) w * F w) := by
    funext w
    by_cases hw : w ∈ A <;> simp [Set.indicator,hw]
  rw [hind,integral_indicator hAm] at he
  exact he

end MatrixBMDrift
