module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesLikelihood

/-! # Actual conditioned endpoint expectations at joint compact exits -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The conditioned probability exists from the already proved Section 3
positive determinant survival formula. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_probability
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n) :
    IsProbabilityMeasure (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
      (noCollision D.interval)) := by
  obtain ⟨Q,hQ,_⟩ := section3 n D rate hD hAO horder hr
  have hp : independentLaw (fun i => D.paths (rate i)) x (noCollision D.interval) ≠ 0 := by
    rw [(hQ x hx).2.1]
    exact (ENNReal.ofReal_pos.mpr (div_pos (hQ x hx).1
      (Finset.prod_pos (fun i _ => (hD.2 _ (hr i)).2.2.1 _ (hx.1 i))))).ne'
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  exact ProbabilityTheory.cond_isProbabilityMeasure hp

/-- Optional sampling through the pinned countable closed-exit clocks gives
literal random-time Bayes for the actual conditioned law. Only local continuity
of the likelihood at the compact exit is used. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_compact_exit_integral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKch : K ⊆ orderedIn D.interval n)
    (F : Row n → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let q := appendixCompactExit K observe T
    Integrable (fun w => F (observe (q w) w)) Q ∧
      Integrable (fun w => appendixPhysicalSurvivalLikelihood D rate x (q w) w * F (observe (q w) w)) P ∧
      (∫ w, F (observe (q w) w) ∂Q) =
        ∫ w, appendixPhysicalSurvivalLikelihood D rate x (q w) w * F (observe (q w) w) ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  let ℱ := appendixObservationFiltration n
  let W := appendixPhysicalSurvivalLikelihood D rate x
  let U := fun t (w : EnsemblePath n) => F (observe t w)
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
  have hUc (w : EnsemblePath n) : Continuous (fun t => U t w) :=
    hF.comp (continuous_pi (fun i => (w i).property))
  have hUa : StronglyAdapted ℱ U := fun t =>
    (hF.measurable.comp (measurable_observe_naturalPast (n:=n) le_rfl)).stronglyMeasurable
  have hUp := hUa.isStronglyProgressive_of_continuous hUc
  have hconv (w : EnsemblePath n) : Tendsto (fun k => prefixGridExitTime sensor T k w) atTop (𝓝 (q w)) :=
    prefixGridExitTime_tendsto sensor T w (hsc w)
  have hlim (w : EnsemblePath n) : Tendsto (fun k => stoppedValue U (τ k) w) atTop
      (𝓝 (F (observe (q w) w))) := by
    have hh := (hUc w).continuousAt.tendsto.comp (hconv w)
    simpa only [U,Function.comp_def,τ,stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh
  have hWlim : ∀ᵐ w ∂P, Tendsto (fun k => stoppedValue W (τ k) w) atTop (𝓝 (W (q w) w)) := by
    filter_upwards [independentLaw_ae_start hD hr hx.1] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have hc := hD.appendixPhysicalSurvivalLikelihood_continuousAt_prefix rate x hr w (q w)
      (fun s hs => hKch (hstay s hs))
    have hh := hc.tendsto.comp (hconv w)
    simpa only [W,Function.comp_def,τ,stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh
  obtain ⟨B,hB⟩ := hD.appendixPhysicalSurvivalLikelihood_bound hAO rate horder hr x hx
  exact appendix_bayes_stopped_limit P Q ℱ W U
    (hD.appendixPhysicalSurvivalLikelihood_martingale hAO rate horder hr x hx) hUp C B
    (fun t w => hC _) hB T τ hτ hτT hcount _ _
    (ae_of_all _ hlim) (ae_of_all _ hlim) hWlim
    (fun H hH => hD.appendixConditioned_history_integral hAO rate horder hr x hx T H hH.measurable)

end MatrixBMDrift
