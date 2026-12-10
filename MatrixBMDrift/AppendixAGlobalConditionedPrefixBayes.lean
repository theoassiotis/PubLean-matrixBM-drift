module
public import MatrixBMDrift.AppendixAGlobalConditionedLocalGaugeMartingale

/-! # Bayes on arbitrary stopped histories before a compact chart exit -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem appendixPhysicalWeightedTensorCompensator_one {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (t : Time) (w : EnsemblePath n) :
    appendixPhysicalWeightedTensorCompensator D rate x (fun _ _ => 1) t w =
      appendixPhysicalSurvivalLikelihood D rate x t w - appendixPhysicalSurvivalLikelihood D rate x 0 w := by
  have ht : appendixTensorTest (fun _ : Fin n => fun _ : ℝ => (1 : ℝ)) = (fun _ => 1) := by
    funext y
    simp [appendixTensorTest]
  have hg (y : Row n) : appendixSingularTensorGenerator D rate (fun _ _ => 1) y = 0 := by
    simp [appendixSingularTensorGenerator,ht,appendixPartial,appendixSecondPartial,iteratedDeriv_const]
  simp only [appendixPhysicalWeightedTensorCompensator,ht,hg,mul_one,mul_zero,
    intervalIntegral.integral_zero,sub_zero]

/-- Actual Bayes transport on every bounded stopping-time history before the
joint compact chart exit. The constant test supplies a genuine local gauge
martingale, and its event-wise optional sampling transports the density. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_chartPrefix_history_integral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (T : Time) (q₀ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hqK : ∀ w, q₀ w ≤ appendixCompactExit K observe T w)
    (F : EnsemblePath n → ℝ) (hF : StronglyMeasurable[hq₀.measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    Integrable F Q ∧ Integrable (fun w => appendixPhysicalSurvivalLikelihood D rate x (q₀ w) w * F w) P ∧
      (∫ w, F w ∂Q) = ∫ w, appendixPhysicalSurvivalLikelihood D rate x (q₀ w) w * F w ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  let W := appendixPhysicalSurvivalLikelihood D rate x
  let := independentLaw_isProbabilityMeasure hD hr (hKreg hxK).1
  have hq := appendixCompactExit_isStoppingTime K T
  have hFq : StronglyMeasurable[hq.measurableSpace] F :=
    hF.mono (hq₀.measurableSpace_mono hq (fun w => WithTop.coe_le_coe.mpr (hqK w)))
  obtain ⟨hFQ,hWFq,hBayes⟩ := hD.appendixConditioned_stopped_history_integral hAO rate horder hr x
    K hK hxK hKch T F hFq C hC
  obtain ⟨M,hM,hMc,hMe⟩ := hD.exists_appendixPhysicalWeightedTensor_local_martingale rate x l u hr hlu hseg
    K hK hxK hKbox hKreg hKch (fun _ _ => 1) (fun _ => contDiff_const) T
  have hMe' : ∀ᵐ w ∂P, ∀ t ≤ q w, M t w = W t w-W 0 w := by
    simpa only [appendixPhysicalWeightedTensorCompensator_one] using hMe
  obtain ⟨hMF₀,hMFq,hME⟩ := appendix_continuous_martingale_optional_weighted_integral P (appendixObservationFiltration n)
    M hM hMc q₀ q hq₀ hq hqK T (appendixCompactExit_le K observe T) F hF C hC
  have hFmeas : AEStronglyMeasurable F P := (hF.mono hq₀.measurableSpace_le).aestronglyMeasurable
  have hW0F : Integrable (fun w => W 0 w*F w) P :=
    (hD.appendixPhysicalSurvivalLikelihood_martingale hAO rate horder hr x (hKch hxK)).integrable 0 |>.mul_bdd hFmeas (ae_of_all _ hC)
  have he₀ : (fun w => M (q₀ w) w*F w) =ᵐ[P] (fun w => W (q₀ w) w*F w-W 0 w*F w) :=
    hMe'.mono (fun w hw => by dsimp only; rw [hw _ (hqK w),sub_mul])
  have heq : (fun w => M (q w) w*F w) =ᵐ[P] (fun w => W (q w) w*F w-W 0 w*F w) :=
    hMe'.mono (fun w hw => by dsimp only; rw [hw _ le_rfl,sub_mul])
  have hWF₀ : Integrable (fun w => W (q₀ w) w*F w) P := by
    apply (hMF₀.add hW0F).congr
    filter_upwards [he₀] with w hw
    change M (q₀ w) w*F w + W 0 w*F w = W (q₀ w) w*F w
    linarith
  rw [integral_congr_ae he₀,integral_congr_ae heq,
    integral_sub hWF₀ hW0F,integral_sub hWFq hW0F] at hME
  exact ⟨hFQ,hWF₀,hBayes.trans (by linarith)⟩

/-- Every earlier stopped-history event has the exact physical density at any
bounded chart-prefix stopping time. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_chartPrefix_history_setIntegral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (T : Time) (q₀ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hqK : ∀ w, q₀ w ≤ appendixCompactExit K observe T w)
    (F : EnsemblePath n → ℝ) (hF : StronglyMeasurable[hq₀.measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[hq₀.measurableSpace] A) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    (∫ w in A, F w ∂ProbabilityTheory.cond P (noCollision D.interval)) =
      ∫ w in A, appendixPhysicalSurvivalLikelihood D rate x (q₀ w) w*F w ∂P := by
  dsimp only
  have hAm := hq₀.measurableSpace_le A hA
  have hb (w) : ‖A.indicator F w‖ ≤ max C 0 := by
    by_cases hw : w ∈ A
    · simpa only [indicator_of_mem hw] using (hC w).trans (le_max_left C 0)
    · simp only [indicator_of_notMem hw,norm_zero]
      exact le_max_right C 0
  have he := (hD.appendixConditioned_chartPrefix_history_integral hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch T q₀ hq₀ hqK (A.indicator F) (hF.indicator hA) (max C 0) hb).2.2
  rw [integral_indicator hAm] at he
  have hind : (fun w => appendixPhysicalSurvivalLikelihood D rate x (q₀ w) w*A.indicator F w) =
      A.indicator (fun w => appendixPhysicalSurvivalLikelihood D rate x (q₀ w) w*F w) := by
    funext w
    by_cases hw : w ∈ A <;> simp [Set.indicator,hw]
  rwa [hind,integral_indicator hAm] at he

end MatrixBMDrift
