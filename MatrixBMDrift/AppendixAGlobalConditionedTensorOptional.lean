module
public import MatrixBMDrift.AppendixAGlobalConditionedStoppedRegularity

/-! # Actual conditioned tensor generator identities on stopped histories -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Exact generator identities under the actual conditioned law between two
arbitrary bounded stopping times in a compact chamber chart, on every event
of the earlier stopped history. The bounded chart generator G is identified
pointwise with equation (50); H is its genuine continuous gauge extension. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_tensor_chart_optional
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (CF : ℝ) (hCF : ∀ y, ‖appendixTensorTest f y‖ ≤ CF)
    (G H : Row n → ℝ) (hG : Continuous G) (hH : Continuous H)
    (CG CH : ℝ) (hCG : ∀ y, ‖G y‖ ≤ CG) (hCH : ∀ y, ‖H y‖ ≤ CH)
    (heG : EqOn G (appendixSingularTensorGenerator D rate f) K)
    (heH : ∀ y ∈ K, H y = survivalQuotient D rate y / survivalQuotient D rate x)
    (T : Time) (q₀ q₁ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (hqK : ∀ w, q₁ w ≤ appendixCompactExit K observe T w)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[hq₀.measurableSpace] A) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let U := appendixRowTestCompensator (appendixTensorTest f) G x
    Integrable (fun w => U (q₀ w) w) Q ∧ Integrable (fun w => U (q₁ w) w) Q ∧
      (∫ w in A, U (q₀ w) w ∂Q) = ∫ w in A, U (q₁ w) w ∂Q := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let F := appendixTensorTest f
  let W := appendixPhysicalSurvivalLikelihood D rate x
  let J := fun w => W 0 w*F (observe 0 w)
  let I := fun (q : EnsemblePath n → Time) w => ∫ r in (0 : ℝ)..(q w : ℝ), G (observe r.toNNReal w)
  let IH := fun (q : EnsemblePath n → Time) w => ∫ r in (0 : ℝ)..(q w : ℝ), H (observe r.toNNReal w)*G (observe r.toNNReal w)
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  have hFc : Continuous F := continuous_appendixTensorTest f (fun i => (hf i).continuous)
  have hT₁ (w) : q₁ w ≤ T := (hqK w).trans (appendixCompactExit_le K observe T w)
  have hT₀ (w) : q₀ w ≤ T := (hqq w).trans (hT₁ w)
  have hq₀K (w) : q₀ w ≤ appendixCompactExit K observe T w := (hqq w).trans (hqK w)
  have hqm₀ := measurable_appendix_bounded_stop q₀ hq₀ T hT₀
  have hqm₁ := measurable_appendix_bounded_stop q₁ hq₁ T hT₁
  have hFs₀ := stronglyMeasurable_appendix_stopped_stateTest F hFc q₀ hq₀
  have hFs₁ := stronglyMeasurable_appendix_stopped_stateTest F hFc q₁ hq₁
  have hWF₀ := (hD.appendixConditioned_chartPrefix_history_integral hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch T q₀ hq₀ hq₀K _ hFs₀ CF (fun w => hCF _)).2.1
  have hWF₁ := (hD.appendixConditioned_chartPrefix_history_integral hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch T q₁ hq₁ hqK _ hFs₁ CF (fun w => hCF _)).2.1
  have hFi₀ : Integrable (fun w => F (observe (q₀ w) w)) Q :=
    (integrable_const CF).mono' (hFs₀.mono hq₀.measurableSpace_le).aestronglyMeasurable (ae_of_all _ (fun w => hCF _))
  have hFi₁ : Integrable (fun w => F (observe (q₁ w) w)) Q :=
    (integrable_const CF).mono' (hFs₁.mono hq₁.measurableSpace_le).aestronglyMeasurable (ae_of_all _ (fun w => hCF _))
  have hIi₀ : Integrable (I q₀) Q := integrable_appendix_clock_row_integral Q q₀ hqm₀ T hT₀ G hG CG hCG
  have hIi₁ : Integrable (I q₁) Q := integrable_appendix_clock_row_integral Q q₁ hqm₁ T hT₁ G hG CG hCG
  have hHG : ∀ y, ‖H y*G y‖ ≤ CH*CG := fun y => by
    rw [norm_mul]
    exact mul_le_mul (hCH y) (hCG y) (norm_nonneg _) ((norm_nonneg (H y)).trans (hCH y))
  have hIHi₀ : Integrable (IH q₀) P := integrable_appendix_clock_row_integral P q₀ hqm₀ T hT₀ _ (hH.mul hG) _ hHG
  have hIHi₁ : Integrable (IH q₁) P := integrable_appendix_clock_row_integral P q₁ hqm₁ T hT₁ _ (hH.mul hG) _ hHG
  have hJi : Integrable J P :=
    (hD.appendixPhysicalSurvivalLikelihood_martingale hAO rate horder hr x hx).integrable 0 |>.mul_bdd
      (hFc.measurable.comp (measurable_observe 0)).aestronglyMeasurable (ae_of_all _ (fun w => hCF _))
  have hComp (q : EnsemblePath n → Time) (hqB : ∀ w, q w ≤ appendixCompactExit K observe T w) :
      (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q w) w) =ᵐ[P]
        (fun w => W (q w) w*F (observe (q w) w)-J w-IH q w) := by
    filter_upwards [independentLaw_ae_start hD hr hx.1] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    unfold appendixPhysicalWeightedTensorCompensator
    change _ - J w - _ = _ - J w - IH q w
    congr 1
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le (q w).coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ appendixCompactExit K observe T w := by
      apply le_trans _ (hqB w)
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    dsimp only
    rw [heH _ (hstay _ hrt),heG (hstay _ hrt)]
    have hpre : w ∈ chamberSurvival D.interval r.toNNReal := fun s hs => hKch (hstay s (hs.trans hrt))
    rw [show appendixPhysicalSurvivalLikelihood D rate x r.toNNReal w =
      survivalQuotient D rate (observe r.toNNReal w)/survivalQuotient D rate x from indicator_of_mem hpre _]
  have hAm := hq₀.measurableSpace_le A hA
  obtain ⟨_,_,hPE⟩ := hD.appendixIndependent_physicalWeightedTensor_optional_setIntegral rate x l u hr hlu hseg
    K hK hxK hKbox hKreg hKch f hf T q₀ q₁ hq₀ hq₁ hqq hqK A hA
  rw [setIntegral_congr_ae hAm ((hComp q₀ hq₀K).mono (fun _ h _ => h)),
    setIntegral_congr_ae hAm ((hComp q₁ hqK).mono (fun _ h _ => h))] at hPE
  rw [integral_sub (f := fun w => W (q₀ w) w*F (observe (q₀ w) w)-J w)
      (hWF₀.integrableOn.sub hJi.integrableOn) hIHi₀.integrableOn,
    integral_sub hWF₀.integrableOn hJi.integrableOn,
    integral_sub (f := fun w => W (q₁ w) w*F (observe (q₁ w) w)-J w)
      (hWF₁.integrableOn.sub hJi.integrableOn) hIHi₁.integrableOn,
    integral_sub hWF₁.integrableOn hJi.integrableOn] at hPE
  have hA₁ := hq₀.measurableSpace_mono hq₁ (fun w => WithTop.coe_le_coe.mpr (hqq w)) A hA
  have hE₀ := hD.appendixConditioned_chartPrefix_history_setIntegral hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch T q₀ hq₀ hq₀K _ hFs₀ CF (fun w => hCF _) A hA
  have hE₁ := hD.appendixConditioned_chartPrefix_history_setIntegral hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch T q₁ hq₁ hqK _ hFs₁ CF (fun w => hCF _) A hA₁
  have hRun := hD.appendixConditioned_chartPrefix_running_setIntegral hAO rate horder hr x K hK hxK hKch T
    q₀ q₁ hq₀ hq₁ hqq hqK A hA G H hG hH CG CH hCG hCH heH
  have hAdj (V : Row n → ℝ) (hV : Continuous V) (w : EnsemblePath n) :
      (∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), V (observe r.toNNReal w)) =
        (∫ r in (0 : ℝ)..(q₁ w : ℝ), V (observe r.toNNReal w))-
          ∫ r in (0 : ℝ)..(q₀ w : ℝ), V (observe r.toNNReal w) := by
    have hc : Continuous (fun r : ℝ => V (observe r.toNNReal w)) :=
      hV.comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal))
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (q₀ w)) (hc.intervalIntegrable (μ := volume) (q₀ w : ℝ) (q₁ w))
    linarith
  simp_rw [hAdj G hG,hAdj (fun y => H y*G y) (hH.mul hG)] at hRun
  rw [integral_sub hIi₁.integrableOn hIi₀.integrableOn,integral_sub hIHi₁.integrableOn hIHi₀.integrableOn] at hRun
  have hUi₀ : Integrable (fun w => appendixRowTestCompensator F G x (q₀ w) w) Q :=
    (hFi₀.sub (integrable_const (F x))).sub hIi₀
  have hUi₁ : Integrable (fun w => appendixRowTestCompensator F G x (q₁ w) w) Q :=
    (hFi₁.sub (integrable_const (F x))).sub hIi₁
  refine ⟨hUi₀,hUi₁,?_⟩
  change (∫ w in A, F (observe (q₀ w) w)-F x-I q₀ w ∂Q) = ∫ w in A, F (observe (q₁ w) w)-F x-I q₁ w ∂Q
  rw [integral_sub (f := fun w => F (observe (q₀ w) w)-F x)
      (hFi₀.integrableOn.sub (integrable_const _)) hIi₀.integrableOn,
    integral_sub hFi₀.integrableOn (integrable_const _),
    integral_sub (f := fun w => F (observe (q₁ w) w)-F x)
      (hFi₁.integrableOn.sub (integrable_const _)) hIi₁.integrableOn,
    integral_sub hFi₁.integrableOn (integrable_const _)]
  linarith only [hPE,hE₀,hE₁,hRun]

end MatrixBMDrift
