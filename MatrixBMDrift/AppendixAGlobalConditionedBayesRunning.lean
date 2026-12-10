module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesExit

/-! # Deterministic conditional Fubini up to genuine joint compact exits -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Everywhere continuous adapted sensors make their actual raw capped closed
exit a stopping time in the original filtration. -/
theorem appendix_closed_exit_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (f : Time → Ω → ℝ)
    (ha : StronglyAdapted ℱ f) (hc : ∀ w, Continuous (fun t => f t w)) (T : Time) :
    IsStoppingTime ℱ (fun w => (boundedClosedExitTime f T w : WithTop Time)) := by
  intro s
  by_cases hs : T ≤ s
  · have he : {w | (boundedClosedExitTime f T w : WithTop Time) ≤ s} = univ := by
      ext w
      simp only [mem_ofPred_eq,mem_univ,iff_true,WithTop.coe_le_coe]
      exact (boundedClosedExitTime_le f T w).trans hs
    rw [he]
    exact MeasurableSet.univ
  · have hsT : s < T := lt_of_not_ge hs
    have he : {w | (boundedClosedExitTime f T w : WithTop Time) ≤ s} = closedPrefixEvent f s := by
      ext w
      rw [closedPrefixEvent_iff f s w (hc w)]
      simp only [mem_ofPred_eq,WithTop.coe_le_coe]
      constructor
      · intro h
        exact ⟨_,h,boundedClosedExitTime_touch f T w (hc w) (h.trans_lt hsT)⟩
      · rintro ⟨r,hrs,hr⟩
        have hh : boundedClosedExitTime f T w ≤ r := by
          unfold boundedClosedExitTime
          apply csInf_le ⟨0,fun _ _ => bot_le⟩
          exact Or.inl ⟨hrs.trans hsT.le,hr⟩
        exact hh.trans hrs
    rw [he]
    exact closedPrefixEvent_measurable ℱ f ha s

/-- Bounded joint measurability justifies Fubini for a variable bounded clock.
The endpoint is harmless for Lebesgue time integration. -/
theorem appendix_clock_integral_swap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (q : Ω → Time) (hq : Measurable q)
    (T : Time) (hT : ∀ w, q w ≤ T) (F : ℝ → Ω → ℝ)
    (hm : Measurable (Function.uncurry F)) (C : ℝ) (hC : ∀ r w, ‖F r w‖ ≤ C) :
    Integrable (fun w => ∫ r in (0 : ℝ)..(q w : ℝ), F r w) μ ∧
      (∫ w, (∫ r in (0 : ℝ)..(q w : ℝ), F r w) ∂μ) =
        ∫ r in (0 : ℝ)..(T : ℝ), ∫ w, (if r.toNNReal < q w then F r w else 0) ∂μ := by
  let H := fun r w => if r.toNNReal < q w then F r w else 0
  have hHm : Measurable (Function.uncurry H) := by
    exact Measurable.ite (measurableSet_lt (continuous_real_toNNReal.measurable.comp measurable_fst)
      (hq.comp measurable_snd)) hm measurable_const
  have hHi : Integrable (Function.uncurry H) ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod μ) :=
    (integrable_const C).mono' hHm.aestronglyMeasurable (ae_of_all _ (fun p => by
      change ‖(if p.1.toNNReal < q p.2 then F p.1 p.2 else 0)‖ ≤ C
      split_ifs
      · exact hC _ _
      · simpa only [norm_zero] using (norm_nonneg (F 0 p.2)).trans (hC 0 p.2)))
  have heq (w : Ω) : (∫ r in (0 : ℝ)..(q w : ℝ), F r w) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), H r w := by
    rw [intervalIntegral.integral_of_le (q w).coe_nonneg,integral_Ioc_eq_integral_Ioo]
    have hs : Ioc (0 : ℝ) (T : ℝ) ∩ {r : ℝ | r.toNNReal < q w} = Ioo (0 : ℝ) (q w : ℝ) := by
      ext r
      constructor
      · rintro ⟨hr,hl⟩
        exact ⟨hr.1,by exact_mod_cast (show (r.toNNReal : ℝ) < q w from hl) |>.trans_le' (Real.le_coe_toNNReal r)⟩
      · intro hr
        refine ⟨⟨hr.1,hr.2.le.trans (by exact_mod_cast hT w)⟩,?_⟩
        exact_mod_cast (show (r.toNNReal : ℝ) < q w by simpa [Real.toNNReal_of_nonneg hr.1.le] using hr.2)
    change _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), {r : ℝ | r.toNNReal < q w}.indicator (fun r => F r w) r
    rw [integral_indicator (measurableSet_lt continuous_real_toNNReal.measurable measurable_const),
      Measure.restrict_restrict (measurableSet_lt continuous_real_toNNReal.measurable measurable_const),inter_comm,hs]
  simp_rw [heq]
  refine ⟨hHi.swap.integral_prod_left,?_⟩
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (integral_integral_swap hHi).symm

/-- Deterministic-time Bayes and bounded conditional Fubini transport the
running integral up to the actual compact exit. A bounded continuous surrogate
for the gauge is used only outside the chart, where the stopped integrand is zero. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_compact_exit_running_integral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKch : K ⊆ orderedIn D.interval n)
    (G H : Row n → ℝ) (hG : Continuous G) (hH : Continuous H)
    (C B : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) (hB : ∀ y, ‖H y‖ ≤ B)
    (heH : ∀ y ∈ K, H y = survivalQuotient D rate y / survivalQuotient D rate x)
    (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    let q := appendixCompactExit K observe T
    Integrable (fun w => ∫ r in (0 : ℝ)..(q w : ℝ), G (observe r.toNNReal w)) Q ∧
      Integrable (fun w => ∫ r in (0 : ℝ)..(q w : ℝ), H (observe r.toNNReal w)*G (observe r.toNNReal w)) P ∧
      (∫ w, (∫ r in (0 : ℝ)..(q w : ℝ), G (observe r.toNNReal w)) ∂Q) =
        ∫ w, (∫ r in (0 : ℝ)..(q w : ℝ), H (observe r.toNNReal w)*G (observe r.toNNReal w)) ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  let ℱ := appendixObservationFiltration n
  let sensor := fun t (w : EnsemblePath n) => Metric.infDist (observe t w) Kᶜ
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable
      (measurable_observe_naturalPast (n:=n) le_rfl).stronglyMeasurable
  have hsc (w : EnsemblePath n) : Continuous (fun t => sensor t w) :=
    (Metric.continuous_infDist_pt _).comp (continuous_pi (fun i => (w i).property))
  have hstop : IsStoppingTime ℱ (fun w => (q w : WithTop Time)) :=
    appendix_closed_exit_isStoppingTime ℱ sensor hsa hsc T
  have hq : Measurable q := by
    have hh := (hstop.measurable_of_le (fun w => WithTop.coe_le_coe.mpr (appendixCompactExit_le K observe T w))).untopA
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh.mono (ℱ.le T) le_rfl
  have hmG : Measurable (Function.uncurry (fun r : ℝ => fun w : EnsemblePath n => G (observe r.toNNReal w))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => hG.comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))
      (fun r => hG.measurable.comp (measurable_observe _))
  have hmHG : Measurable (Function.uncurry (fun r : ℝ => fun w : EnsemblePath n => H (observe r.toNNReal w)*G (observe r.toNNReal w))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => (hH.mul hG).comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))
      (fun r => (hH.mul hG).measurable.comp (measurable_observe _))
  have hiQ := appendix_clock_integral_swap Q q hq T (appendixCompactExit_le K observe T) _ hmG C (fun _ w => hC _)
  have hiP := appendix_clock_integral_swap P q hq T (appendixCompactExit_le K observe T) _ hmHG (B*C)
    (fun _ w => by rw [norm_mul]; exact mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg (H (observe 0 w))).trans (hB _)))
  refine ⟨hiQ.1,hiP.1,?_⟩
  rw [hiQ.2,hiP.2]
  apply intervalIntegral.integral_congr
  intro r _
  have hA : MeasurableSet[naturalPast observe r.toNNReal] {w : EnsemblePath n | r.toNNReal < q w} := by
    have hh := (hstop.measurableSet_le r.toNNReal).compl
    convert hh using 1 <;> ext w <;> simp only [mem_ofPred_eq,mem_compl_iff,WithTop.coe_le_coe,not_le]
  have hm : Measurable[naturalPast observe r.toNNReal] (fun w : EnsemblePath n => if r.toNNReal < q w then G (observe r.toNNReal w) else 0) :=
    Measurable.ite hA (hG.measurable.comp (measurable_observe_naturalPast le_rfl)) measurable_const
  dsimp only [Q,P]
  rw [hD.appendixConditioned_history_integral hAO rate horder hr x hx r.toNNReal _ hm]
  apply integral_congr_ae
  filter_upwards [independentLaw_ae_start hD hr hx.1] with w hw
  by_cases hlt : r.toNNReal < q w
  · simp only [hlt,ite_true]
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    rw [heH _ (hstay _ hlt.le)]
    have hpre : w ∈ chamberSurvival D.interval r.toNNReal :=
      fun s hs => hKch (hstay s (hs.trans hlt.le))
    have heW : appendixPhysicalSurvivalLikelihood D rate x r.toNNReal w =
        survivalQuotient D rate (observe r.toNNReal w) / survivalQuotient D rate x :=
      indicator_of_mem hpre _
    rw [heW]
  · simp only [hlt,ite_false,mul_zero]

end MatrixBMDrift
