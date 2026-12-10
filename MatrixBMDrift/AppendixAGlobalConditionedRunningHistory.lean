module
public import MatrixBMDrift.AppendixAGlobalConditionedPrefixBayes

/-! # Conditional Fubini for increments between stopped histories -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators Classical
namespace MatrixBMDrift

/-- Bounded conditional Fubini between two ordered clocks, restricted to any
ambient measurable event. The open time endpoints are Lebesgue-null. -/
theorem appendix_between_clock_integral_swap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (q₀ q₁ : Ω → Time)
    (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (hqq : ∀ w, q₀ w ≤ q₁ w) (T : Time) (hT : ∀ w, q₁ w ≤ T)
    (A : Set Ω) (hA : MeasurableSet A) (F : ℝ → Ω → ℝ)
    (hm : Measurable (Function.uncurry F)) (C : ℝ) (hC : ∀ r w, ‖F r w‖ ≤ C) :
    Integrable (fun w => A.indicator (fun w => ∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), F r w) w) μ ∧
      (∫ w in A, (∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), F r w) ∂μ) =
        ∫ r in (0 : ℝ)..(T : ℝ), ∫ w,
          (if q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w ∧ w ∈ A then F r w else 0) ∂μ := by
  let H := fun r w => if q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w ∧ w ∈ A then F r w else 0
  have hHm : Measurable (Function.uncurry H) := by
    apply Measurable.ite _ hm measurable_const
    simpa only [Set.ofPred_and,Function.comp_def,Set.preimage] using
      (measurableSet_lt (hq₀.comp measurable_snd)
        (continuous_real_toNNReal.measurable.comp measurable_fst)).inter
          ((measurableSet_lt (continuous_real_toNNReal.measurable.comp measurable_fst) (hq₁.comp measurable_snd)).inter
            (measurable_snd hA))
  have hHi : Integrable (Function.uncurry H) ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod μ) :=
    (integrable_const C).mono' hHm.aestronglyMeasurable (ae_of_all _ (fun p => by
      change ‖(if q₀ p.2 < p.1.toNNReal ∧ p.1.toNNReal < q₁ p.2 ∧ p.2 ∈ A then F p.1 p.2 else 0)‖ ≤ C
      split_ifs
      · exact hC _ _
      · simpa only [norm_zero] using (norm_nonneg (F 0 p.2)).trans (hC 0 p.2)))
  have heq (w : Ω) : A.indicator (fun w => ∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), F r w) w =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), H r w := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw,intervalIntegral.integral_of_le (by exact_mod_cast hqq w),integral_Ioc_eq_integral_Ioo]
      have hs : Ioc (0 : ℝ) (T : ℝ) ∩ {r : ℝ | q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w} =
          Ioo (q₀ w : ℝ) (q₁ w : ℝ) := by
        ext r
        constructor
        · rintro ⟨hr,hl⟩
          change q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w at hl
          have hh : (q₀ w : ℝ) < (r.toNNReal : ℝ) ∧ (r.toNNReal : ℝ) < (q₁ w : ℝ) := by exact_mod_cast hl
          simpa only [Real.toNNReal_of_nonneg hr.1.le,NNReal.coe_mk,mem_Ioo] using hh
        · intro hr
          have hr0 : 0 < r := (q₀ w).coe_nonneg.trans_lt hr.1
          refine ⟨⟨hr0,hr.2.le.trans (by exact_mod_cast hT w)⟩,?_⟩
          change q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w
          exact_mod_cast (show (q₀ w : ℝ) < (r.toNNReal : ℝ) ∧ (r.toNNReal : ℝ) < (q₁ w : ℝ) by
            simpa only [Real.toNNReal_of_nonneg hr0.le,NNReal.coe_mk,mem_Ioo] using hr)
      have hS : MeasurableSet {r : ℝ | q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w} := by
        have hm0 : Measurable (fun _ : ℝ => q₀ w) := measurable_const
        have hm1 : Measurable (fun _ : ℝ => q₁ w) := measurable_const
        exact (measurableSet_lt (α := ℝ≥0) hm0 continuous_real_toNNReal.measurable).inter
          (measurableSet_lt (α := ℝ≥0) continuous_real_toNNReal.measurable hm1)
      have hh : (fun r => H r w) = {r : ℝ | q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w}.indicator (fun r => F r w) := by
        funext r
        simp only [H,hw,and_true,Set.indicator,mem_ofPred_eq]
      rw [hh,integral_indicator hS,Measure.restrict_restrict hS,inter_comm,hs]
    · simp only [indicator_of_notMem hw]
      have hh : (fun r => H r w) = (fun _ => 0) := by
        funext r
        simp only [H,hw,and_false,ite_false]
      rw [hh,integral_zero]
  have hident : (fun w => A.indicator (fun w => ∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), F r w) w) =
      (fun w => ∫ r in Ioc (0 : ℝ) (T : ℝ), H r w) := funext heq
  refine ⟨hident ▸ hHi.swap.integral_prod_left,?_⟩
  rw [← integral_indicator hA]
  simp_rw [heq]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (integral_integral_swap hHi).symm

/-- The actual conditioned running generator increment is transported on
every event of the earlier stopping-time history. Bounded chart extensions
supply the integrability required for both sides of conditional Fubini. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_chartPrefix_running_setIntegral
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKch : K ⊆ orderedIn D.interval n) (T : Time) (q₀ q₁ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (hqK : ∀ w, q₁ w ≤ appendixCompactExit K observe T w)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[hq₀.measurableSpace] A)
    (G H : Row n → ℝ) (hG : Continuous G) (hH : Continuous H)
    (C B : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) (hB : ∀ y, ‖H y‖ ≤ B)
    (heH : ∀ y ∈ K, H y = survivalQuotient D rate y / survivalQuotient D rate x) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let Q := ProbabilityTheory.cond P (noCollision D.interval)
    (∫ w in A, (∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), G (observe r.toNNReal w)) ∂Q) =
      ∫ w in A, (∫ r in (q₀ w : ℝ)..(q₁ w : ℝ), H (observe r.toNNReal w)*G (observe r.toNNReal w)) ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  have hx := hKch hxK
  let := independentLaw_isProbabilityMeasure hD hr hx.1
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  have hT₁ (w) : q₁ w ≤ T := (hqK w).trans (appendixCompactExit_le K observe T w)
  have hT₀ (w) : q₀ w ≤ T := (hqq w).trans (hT₁ w)
  have hqm₀ : Measurable q₀ := by
    have hh := (hq₀.measurable_of_le (fun w => WithTop.coe_le_coe.mpr (hT₀ w))).untopA
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh.mono (naturalPast_observe_le T) le_rfl
  have hqm₁ : Measurable q₁ := by
    have hh := (hq₁.measurable_of_le (fun w => WithTop.coe_le_coe.mpr (hT₁ w))).untopA
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh.mono (naturalPast_observe_le T) le_rfl
  have hAm := hq₀.measurableSpace_le A hA
  have hmG : Measurable (Function.uncurry (fun r : ℝ => fun w : EnsemblePath n => G (observe r.toNNReal w))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => hG.comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))
      (fun r => hG.measurable.comp (measurable_observe _))
  have hmHG : Measurable (Function.uncurry (fun r : ℝ => fun w : EnsemblePath n => H (observe r.toNNReal w)*G (observe r.toNNReal w))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => (hH.mul hG).comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))
      (fun r => (hH.mul hG).measurable.comp (measurable_observe _))
  have hiQ := appendix_between_clock_integral_swap Q q₀ q₁ hqm₀ hqm₁ hqq T hT₁ A hAm _ hmG C (fun _ w => hC _)
  have hiP := appendix_between_clock_integral_swap P q₀ q₁ hqm₀ hqm₁ hqq T hT₁ A hAm _ hmHG (B*C)
    (fun _ w => by rw [norm_mul]; exact mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg (H (observe 0 w))).trans (hB _)))
  rw [hiQ.2,hiP.2]
  apply intervalIntegral.integral_congr
  intro r _
  let E := {w : EnsemblePath n | q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w ∧ w ∈ A}
  have hE : MeasurableSet[naturalPast observe r.toNNReal] E := by
    have hAr := ((hq₀.measurableSet A).mp hA).2 r.toNNReal
    have he : E = (A ∩ {w | (q₀ w : WithTop Time) ≤ r.toNNReal}) ∩
        {w | (q₀ w : WithTop Time) < r.toNNReal} ∩ {w | (q₁ w : WithTop Time) ≤ r.toNNReal}ᶜ := by
      ext w
      simp only [E,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,WithTop.coe_le_coe,WithTop.coe_lt_coe,not_le]
      constructor
      · rintro ⟨h0,h1,ha⟩
        exact ⟨⟨⟨ha,h0.le⟩,h0⟩,h1⟩
      · rintro ⟨⟨⟨ha,_⟩,h0⟩,h1⟩
        exact ⟨h0,h1,ha⟩
    rw [he]
    exact (hAr.inter (hq₀.measurableSet_lt r.toNNReal)).inter (hq₁.measurableSet_le r.toNNReal).compl
  have hm : Measurable[naturalPast observe r.toNNReal] (fun w : EnsemblePath n => if w ∈ E then G (observe r.toNNReal w) else 0) :=
    Measurable.ite hE (hG.measurable.comp (measurable_observe_naturalPast le_rfl)) measurable_const
  dsimp only [Q,P]
  change (∫ w, (if w ∈ E then G (observe r.toNNReal w) else 0) ∂ProbabilityTheory.cond
    (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) = _
  rw [hD.appendixConditioned_history_integral hAO rate horder hr x hx r.toNNReal _ hm]
  apply integral_congr_ae
  filter_upwards [independentLaw_ae_start hD hr hx.1] with w hw
  by_cases he : w ∈ E
  · have hh : q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w ∧ w ∈ A := he
    simp only [he,ite_true,hh.1,hh.2.1,hh.2.2,and_self,ite_true]
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have hrt : r.toNNReal ≤ appendixCompactExit K observe T w := hh.2.1.le.trans (hqK w)
    rw [heH _ (hstay _ hrt)]
    have hpre : w ∈ chamberSurvival D.interval r.toNNReal := fun s hs => hKch (hstay s (hs.trans hrt))
    rw [show appendixPhysicalSurvivalLikelihood D rate x r.toNNReal w =
      survivalQuotient D rate (observe r.toNNReal w)/survivalQuotient D rate x from indicator_of_mem hpre _]
  · have hh : ¬(q₀ w < r.toNNReal ∧ r.toNNReal < q₁ w ∧ w ∈ A) := he
    simp only [he,hh,ite_false,mul_zero]

end MatrixBMDrift
