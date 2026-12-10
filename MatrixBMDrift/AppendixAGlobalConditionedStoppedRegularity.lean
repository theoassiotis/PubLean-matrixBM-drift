module
public import MatrixBMDrift.AppendixAGlobalConditionedRunningHistory

/-! # Canonical continuous stopped row-test processes -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A row state test compensated by a specified row generator function. -/
def appendixRowTestCompensator {n : ℕ} (F G : Row n → ℝ) (x : Row n)
    (t : Time) (w : EnsemblePath n) : ℝ :=
  F (observe t w) - F x - ∫ r in (0 : ℝ)..(t : ℝ), G (observe r.toNNReal w)

theorem measurable_appendixRowTestCompensator {n : ℕ} (F G : Row n → ℝ) (x : Row n)
    (hF : Continuous F) (hG : Continuous G) (t : Time) :
    Measurable[naturalPast (observe (n:=n)) t] (appendixRowTestCompensator F G x t) := by
  let : MeasurableSpace (EnsemblePath n) := naturalPast observe t
  let H (r : ℝ) (w : EnsemblePath n) := G (observe (min r.toNNReal t) w)
  have hH : Measurable (Function.uncurry H) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro w
      exact hG.comp (continuous_pi (fun i => (w i).property.comp (continuous_real_toNNReal.min continuous_const)))
    · intro r
      exact hG.measurable.comp (measurable_observe_naturalPast (min_le_right r.toNNReal t))
  have hInt : Measurable (fun w : EnsemblePath n => ∫ r in Ioc (0 : ℝ) (t : ℝ), H r w) :=
    (hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have heq (w : EnsemblePath n) : (∫ r in (0 : ℝ)..(t : ℝ), G (observe r.toNNReal w)) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), H r w := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    simp only [H,min_eq_left hrt]
  unfold appendixRowTestCompensator
  simp_rw [heq]
  exact ((hF.measurable.comp (measurable_observe_naturalPast le_rfl)).sub measurable_const).sub hInt

theorem continuous_appendixRowTestCompensator_path {n : ℕ} (F G : Row n → ℝ) (x : Row n)
    (hF : Continuous F) (hG : Continuous G) (w : EnsemblePath n) :
    Continuous (fun t => appendixRowTestCompensator F G x t w) := by
  have hg : Continuous (fun r : ℝ => G (observe r.toNNReal w)) :=
    hG.comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal))
  have hp : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u, G (observe r.toNNReal w)) :=
    continuous_iff_continuousAt.mpr (fun u => (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt)
  exact ((hF.comp (continuous_pi (fun i => (w i).property))).sub continuous_const).sub (hp.comp continuous_subtype_val)

theorem stronglyMeasurable_appendix_stopped_stateTest {n : ℕ} (F : Row n → ℝ)
    (hF : Continuous F) (q : EnsemblePath n → Time)
    (hq : IsStoppingTime (appendixObservationFiltration n) (fun w => (q w : WithTop Time))) :
    StronglyMeasurable[hq.measurableSpace] (fun w => F (observe (q w) w)) := by
  have ha : StronglyAdapted (appendixObservationFiltration n) (fun t (w : EnsemblePath n) => F (observe t w)) :=
    fun t => (hF.measurable.comp (measurable_observe_naturalPast (n:=n) le_rfl)).stronglyMeasurable
  have hc (w : EnsemblePath n) : Continuous (fun t => F (observe t w)) :=
    hF.comp (continuous_pi (fun i => (w i).property))
  have he : stoppedValue (fun t (w : EnsemblePath n) => F (observe t w)) (fun w => (q w : WithTop Time)) =
      (fun w => F (observe (q w) w)) := by
    funext w
    simp only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rw [← he]
  exact (measurable_stoppedValue (ha.isStronglyProgressive_of_continuous hc) hq).stronglyMeasurable

/-- The literal min-clock version of the standard stopped process. -/
def appendixStoppedRowTestCompensator {n : ℕ} (F G : Row n → ℝ) (x : Row n)
    (q : EnsemblePath n → Time) (t : Time) (w : EnsemblePath n) : ℝ :=
  appendixRowTestCompensator F G x (min t (q w)) w

theorem stronglyAdapted_appendixStoppedRowTestCompensator {n : ℕ}
    (F G : Row n → ℝ) (x : Row n) (hF : Continuous F) (hG : Continuous G)
    (q : EnsemblePath n → Time)
    (hq : IsStoppingTime (appendixObservationFiltration n) (fun w => (q w : WithTop Time))) :
    StronglyAdapted (appendixObservationFiltration n) (appendixStoppedRowTestCompensator F G x q) := by
  have he : appendixStoppedRowTestCompensator F G x q = stoppedProcess (appendixRowTestCompensator F G x) (fun w => (q w : WithTop Time)) := by
    funext t w
    simp only [appendixStoppedRowTestCompensator,stoppedProcess,← WithTop.coe_min,
      WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rw [he]
  have ha : StronglyAdapted (appendixObservationFiltration n) (appendixRowTestCompensator F G x) :=
    fun t => (measurable_appendixRowTestCompensator F G x hF hG t).stronglyMeasurable
  exact ha.stoppedProcess (continuous_appendixRowTestCompensator_path F G x hF hG) hq



theorem appendix_surviving_history_event {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω)) (q : Ω → Time)
    (hq : IsStoppingTime ℱ (fun w => (q w : WithTop Time))) (s : Time)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    MeasurableSet[(hq.min_const s).measurableSpace] (A ∩ {w | s < q w}) := by
  let B := A ∩ {w | s < q w}
  have hBs : MeasurableSet[ℱ s] B := by
    have he : {w | s < q w} = {w | (q w : WithTop Time) ≤ s}ᶜ := by
      ext w
      simp only [mem_ofPred_eq,mem_compl_iff,WithTop.coe_le_coe,not_le]
    exact hA.inter (he ▸ (hq.measurableSet_le s).compl)
  refine ⟨(le_iSup (fun t => (ℱ t : MeasurableSpace Ω)) s) B hBs,fun r => ?_⟩
  by_cases hsr : s ≤ r
  · have he : B ∩ {w | min (q w : WithTop Time) s ≤ r} = B := by
      ext w
      simp only [mem_inter_iff,mem_ofPred_eq]
      exact and_iff_left (min_le_right _ _ |>.trans (by exact_mod_cast hsr))
    rw [he]
    exact ℱ.mono hsr B hBs
  · have he : B ∩ {w | min (q w : WithTop Time) s ≤ r} = ∅ := by
      ext w
      simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      rintro ⟨_,hqw⟩
      have hqws : (s : WithTop Time) < q w := by exact_mod_cast hqw
      rw [min_eq_right hqws.le]
      exact_mod_cast not_le.mpr (lt_of_not_ge hsr)
    rw [he]
    exact @MeasurableSet.empty Ω (ℱ r)

theorem measurable_appendix_bounded_stop {n : ℕ} (q : EnsemblePath n → Time)
    (hq : IsStoppingTime (appendixObservationFiltration n) (fun w => (q w : WithTop Time)))
    (T : Time) (hT : ∀ w, q w ≤ T) : Measurable q := by
  have hh := (hq.measurable_of_le (fun w => WithTop.coe_le_coe.mpr (hT w))).untopA
  simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using
    hh.mono (naturalPast_observe_le T) le_rfl

theorem integrable_appendix_clock_row_integral {n : ℕ} (P : Measure (EnsemblePath n)) [IsFiniteMeasure P]
    (q : EnsemblePath n → Time) (hq : Measurable q) (T : Time) (hT : ∀ w, q w ≤ T)
    (G : Row n → ℝ) (hG : Continuous G) (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun w => ∫ r in (0 : ℝ)..(q w : ℝ), G (observe r.toNNReal w)) P := by
  have hm : Measurable (Function.uncurry (fun r : ℝ => fun w : EnsemblePath n => G (observe r.toNNReal w))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => hG.comp (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))
      (fun r => hG.measurable.comp (measurable_observe _))
  exact (appendix_clock_integral_swap P q hq T hT _ hm C (fun _ w => hC _)).1

end MatrixBMDrift
