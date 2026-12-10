module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesStoppedHistory

/-! # Event-wise optional sampling in the original row-history filtration -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The pinned upward grids preserve the order of actual stopping times. -/
theorem appendix_upwardTimeGrid_monotone (k : ℕ) : Monotone (upwardTimeGrid k) := by
  intro s t hst
  unfold upwardTimeGrid
  have hceil : Nat.ceil (((k : ℝ≥0)+1)*s) ≤ Nat.ceil (((k : ℝ≥0)+1)*t) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hst (by positivity))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hceil) (by positivity)

/-- Continuous martingales satisfy actual bounded optional sampling on every
event of the earlier stopping-time sigma algebra. Countable optional sampling
and the pinned L1 limit supply the passage to the original clocks. -/
theorem appendix_continuous_martingale_optional_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (q₀ q₁ : Ω → Time)
    (hq₀ : IsStoppingTime ℱ (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime ℱ (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (T : Time) (hT : ∀ w, q₁ w ≤ T)
    (A : Set Ω) (hA : MeasurableSet[hq₀.measurableSpace] A) :
    Integrable (fun w => M (q₀ w) w) P ∧ Integrable (fun w => M (q₁ w) w) P ∧
      (∫ w in A, M (q₀ w) w ∂P) = ∫ w in A, M (q₁ w) w ∂P := by
  let τ := fun (q : Ω → Time) k w => (upwardTimeGrid k (q w) : WithTop Time)
  have hstop (q : Ω → Time) (hq : IsStoppingTime ℱ (fun w => (q w : WithTop Time))) (k) :
      IsStoppingTime ℱ (τ q k) := upwardTimeGrid_isStoppingTime ℱ q hq k
  have hcount (q : Ω → Time) (k) : (range (τ q k)).Countable := by
    apply (Set.countable_range (fun j : ℕ => (((j : ℝ≥0)/((k : ℝ≥0)+1)) : WithTop Time))).mono
    rintro z ⟨w,rfl⟩
    exact ⟨Nat.ceil (((k : ℝ≥0)+1)*q w),rfl⟩
  have hb (q : Ω → Time) (hqT : ∀ w, q w ≤ T) (k w) : τ q k w ≤ T+1 := by
    apply WithTop.coe_le_coe.mpr
    exact (upwardTimeGrid_bounds k (q w)).2.trans
      (add_le_add (hqT w) ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))))
  have hconv (q : Ω → Time) : ∀ᵐ w ∂P,
      Tendsto (fun k => (τ q k w).untopA) atTop (𝓝 (q w)) := by
    apply ae_of_all
    intro w
    simpa only [τ,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using upwardTimeGrid_tendsto (q w)
  obtain ⟨hi₀,hl₀,_⟩ := continuous_martingale_bounded_time_limit ℱ M hM hc (τ q₀) (hstop q₀ hq₀)
    (T+1) (hb q₀ (fun w => (hqq w).trans (hT w))) (hcount q₀) q₀ (hconv q₀)
  obtain ⟨hi₁,hl₁,_⟩ := continuous_martingale_bounded_time_limit ℱ M hM hc (τ q₁) (hstop q₁ hq₁)
    (T+1) (hb q₁ hT) (hcount q₁) q₁ (hconv q₁)
  have he (k) : (∫ w in A, stoppedValue M (τ q₀ k) w ∂P) =
      ∫ w in A, stoppedValue M (τ q₁ k) w ∂P := by
    have hle : τ q₀ k ≤ τ q₁ k := fun w => WithTop.coe_le_coe.mpr
      (appendix_upwardTimeGrid_monotone k (hqq w))
    have hAk : MeasurableSet[(hstop q₀ hq₀ k).measurableSpace] A :=
      hq₀.measurableSpace_mono (hstop q₀ hq₀ k)
        (fun w => WithTop.coe_le_coe.mpr (upwardTimeGrid_bounds k (q₀ w)).1) A hA
    have hCE := hM.stoppedValue_ae_eq_condExp_of_le_of_countable_range
      (hstop q₁ hq₁ k) (hstop q₀ hq₀ k) hle (hb q₁ hT k) (hcount q₁ k) (hcount q₀ k)
    calc
      _ = ∫ w in A, P[stoppedValue M (τ q₁ k) | (hstop q₀ hq₀ k).measurableSpace] w ∂P :=
        setIntegral_congr_ae (hq₀.measurableSpace_le A hA) (hCE.mono (fun _ h _ => h))
      _ = _ := setIntegral_condExp ((hstop q₀ hq₀ k).measurableSpace_le_of_le (hb q₀ (fun w => (hqq w).trans (hT w)) k))
        (bounded_countable_stopped_integrable ℱ M hM (τ q₁ k) (hstop q₁ hq₁ k) (T+1) (hb q₁ hT k) (hcount q₁ k)) hAk
  have hlim₀ := tendsto_setIntegral_of_L1' (fun w => M (q₀ w) w)
    (Eventually.of_forall (fun k => bounded_countable_stopped_integrable ℱ M hM (τ q₀ k)
      (hstop q₀ hq₀ k) (T+1) (hb q₀ (fun w => (hqq w).trans (hT w)) k) (hcount q₀ k))) hl₀ A
  have hlim₁ := tendsto_setIntegral_of_L1' (fun w => M (q₁ w) w)
    (Eventually.of_forall (fun k => bounded_countable_stopped_integrable ℱ M hM (τ q₁ k)
      (hstop q₁ hq₁ k) (T+1) (hb q₁ hT k) (hcount q₁ k))) hl₁ A
  simp_rw [he] at hlim₀
  exact ⟨hi₀,hi₁,tendsto_nhds_unique hlim₀ hlim₁⟩

/-- Bounded observables of the earlier stopped history may be pulled through
actual optional sampling of a continuous martingale. -/
theorem appendix_continuous_martingale_optional_weighted_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (M : Time → Ω → ℝ) (hM : Martingale M ℱ P)
    (hc : ∀ w, Continuous (fun t => M t w))
    (q₀ q₁ : Ω → Time)
    (hq₀ : IsStoppingTime ℱ (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime ℱ (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (T : Time) (hT : ∀ w, q₁ w ≤ T)
    (F : Ω → ℝ) (hF : StronglyMeasurable[hq₀.measurableSpace] F)
    (C : ℝ) (hC : ∀ w, ‖F w‖ ≤ C) :
    Integrable (fun w => M (q₀ w) w*F w) P ∧ Integrable (fun w => M (q₁ w) w*F w) P ∧
      (∫ w, M (q₀ w) w*F w ∂P) = ∫ w, M (q₁ w) w*F w ∂P := by
  obtain ⟨hi₀,hi₁,_⟩ := appendix_continuous_martingale_optional_setIntegral P ℱ M hM
    (ae_of_all _ hc) q₀ q₁ hq₀ hq₁ hqq T hT univ MeasurableSet.univ
  have hFm : AEStronglyMeasurable F P := (hF.mono hq₀.measurableSpace_le).aestronglyMeasurable
  have hpi₀ : Integrable (fun w => M (q₀ w) w*F w) P := hi₀.mul_bdd hFm (ae_of_all _ hC)
  have hpi₁ : Integrable (fun w => M (q₁ w) w*F w) P := hi₁.mul_bdd hFm (ae_of_all _ hC)
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hmeas : StronglyMeasurable[hq₀.measurableSpace] (fun w => M (q₀ w) w) := by
    have heval : stoppedValue M (fun w => (q₀ w : WithTop Time)) = (fun w => M (q₀ w) w) := by
      funext w
      simp only [stoppedValue,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [← heval]
    exact (measurable_stoppedValue hprog hq₀).stronglyMeasurable
  have hCE : (fun w => M (q₀ w) w) =ᵐ[P] P[(fun w => M (q₁ w) w) | hq₀.measurableSpace] :=
    ae_eq_condExp_of_forall_setIntegral_eq hq₀.measurableSpace_le hi₁
      (fun _ _ _ => hi₀.integrableOn)
      (fun A hA _ => (appendix_continuous_martingale_optional_setIntegral P ℱ M hM
        (ae_of_all _ hc) q₀ q₁ hq₀ hq₁ hqq T hT A hA).2.2)
      hmeas.aestronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_right hF hpi₁ hi₁
  refine ⟨hpi₀,hpi₁,?_⟩
  calc
    _ = ∫ w, P[(fun w => M (q₁ w) w)*F | hq₀.measurableSpace] w ∂P :=
      (integral_congr_ae (hpull.trans (hCE.symm.mul EventuallyEq.rfl))).symm
    _ = _ := integral_condExp hq₀.measurableSpace_le

end MatrixBMDrift
