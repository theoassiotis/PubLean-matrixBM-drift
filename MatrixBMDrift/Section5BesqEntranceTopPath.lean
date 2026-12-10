module

public import MatrixBMDrift.Section5ConditionedPathKernel
public import MatrixBMDrift.Section5BesqEntranceTheorem
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Continuous positive-time top-row entrance paths from the actual strict-start
conditioned path kernel and the checked BESQ origin entrance family. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw

namespace MatrixBMDrift

/-- Mix actual supported continuous restart kernels and use the proved entrance
consistency to construct one continuous positive-time law. -/
theorem exists_positive_top_path_of_strict_kernel {n : ℕ}
    (S : Set (Row n)) (hS : IsOpen S)
    (K : Kernel S C(Time, Row n)) [IsMarkovKernel K]
    (Q : MarkovSemigroup (Row n))
    (hK : ∀ x : S, (∀ᵐ p ∂K x, ∀ t, p t ∈ S) ∧
      HasMarkovFiniteDimensionalLaws (K x) (fun t p => p t)
        (Measure.dirac x.val) Q.transitionFamily)
    (η : Time → Measure (Row n))
    (hη : ∀ t > 0, IsProbabilityMeasure (η t) ∧ η t Sᶜ = 0 ∧
      ∀ s, (η t).bind (Q.kernel s) = η (t+s)) :
    ∃ ν : Measure C(PositiveTime, Row n), IsProbabilityMeasure ν ∧
      (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S) ∧
      (∀ t : PositiveTime, HasMarkovFiniteDimensionalLaws (ν.map (restrict t))
        (fun r p => p r) (η t.val) Q.transitionFamily) ∧
      (∀ t : PositiveTime, ν.map (fun p => p t) = η t.val) ∧
      (∀ t : PositiveTime, ν.map (restrict t) =
        K ∘ₘ (η t.val).comap (Subtype.val : S → Row n)) := by
  let ξ (t : Time) : Measure S := (η t).comap Subtype.val
  let Λ : Kernel S (Row n) := Kernel.deterministic Subtype.val measurable_subtype_coe
  have hξ (t : Time) (ht : 0 < t) : IsProbabilityMeasure (ξ t) := by
    let : IsProbabilityMeasure (η t) := (hη t ht).1
    apply (MeasurableEmbedding.subtype_coe hS.measurableSet).isProbabilityMeasure_comap
    rw [Subtype.range_coe]
    exact ae_iff.mpr (hη t ht).2.1
  have hΛ (t : Time) (ht : 0 < t) : Λ ∘ₘ ξ t = η t := by
    dsimp only [Λ, ξ]
    rw [Measure.deterministic_comp_eq_map, map_comap_subtype_coe hS.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hη t ht).2.1)
  let μ (t : Time) := K ∘ₘ ξ t
  have hμ (t : Time) (ht : 0 < t) : IsProbabilityMeasure (μ t) := by
    let : IsProbabilityMeasure (ξ t) := hξ t ht
    exact inferInstanceAs (IsProbabilityMeasure (K ∘ₘ ξ t))
  have hShift (t : Time) : entranceShiftTransitions Q.transitionFamily t = Q.transitionFamily :=
    entranceShiftTransitions_eq_of_elapsed_family Q.transitionFamily Q.kernel (fun _ _ => rfl) t
  have hFDD (t : Time) (ht : 0 < t) :
      HasMarkovFiniteDimensionalLaws (μ t) (fun r p => p r) (η t)
        (entranceShiftTransitions Q.transitionFamily t) := by
    rw [hShift]
    have h := hasMarkovFiniteDimensionalLaws_initialMixture (ξ t) K Λ
      (fun r p => p r) (fun r => ContinuousMap.measurable_eval r) Q.transitionFamily
      (Eventually.of_forall (fun x => (hK x).2))
    rwa [hΛ t ht] at h
  have hCons (s t : Time) (hs : 0 < s) (hst : s ≤ t) :
      Q.transitionFamily.kernel s t ∘ₘ η s = η t := by
    change (η s).bind (Q.kernel (t-s)) = η t
    rw [(hη s hs).2.2 (t-s), add_tsub_cancel_of_le hst]
  let a := InterlacingDiffusions.Reflection.initialContactTime
  have ha := InterlacingDiffusions.Reflection.initialContactTime_pos
  let (j : ℕ) : IsProbabilityMeasure (μ (a j)) := hμ _ (ha j)
  obtain ⟨ν,hν,hTail,hLaw⟩ := exists_continuous_positive_time_entrance
    (id : Row n → Row n) measurable_id Q.transitionFamily η (fun t ht => (hη t ht).1)
    hCons a InterlacingDiffusions.Reflection.initialContactTime_antitone ha
    (fun j => μ (a j)) (fun j => hFDD _ (ha j))
    InterlacingDiffusions.Reflection.initialContactTime_tendsto
    (id : Row n → Row n) measurable_id (fun _ _ => ae_of_all _ (fun _ => rfl))
  have hPhys (t : Time) : ∀ᵐ p ∂μ t, ∀ r, p r ∈ S := by
    rw [ae_iff]
    change ((ξ t).bind K) {p : C(Time,Row n) | ∀ r, p r ∈ S}ᶜ = 0
    rw [Measure.bind_apply
      (InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        hS.isLocallyClosed).compl K.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall (fun x => ae_iff.mp (hK x).1))
  have hPhysical : ∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ S := by
    have hp : ∀ᵐ p ∂ν, ∀ j, ∀ r, restrict ⟨a j,ha j⟩ p r ∈ S := by
      apply ae_all_iff.mpr
      intro j
      exact ae_of_ae_map (PositiveTimePathLaw.measurable_restrict _).aemeasurable (hTail j ▸ hPhys (a j))
    filter_upwards [hp] with p hp t
    obtain ⟨j,hj⟩ := exists_restart_lt a
      InterlacingDiffusions.Reflection.initialContactTime_tendsto t
    have he : restrict ⟨a j,ha j⟩ p (t.val-a j) = p t := by
      apply congrArg p
      exact Subtype.ext (add_tsub_cancel_of_le hj.le)
    exact he ▸ hp j (t.val-a j)
  have hL (t : PositiveTime) : HasMarkovFiniteDimensionalLaws (ν.map (restrict t))
      (fun r p => p r) (η t.val) Q.transitionFamily := by
    simpa only [id_eq, hShift] using hLaw t
  refine ⟨ν,hν,hPhysical,hL,?_,?_⟩
  · intro t
    have hi := (hL t).initial
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) (PositiveTimePathLaw.measurable_restrict _)] at hi
    simpa only [Function.comp_def, PositiveTimePathLaw.restrict_apply, add_zero] using hi
  · intro t
    let : IsProbabilityMeasure ν := hν
    let : IsProbabilityMeasure (ν.map (restrict t)) :=
      (Measure.isProbabilityMeasure_map_iff (PositiveTimePathLaw.measurable_restrict t).aemeasurable).mpr hν
    let : IsProbabilityMeasure (μ t.val) := hμ _ t.property
    have hMt : HasMarkovFiniteDimensionalLaws (μ t.val) (fun r p => p r)
        (η t.val) Q.transitionFamily := by simpa only [hShift] using hFDD t.val t.property
    exact ContinuousPathHorizon.measure_eq_of_common_markovFDD_readout
      (ν.map (restrict t)) (μ t.val) (fun r p => p r) (fun r p => p r)
      (fun r => ContinuousMap.measurable_eval r) (fun r => ContinuousMap.measurable_eval r)
      (id : Row n → Row n) measurable_id
      (fun _ => ae_of_all _ (fun _ => rfl)) (fun _ => ae_of_all _ (fun _ => rfl))
      (η t.val) Q.transitionFamily (hL t) hMt

/-- A genuine continuous positive-time top-row entrance law at the coincident
origin. The original closed BESQ entrance measures, including a zero smallest
rate, are its exact time marginals. Restart consistency is proved, not assumed.
This assertion concerns the top row only and does not attach time zero. -/
theorem exists_besq_positive_time_top_entrance {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ Q : MarkovSemigroup (Row n),
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      ∃ ν : Measure C(PositiveTime, Row n), IsProbabilityMeasure ν ∧
        (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ positiveChamber n) ∧
        (∀ t : PositiveTime, HasMarkovFiniteDimensionalLaws (ν.map (restrict t))
          (fun r p => p r) (wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) Q.transitionFamily) ∧
        (∀ t : PositiveTime, ν.map (fun p => p t) = wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) := by
  have hν : 0 ≤ δ/2-1 := by linarith
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  let rate : Row n := fun i => μ.val i/2
  have hr : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i) (by norm_num)
  have hstrict : StrictMono rate := hμ.div_const (by norm_num)
  have hAO := hD.asymptoticallyOrdered_of_besq hν hI hp hψ
  obtain ⟨a,ha⟩ := hD.1.1
  let anchor : D.interval := ⟨a,ha⟩
  let K := conditionedSection3ContinuousPathKernel D hD hAO rate hstrict hr anchor
  obtain ⟨Q,hQ,hd⟩ := conditionedSection3PathKernel_common_semigroup D hD hAO rate hstrict hr anchor
  have hC : orderedIn D.interval n = positiveChamber n := by rw [hI]; rfl
  have hDensity : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) := by
    intro y hy t ht
    let x : ConditionedStrictStart D n := ⟨y, hC.symm ▸ hy⟩
    have h := hd x t ht
    change HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t y) at h
    rw [hC] at h
    apply h.congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Row n)))
      (measurableSet_positiveChamber n)] with z hz
    rw [hp,hψ]
    exact generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t hy hz
  have hEntrance := wideBesq_zero_entrance_of_mass hν μ hμ Q hDensity
    (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)
  have hK : ∀ x : ConditionedStrictStart D n,
      (∀ᵐ p ∂K x, ∀ t, p t ∈ orderedIn D.interval n) ∧
      HasMarkovFiniteDimensionalLaws (K x) (fun t p => p t) (Measure.dirac x.val) Q.transitionFamily := by
    intro x
    have hs := conditionedSection3ContinuousPathKernel_ae_start_support D hD hAO rate hstrict hr anchor x
    have hm : HasMarkovLaw (K x) (fun t w => w t) Q := by
      dsimp only [K, conditionedSection3ContinuousPathKernel]
      rw [Kernel.map_apply _ measurable_ensembleContinuousPath]
      exact hasMarkovLaw_map_observation ensembleContinuousPath measurable_ensembleContinuousPath
        (fun t w => w t) (fun t => ContinuousMap.measurable_eval t) (hQ x).1
    have hi : (K x).map (fun p => p 0) = Measure.dirac x.val := by
      rw [Measure.map_congr (hs.mono (fun _ h => h.1)), Measure.map_const, measure_univ, one_smul]
    exact ⟨hs.mono (fun _ h => h.2), hi ▸ section5_markovFDD_of_hasMarkovLaw hm⟩
  have hEta (t : Time) (ht : 0 < t) :
      IsProbabilityMeasure (wideBesqZeroEntranceMeasure (δ/2-1) μ t) ∧
      wideBesqZeroEntranceMeasure (δ/2-1) μ t (orderedIn D.interval n)ᶜ = 0 ∧
      ∀ s, (wideBesqZeroEntranceMeasure (δ/2-1) μ t).bind (Q.kernel s) =
        wideBesqZeroEntranceMeasure (δ/2-1) μ (t+s) := by
    simpa only [hC] using hEntrance t ht
  obtain ⟨ν,hProb,hSupport,hFDD,hMarginal,hTail⟩ := exists_positive_top_path_of_strict_kernel
    (orderedIn D.interval n) (isOpen_orderedIn D.isOpen_interval) K Q hK
    (wideBesqZeroEntranceMeasure (δ/2-1) μ) hEta
  exact ⟨Q,hDensity,ν,hProb,by simpa only [hC] using hSupport,hFDD,hMarginal⟩

/-- The constructed top path satisfies the pinned positive-time entrance
finite-law interface for the exact closed BESQ origin entrance measures. -/
theorem exists_besq_positive_time_top_entrance_fdd {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ Q : MarkovSemigroup (Row n),
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      ∃ ν : Measure C(PositiveTime, Row n), IsProbabilityMeasure ν ∧
        (∀ᵐ p ∂ν, ∀ t : PositiveTime, p t ∈ positiveChamber n) ∧
        HasEntranceFiniteDimensionalLaws ν
          (PositiveTimePathLaw.observe (id : Row n → Row n) (0 : Row n))
          (wideBesqZeroEntranceMeasure (δ/2-1) μ) Q.transitionFamily ∧
        (∀ t : PositiveTime, ν.map (fun p => p t) = wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) := by
  obtain ⟨Q,hQ,ν,hν,hSupport,hFDD,hMarginal⟩ :=
    exists_besq_positive_time_top_entrance δ hδ μ hμ
  refine ⟨Q,hQ,ν,hν,hSupport,?_,hMarginal⟩
  apply hasEntranceFiniteDimensionalLaws_of_restrict ν
    (wideBesqZeroEntranceMeasure (δ/2-1) μ) Q.transitionFamily id measurable_id 0
  intro t
  have he : entranceShiftTransitions Q.transitionFamily t.val = Q.transitionFamily :=
    entranceShiftTransitions_eq_of_elapsed_family Q.transitionFamily Q.kernel (fun _ _ => rfl) t.val
  simpa only [he, id_eq] using hFDD t

end MatrixBMDrift
