module

public import MatrixBMDrift.Section5BesqDriftedExit

/-! Zero attachment retaining the entire original conditioned positive-time
law: its transition family, every shifted path tail, and each actual restart
mixture remain in the public conclusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
namespace MatrixBMDrift

/-- A zero-attached original top law, with its actual full positive-time
transition laws and restart mixtures retained, rather than only marginals. -/
structure BesqOriginalOriginPathLaw {n : ℕ} (ν₀ : ℝ) (μ : ClosedChamber n)
    (S : Set (Row n)) (K : Kernel S C(Time,Row n)) (Q : MarkovSemigroup (Row n)) where
  punctured : Measure C(PositiveTime,Row n)
  probability_punctured : IsProbabilityMeasure punctured
  punctured_support : ∀ᵐ p ∂punctured, ∀ t : PositiveTime, p t ∈ positiveChamber n
  punctured_finite_laws : ∀ a : PositiveTime,
    HasMarkovFiniteDimensionalLaws (punctured.map (restrict a)) (fun t p => p t)
      (wideBesqZeroEntranceMeasure ν₀ μ a.val) Q.transitionFamily
  punctured_restart_mixture : ∀ a : PositiveTime,
    punctured.map (restrict a) = K ∘ₘ
      (wideBesqZeroEntranceMeasure ν₀ μ a.val).comap (Subtype.val : S → Row n)
  attach : C(PositiveTime,Row n) → C(Time,Row n)
  measurable_attach : Measurable attach
  attach_zero : ∀ p, attach p 0 = 0
  attach_positive : ∀ᵐ p ∂punctured, ∀ t : PositiveTime, attach p t.val = p t
  recover_punctured : (punctured.map attach).map puncture = punctured
  probability_attached : IsProbabilityMeasure (punctured.map attach)
  attached_support : ∀ᵐ p ∂punctured.map attach,
    p 0 = 0 ∧ ∀ t : PositiveTime, p t.val ∈ positiveChamber n
  attached_marginal : ∀ t : PositiveTime,
    (punctured.map attach).map (fun p => p t.val) = wideBesqZeroEntranceMeasure ν₀ μ t.val
  attached_finite_laws : ∀ a : PositiveTime,
    HasMarkovFiniteDimensionalLaws ((punctured.map attach).map (restrict a ∘ puncture))
      (fun t p => p t) (wideBesqZeroEntranceMeasure ν₀ μ a.val) Q.transitionFamily
  attached_restart_mixture : ∀ a : PositiveTime,
    (punctured.map attach).map (restrict a ∘ puncture) = K ∘ₘ
      (wideBesqZeroEntranceMeasure ν₀ μ a.val).comap (Subtype.val : S → Row n)

/-- The original restart kernel constructs the punctured law; zero
attachment preserves its complete finite laws and its actual restart mixtures. -/
theorem exists_besq_originalOriginPathLaw_of_uniform_exit {n : ℕ} {ν₀ : ℝ}
    (hν₀ : 0 ≤ ν₀) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : Set (Row n)) (hS : S = positiveChamber n)
    (K : Kernel S C(Time,Row n)) [IsMarkovKernel K]
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν₀ μ.val))
    (hK : ∀ x : S, (∀ᵐ p ∂K x, ∀ t, p t ∈ S) ∧
      HasMarkovFiniteDimensionalLaws (K x) (fun t p => p t)
        (Measure.dirac x.val) Q.transitionFamily)
    (hExit : ∀ ε > 0, ∀ d : ℝ≥0∞, 0 < d →
      ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
        ∀ x : S, dist x.val 0 < r →
          K x (elapsedExit (ContinuousMap.id (Row n)) 0 ε T) ≤ d) :
    Nonempty (BesqOriginalOriginPathLaw ν₀ μ S K Q) := by
  let η := wideBesqZeroEntranceMeasure ν₀ μ
  have hEntrance := wideBesq_zero_entrance_of_mass hν₀ μ hμ Q hQ
    (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν₀ μ hμ)
  have hη (t : Time) (ht : 0 < t) : IsProbabilityMeasure (η t) ∧ η t Sᶜ = 0 ∧
      ∀ s, (η t).bind (Q.kernel s) = η (t+s) := by simpa only [hS] using hEntrance t ht
  have hOpen : IsOpen S := by rw [hS]; exact isOpen_orderedIn isOpen_Ioi
  obtain ⟨ν,hν,hSupport,hFDD,hMarginal,hTail⟩ := exists_positive_top_path_of_strict_kernel
    S hOpen K Q hK η hη
  let ξ (t : Time) : Measure S := (η t).comap Subtype.val
  have hξ (t : Time) (ht : 0 < t) : IsProbabilityMeasure (ξ t) := by
    let : IsProbabilityMeasure (η t) := (hη t ht).1
    apply (MeasurableEmbedding.subtype_coe hOpen.measurableSet).isProbabilityMeasure_comap
    rw [Subtype.range_coe]
    exact ae_iff.mpr (hη t ht).2.1
  have hρ (t : Time) (ht : 0 < t) :
      (wideBesqZeroEntranceProbability hν₀ μ hμ t : Measure (Row n)) = (ξ t).map Subtype.val := by
    rw [wideBesqZeroEntranceProbability, dite_eq_left ht]
    change η t = ((η t).comap (Subtype.val : S → Row n)).map Subtype.val
    rw [map_comap_subtype_coe hOpen.measurableSet,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hη t ht).2.1)]
  have hLimit : ∀ᵐ (p : C(PositiveTime,Row n)) ∂ν, Tendsto p zeroGerm (𝓝 (0 : Row n)) := by
    have h := ae_tendsto_zero_of_weak_concentration_and_kernel_exit ν K ξ hξ
      (Subtype.val : S → Row n) measurable_subtype_coe (ContinuousMap.id (Row n)) 0
      (wideBesqZeroEntranceProbability hν₀ μ hμ) hρ
      (tendsto_wideBesqZeroEntranceProbability_zero hν₀ μ hμ) hExit
      InterlacingDiffusions.Reflection.initialContactTime
      InterlacingDiffusions.Reflection.initialContactTime_antitone
      InterlacingDiffusions.Reflection.initialContactTime_pos
      InterlacingDiffusions.Reflection.initialContactTime_tendsto
      (fun j => hTail ⟨_,InterlacingDiffusions.Reflection.initialContactTime_pos j⟩)
    simpa only [ContinuousMap.id_apply, Function.comp_def] using h
  obtain ⟨F,hF,hZero,hPuncture⟩ := exists_measurable_attach_zero ν (fun _ => 0) measurable_const hLimit
  have hPos : ∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t := by
    filter_upwards [hPuncture] with p hp t
    exact congrArg (fun q : C(PositiveTime,Row n) => q t) hp
  have hRecover : (ν.map F).map PositiveTimePathLaw.puncture = ν := by
    rw [Measure.map_map measurable_puncture hF]
    exact (Measure.map_congr hPuncture).trans Measure.map_id
  let : IsProbabilityMeasure ν := hν
  have hProb : IsProbabilityMeasure (ν.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hν
  have hZeroAe : ∀ᵐ p ∂ν.map F, p 0 = 0 :=
    (ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mpr
      (ae_of_all _ hZero)
  have hStrict : ∀ᵐ p ∂ν.map F, ∀ t : PositiveTime, p t.val ∈ positiveChamber n := by
    have hh : ∀ᵐ p ∂(ν.map F).map PositiveTimePathLaw.puncture,
        ∀ t : PositiveTime, p t ∈ positiveChamber n := by
      rw [hRecover]
      simpa only [hS] using hSupport
    exact ae_of_ae_map measurable_puncture.aemeasurable hh
  have hAttached (a : PositiveTime) :
      (ν.map F).map (restrict a ∘ puncture) = ν.map (restrict a) :=
    besqTop_attachZero_positive_observable_law ν F hRecover (restrict a) (measurable_restrict a)
  refine ⟨{ punctured := ν
            probability_punctured := hν
            punctured_support := by simpa only [hS] using hSupport
            punctured_finite_laws := hFDD
            punctured_restart_mixture := hTail
            attach := F
            measurable_attach := hF
            attach_zero := hZero
            attach_positive := hPos
            recover_punctured := hRecover
            probability_attached := hProb
            attached_support := hZeroAe.and hStrict
            attached_marginal := ?_
            attached_finite_laws := ?_
            attached_restart_mixture := ?_ }⟩
  · intro t
    rw [Measure.map_map (ContinuousMap.measurable_eval t.val) hF]
    exact (Measure.map_congr (hPos.mono (fun _ h => h t))).trans (hMarginal t)
  · intro a
    rw [hAttached a]
    exact hFDD a
  · intro a
    rw [hAttached a]
    exact hTail a

/-- The original Section-3 conditioned restart kernel receives zero
attachment with its actual full transition and restart laws retained. Every
analytic input, including the uniform exit estimate, has been discharged. -/
theorem exists_conditioned_besq_originalOriginPathLaw {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ/2-1)) (hψ : D.eigenfunction = besselPhi (δ/2-1))
    (a : D.interval) :
    ∃ Q : MarkovSemigroup (Row n),
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      Nonempty (BesqOriginalOriginPathLaw (δ/2-1) μ (orderedIn D.interval n)
        (besqConditionedTopRestartKernel D hD δ hδ μ hμ hI hp hψ a) Q) := by
  have hν₀ : 0 ≤ δ/2-1 := by linarith
  let rate : Row n := fun i => μ.val i/2
  have hr : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i) (by norm_num)
  have hstrict : StrictMono rate := hμ.div_const (by norm_num)
  have hAO := hD.asymptoticallyOrdered_of_besq hν₀ hI hp hψ
  let K := besqConditionedTopRestartKernel D hD δ hδ μ hμ hI hp hψ a
  obtain ⟨Q,hQ,hd⟩ := conditionedSection3PathKernel_common_semigroup D hD hAO rate hstrict hr a
  have hC : orderedIn D.interval n = positiveChamber n := by rw [hI]; rfl
  have hDensity : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) := by
    intro y hy t ht
    let x : ConditionedStrictStart D n := ⟨y,hC.symm ▸ hy⟩
    have h := hd x t ht
    change HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t y) at h
    rw [hC] at h
    apply h.congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Row n)))
      (measurableSet_positiveChamber n)] with z hz
    rw [hp,hψ]
    exact generalConditionedDensity_besq_eq_driftSpectralDensity hν₀ μ hμ t hy hz
  have hK : ∀ x : ConditionedStrictStart D n,
      (∀ᵐ p ∂K x, ∀ t, p t ∈ orderedIn D.interval n) ∧
      HasMarkovFiniteDimensionalLaws (K x) (fun t p => p t) (Measure.dirac x.val) Q.transitionFamily := by
    intro x
    have hs : ∀ᵐ p ∂K x, p 0 = x.val ∧ ∀ t, p t ∈ orderedIn D.interval n := by
      simpa only [K,besqConditionedTopRestartKernel] using
        conditionedSection3ContinuousPathKernel_ae_start_support D hD hAO rate hstrict hr a x
    have hm : HasMarkovLaw (K x) (fun t w => w t) Q := by
      dsimp only [K,besqConditionedTopRestartKernel,conditionedSection3ContinuousPathKernel]
      rw [Kernel.map_apply _ measurable_ensembleContinuousPath]
      exact hasMarkovLaw_map_observation ensembleContinuousPath measurable_ensembleContinuousPath
        (fun t w => w t) (fun t => ContinuousMap.measurable_eval t) (hQ x).1
    have hi : (K x).map (fun p => p 0) = Measure.dirac x.val := by
      rw [Measure.map_congr (hs.mono (fun _ h => h.1)), Measure.map_const, measure_univ, one_smul]
    exact ⟨hs.mono (fun _ h => h.2), hi ▸ section5_markovFDD_of_hasMarkovLaw hm⟩
  refine ⟨Q,hDensity,?_⟩
  exact exists_besq_originalOriginPathLaw_of_uniform_exit hν₀ μ hμ
    (orderedIn D.interval n) hC K Q hDensity hK
    (besqConditionedTopRestartKernel_uniform_exit D hD δ hδ μ hμ hI hp hψ a)

/-- A completely constructed zero-origin continuous top law for every real
BESQ dimension at least two and every strict nonnegative drift spectrum,
retaining the original conditioned restart kernel, full path tails and FDDs. -/
theorem exists_besq_originalOriginPathLaw {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ (D : DiffusionFamily) (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
      (hp : D.p = besqDensity (δ/2-1)) (hψ : D.eigenfunction = besselPhi (δ/2-1))
      (a : D.interval) (Q : MarkovSemigroup (Row n)),
      D.a = (fun x => 2*x) ∧ D.b = (fun _ => δ) ∧
      HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) ∧
      Nonempty (BesqOriginalOriginPathLaw (δ/2-1) μ (orderedIn D.interval n)
        (besqConditionedTopRestartKernel D hD δ hδ μ hμ hI hp hψ a) Q) := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  obtain ⟨a,haI⟩ := hD.1.1
  obtain ⟨Q,hQ,H⟩ := exists_conditioned_besq_originalOriginPathLaw D hD δ hδ μ hμ hI hp hψ ⟨a,haI⟩
  exact ⟨D,hD,hI,hp,hψ,⟨a,haI⟩,Q,ha,hb,hQ,H⟩

end MatrixBMDrift
