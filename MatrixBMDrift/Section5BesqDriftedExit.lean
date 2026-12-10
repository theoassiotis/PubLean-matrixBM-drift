module

public import MatrixBMDrift.Section5BesqDriftedExitCentralLaw

/-! Uniform upper exits for the original conditioned BESQ top restart kernel.
The central reference paths and every drift/central comparison are constructed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open PositiveTimePathLaw
namespace MatrixBMDrift

/-- Uniform short-time exits of the actual strict-start drifted spectral law.
No central source, central path law, gauge estimate, or path comparison premise
remains: all are supplied by the canonical scalar BESQ construction. -/
theorem exists_besqDrift_uniform_small_exit {n : ℕ} (hn : 0 < n)
    {ν ε δ : ℝ} (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
      ∀ (x : Chamber n) (D : Measure C(Time,Row n)) (Q : MarkovSemigroup (Row n)),
        ‖x.val‖ < r → HasInteriorDensity Q (driftSpectralDensity ν μ.val) →
        HasMarkovLaw D (fun t p => p t) Q →
        (∀ᵐ p ∂D, p 0 = x.val) →
        (∀ t, ∀ᵐ p ∂D, p t ∈ positiveChamber n) →
        D (elapsedExit (ContinuousMap.id (Row n)) 0 ε T) ≤ ENNReal.ofReal δ := by
  obtain ⟨R⟩ := BesqRestartReference.exists_reference n ν hν
  obtain ⟨r,hr,T,hT,hBound⟩ := exists_besqDrift_uniform_small_exit_of_central_laws
    (Ω := EnsemblePath n) hn hν μ hμ hε hδ
  refine ⟨r,hr,T,hT,?_⟩
  intro x D Q hx hQ hD hs hSupp
  let S := R.deterministicSource hν x
  obtain ⟨P,hP,hPs⟩ := S.exists_central_chamber_law hν
  exact hBound x S P D Q hx hP hPs hQ hD hs hSupp

private theorem elapsedExit_rank_zero_eq_empty {ε : ℝ} (hε : 0 < ε) (T : Time) :
    elapsedExit (ContinuousMap.id (Row 0)) 0 ε T = ∅ := by
  ext p
  constructor
  · rintro ⟨t,_,ht⟩
    have he : p t = (0 : Row 0) := Subsingleton.elim _ _
    change ε ≤ dist (p t) 0 at ht
    rw [he,dist_self] at ht
    exact (hε.not_ge ht).elim
  · exact False.elim

/-- The uniform maximum-norm restart exit premise of the original zero
attachment theorem, now proved for the actual conditioned Section-3 BESQ
kernel, including every real dimension δ≥2 and nonnegative strict drift. -/
theorem besqConditionedTopRestartKernel_uniform_exit {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ/2-1)) (hψ : D.eigenfunction = besselPhi (δ/2-1))
    (a : D.interval) :
    ∀ ε > 0, ∀ d : ℝ≥0∞, 0 < d →
      ∃ r : ℝ, 0 < r ∧ ∃ T : Time, 0 < T ∧
        ∀ x : ConditionedStrictStart D n, dist x.val 0 < r →
          besqConditionedTopRestartKernel D hD δ hδ μ hμ hI hp hψ a x
            (elapsedExit (ContinuousMap.id (Row n)) 0 ε T) ≤ d := by
  intro ε hε d hd
  by_cases hn : n = 0
  · subst n
    refine ⟨1,by norm_num,1,by norm_num,?_⟩
    intro x _
    rw [elapsedExit_rank_zero_eq_empty hε,measure_empty]
    exact zero_le
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hν : 0 ≤ δ/2-1 := by linarith
  obtain ⟨c,hc,hcd⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ d := by
    by_cases htop : d = ∞
    · exact ⟨1,by norm_num,htop ▸ le_top⟩
    · refine ⟨d.toReal,ENNReal.toReal_pos hd.ne' htop,?_⟩
      rw [ENNReal.ofReal_toReal htop]
  obtain ⟨r,hr,T,hT,hBound⟩ := exists_besqDrift_uniform_small_exit hnpos hν μ hμ hε hc
  let rate : Row n := fun i => μ.val i/2
  have hrates : ∀ i, 0 ≤ rate i := fun i => div_nonneg (μ.property.1 i) (by norm_num)
  have hstrict : StrictMono rate := hμ.div_const (by norm_num)
  have hAO := hD.asymptoticallyOrdered_of_besq hν hI hp hψ
  obtain ⟨Q,hQ,hdens⟩ := conditionedSection3PathKernel_common_semigroup D hD hAO rate hstrict hrates a
  have hC : orderedIn D.interval n = positiveChamber n := by rw [hI]; rfl
  have hDensity : HasInteriorDensity Q (driftSpectralDensity (δ/2-1) μ.val) := by
    intro y hy t ht
    let x : ConditionedStrictStart D n := ⟨y,hC.symm ▸ hy⟩
    have h := hdens x t ht
    change HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
      (generalConditionedDensity D.eigenfunction D.p rate t y) at h
    rw [hC] at h
    apply h.congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with z hz
    rw [hp,hψ]
    exact generalConditionedDensity_besq_eq_driftSpectralDensity hν μ hμ t hy hz
  refine ⟨r,hr,T,hT,?_⟩
  intro x hx
  let K := besqConditionedTopRestartKernel D hD δ hδ μ hμ hI hp hψ a x
  have hs : ∀ᵐ p ∂K, p 0 = x.val ∧ ∀ t, p t ∈ orderedIn D.interval n := by
    simpa only [K,besqConditionedTopRestartKernel] using
      conditionedSection3ContinuousPathKernel_ae_start_support D hD hAO rate hstrict hrates a x
  have hMarkov : HasMarkovLaw K (fun t p => p t) Q := by
    dsimp only [K,besqConditionedTopRestartKernel,conditionedSection3ContinuousPathKernel]
    rw [Kernel.map_apply _ measurable_ensembleContinuousPath]
    exact hasMarkovLaw_map_observation ensembleContinuousPath measurable_ensembleContinuousPath
      (fun t p => p t) (fun t => ContinuousMap.measurable_eval t) (hQ x).1
  apply (hBound ⟨x.val,hC ▸ x.property⟩ K Q (by simpa only [dist_zero_right] using hx)
    hDensity hMarkov (hs.mono fun _ h => h.1) ?_).trans hcd
  intro t
  exact hs.mono fun p hp => hC ▸ hp.2 t

/-- The actual conditioned BESQ top entrance attaches the coincident origin
continuously, with the original positive-time law recovered exactly and the
closed zero-entrance measures as every positive-time marginal. -/
theorem exists_conditioned_besq_top_attachZero {n : ℕ}
    (D : DiffusionFamily) (hD : D.IsAdmissible) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (hI : D.interval = Ioi 0)
    (hp : D.p = besqDensity (δ/2-1)) (hψ : D.eigenfunction = besselPhi (δ/2-1))
    (a : D.interval) :
    ∃ ν : Measure C(PositiveTime,Row n), IsProbabilityMeasure ν ∧
      ∃ F : C(PositiveTime,Row n) → C(Time,Row n), Measurable F ∧
        (∀ p, F p 0 = 0) ∧
        (∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t) ∧
        (ν.map F).map PositiveTimePathLaw.puncture = ν ∧
        IsProbabilityMeasure (ν.map F) ∧
        (∀ᵐ p ∂ν.map F, p 0 = 0 ∧ ∀ t : PositiveTime, p t.val ∈ positiveChamber n) ∧
        (∀ t : PositiveTime, (ν.map F).map (fun p => p t.val) =
          wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) := by
  exact exists_conditioned_besq_top_attachZero_of_uniform_exit D hD δ hδ μ hμ hI hp hψ a
    (besqConditionedTopRestartKernel_uniform_exit D hD δ hδ μ hμ hI hp hψ a)

/-- Continuous top-row BESQ entrance from the coincident origin for all real
dimensions δ≥2 and strict nonnegative drift spectra. The scalar admissible
family, strict-start paths, uniform exit estimate and zero attachment are all
constructed; no stochastic or analytic receiving premise remains. -/
theorem exists_besq_top_entrance_attachZero {n : ℕ}
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ ν : Measure C(PositiveTime,Row n), IsProbabilityMeasure ν ∧
      ∃ F : C(PositiveTime,Row n) → C(Time,Row n), Measurable F ∧
        (∀ p, F p 0 = 0) ∧
        (∀ᵐ p ∂ν, ∀ t : PositiveTime, F p t.val = p t) ∧
        (ν.map F).map PositiveTimePathLaw.puncture = ν ∧
        IsProbabilityMeasure (ν.map F) ∧
        (∀ᵐ p ∂ν.map F, p 0 = 0 ∧ ∀ t : PositiveTime, p t.val ∈ positiveChamber n) ∧
        (∀ t : PositiveTime, (ν.map F).map (fun p => p t.val) =
          wideBesqZeroEntranceMeasure (δ/2-1) μ t.val) := by
  obtain ⟨D,hI,_ha,_hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  obtain ⟨a,ha⟩ := hD.1.1
  exact exists_conditioned_besq_top_attachZero D hD δ hδ μ hμ hI hp hψ ⟨a,ha⟩

end MatrixBMDrift
