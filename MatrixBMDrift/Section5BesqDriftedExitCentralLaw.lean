module

public import MatrixBMDrift.Section5BesqDriftedExitUniform
public import MatrixBMDrift.Section4AmbientReadout
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonClampMarkov
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonMarkov
public import Mathlib.Topology.MetricSpace.Polish

/-! Construct the genuine all-time central chamber reference directly from
the actual killed BESQ source's consistent Vandermonde horizon laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

private theorem exists_measurable_continuousPath_version {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure Ω) (X : Time → Ω → E)
    (hX : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (e : E) :
    ∃ V : Ω → C(Time,E), Measurable V ∧ ∀ᵐ ω ∂P, ∀ t, V ω t = X t ω := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let W (ω : Ω) (t : Time) := if ω ∈ N then e else X t ω
  have hW (ω : Ω) : Continuous (W ω) := by
    by_cases hh : ω ∈ N
    · simpa only [W,ite_eq_left hh] using (continuous_const : Continuous (fun _ : Time => e))
    · have hhC : Continuous (fun t => X t ω) := by
        by_contra hn
        exact hh (hN hn)
      simpa only [W,ite_eq_right hh] using hhC
  let V (ω : Ω) : C(Time,E) := ⟨W ω,hW ω⟩
  refine ⟨V,?_,?_⟩
  · apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact Measurable.ite hNm measurable_const (hX t)
  · have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_mem_eq] using hN0
    filter_upwards [hNae] with ω hω t
    exact ite_eq_right hω

/-- Canonical continuous clamped chamber paths for each actual central
Vandermonde horizon law. No completed filtration is needed. -/
theorem BesqKilledPathSource.exists_horizon_chamberPath {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n}
    (S : BesqKilledPathSource (Ω := Ω) n ν x) (T : Time) :
    ∃ V : Ω → C(Time,Chamber n), Measurable V ∧
      ∀ᵐ ω ∂S.horizonMeasure T, ∀ t, V ω t = liveCarrierPath x S.process (min t T : Time) ω := by
  let Z (t : Time) := liveCarrierPath x S.process (min t T : Time)
  have hm (t : Time) : Measurable (Z t) :=
    (S.adapted_live (min t T)).mono (S.history.le _) le_rfl
  have hc : ∀ᵐ ω ∂S.horizonMeasure T, Continuous (fun t => Z t ω) := by
    filter_upwards [S.horizonMeasure_continuous_live T] with ω hω
    have hrow : Continuous (fun u : Iic T => liveCarrierPath x S.process (min (u:Time) T : Time) ω) :=
      continuous_induced_rng.mpr hω
    let cap (t : Time) : Iic T := ⟨min t T,min_le_right _ _⟩
    have hcap : Continuous cap := (continuous_id.min continuous_const).subtype_mk _
    have he : (fun t => Z t ω) = (fun u : Iic T =>
        liveCarrierPath x S.process (min (u:Time) T : Time) ω) ∘ cap := by
      funext t
      simp only [Function.comp_apply,cap,Z,min_assoc,min_self]
    rw [he]
    exact hrow.comp hcap
  exact exists_measurable_continuousPath_version (S.horizonMeasure T) Z hm hc x

/-- A genuine continuous all-time central BESQ chamber law with exact
Vandermonde transitions and the original strict start. Its construction uses
only the supplied actual killed source, not a matrix model or a drifted law. -/
theorem BesqKilledPathSource.exists_central_chamber_law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (S : BesqKilledPathSource (Ω := Ω) n ν x) :
    ∃ P : Measure C(Time,Chamber n),
      HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν) ∧
      (∀ᵐ p ∂P, p 0 = x) := by
  letI : Nonempty (Chamber n) := ⟨x⟩
  letI : PolishSpace (Chamber n) := (isOpen_orderedIn isOpen_Ioi).polishSpace
  let upgraded := TopologicalSpace.upgradeIsCompletelyMetrizable (Chamber n)
  letI : MetricSpace (Chamber n) := upgraded.toMetricSpace
  letI : UniformSpace (Chamber n) := upgraded.toMetricSpace.toUniformSpace
  letI : CompleteSpace (Chamber n) := upgraded.toCompleteSpace
  let Q (j : ℕ) := S.horizonMeasure (j:Time)
  letI (j : ℕ) : IsProbabilityMeasure (Q j) := S.horizonMeasure_probability hν j
  choose V hV hVE using fun j : ℕ => S.exists_horizon_chamberPath (j:Time)
  let F (j : ℕ) (ω : Ω) := ContinuousPathHorizon.restrict j (V j ω)
  have hF (j : ℕ) : Measurable (F j) :=
    (ContinuousPathHorizon.measurable_restrict j).comp (hV j)
  let W (j : ℕ) (t : Time) := liveCarrierPath x S.process (min t (j:Time) : Time)
  have hW (j : ℕ) (t : Time) : StronglyMeasurable (W j t) :=
    ((S.adapted_live _).mono (S.history.le _) le_rfl).stronglyMeasurable
  let R := S.doobSemigroup hν
  let M (j : ℕ) := MarkovTransitionFamily.ofStoppedSemigroup R.kernel R.isMarkov R.zero R.add j
  have hFD (j : ℕ) : HasMarkovFiniteDimensionalLaws (Q j) (W j) (Measure.dirac x) (M j) :=
    S.horizonMeasure_finite_laws hν j
  have hMarkov (j : ℕ) : HasNaturalMarkovProperty (Q j) (W j) (hW j) (M j) :=
    hasNaturalMarkovProperty_of_markovFDD (Q j) (Measure.dirac x) (M j) (W j) (hW j) (hFD j)
  let law (j : ℕ) := (Q j).map (F j)
  letI (j : ℕ) : IsProbabilityMeasure (law j) := by
    dsimp [law]
    infer_instance
  have hLaw : ∀ m k (h : m ≤ k), (law k).map (ContinuousPathHorizon.truncate h) = law m := by
    intro m k hmk
    dsimp only [law]
    rw [Measure.map_map (ContinuousPathHorizon.measurable_truncate hmk) (hF k)]
    apply ContinuousPathHorizon.map_continuousSegment_eq_of_common_markov_through
      (Q k) (Q m) (m:Time)
      (ContinuousPathHorizon.truncate hmk ∘ F k) (F m)
      ((ContinuousPathHorizon.measurable_truncate hmk).comp (hF k)) (hF m)
      (W k) (hW k) (W m) (hW m) id measurable_id
    · intro t
      filter_upwards [hVE k] with ω hω
      change W k t.val ω = V k ω _
      exact (hω t.val).symm
    · intro t
      filter_upwards [hVE m] with ω hω
      exact (hω t.val).symm
    · exact (hFD k).initial.trans (hFD m).initial.symm
    · exact hMarkov k
    · exact hMarkov m
    · intro s t hst htm
      have htk : t ≤ (k:Time) := htm.trans (Nat.cast_le.mpr hmk)
      change R.kernel (min t (k:Time)-min s (k:Time)) = R.kernel (min t (m:Time)-min s (m:Time))
      rw [min_eq_left htk,min_eq_left (hst.trans htk),min_eq_left htm,min_eq_left (hst.trans htm)]
  obtain ⟨P,hProb,hPrefix⟩ := ContinuousPathHorizon.exists_measure_of_consistent_segments law hLaw
  letI := hProb
  have hRead (j : ℕ) (r : Time) (hr : r ≤ (j:Time)) :
      (fun ω => (F j ω) ⟨r,hr⟩) =ᵐ[Q j] W j r := by
    exact (hVE j).mono fun ω hω => hω r
  have hFull : HasNaturalMarkovProperty P (fun t p => p t)
      (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) R.transitionFamily := by
    apply ContinuousPathHorizon.hasNaturalMarkovProperty_of_horizon_laws P Q F hF hPrefix
      id measurable_id (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) W hW
      (fun j r hr => hRead j r hr) R.transitionFamily M
    · intro j s t hst ht
      change R.kernel (min t (j:Time)-min s (j:Time)) = R.kernel (t-s)
      rw [min_eq_left ht,min_eq_left (hst.trans ht)]
    · exact hMarkov
  refine ⟨P,hasMarkovLaw_of_naturalMarkov P (fun t p => p t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) R hFull,?_⟩
  have hi := congrArg (fun L : Measure (ContinuousPathHorizon.Segment (Chamber n) 0) =>
    L.map (fun p => p ⟨(0:Time),by simp⟩)) (hPrefix 0)
  rw [Measure.map_map (ContinuousMap.measurable_eval _) (ContinuousPathHorizon.measurable_restrict 0),
    Measure.map_map (ContinuousMap.measurable_eval _) (hF 0)] at hi
  have hInit : P.map (fun p => p 0) = Measure.dirac x := by
    change P.map (fun p => p 0) = (Q 0).map (fun ω => F 0 ω ⟨(0:Time),by simp⟩) at hi
    rw [hi,Measure.map_congr (hRead 0 0 (by simp))]
    exact (hFD 0).initial
  have hs : ∀ᵐ z ∂P.map (fun p => p 0), z = x := by
    rw [hInit]
    exact ae_eq_dirac id
  exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable hs

end MatrixBMDrift
