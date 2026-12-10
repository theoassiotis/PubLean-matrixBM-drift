module

public import MatrixBMDrift.Section5BesqDriftedExitKernel

/-! Normalized finite-horizon drift-gauge tilts of actual central BESQ laws,
with one local comparison constant uniform in every strict starting row. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The exact finite-horizon terminal/initial gauge ratio on continuous
central chamber paths. -/
def besqDriftHorizonMeasure {n : ℕ} (P : Measure C(Time,Chamber n))
    (ν : ℝ) (μ : Row n) (T : Time) : Measure C(Time,Chamber n) :=
  processDoobMeasure P (fun t p => p t) (besqDriftGaugeWeight ν μ)
    (besqDriftDiscount μ) T

/-- The genuine central Markov law and proved gauge eigenintegral normalize
the terminal tilt at every finite horizon and give full natural-past consistency.
The measure here is the explicit terminal tilt; no infinite-horizon RN derivative
or identification with the conditioned drifted path law is assumed. -/
theorem besqDriftHorizon_probability_and_consistency {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x)
    (P : Measure C(Time,Chamber n))
    (hP : HasMarkovLaw P (fun t p => p t) (S.doobSemigroup hν)) :
    (∀ T, IsProbabilityMeasure (besqDriftHorizonMeasure P ν μ.val T)) ∧
      ∀ s t, s ≤ t → ∀ A : Set C(Time,Chamber n),
        MeasurableSet[Filtration.natural (fun t (p : C(Time,Chamber n)) => p t)
          (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable) s] A →
        besqDriftHorizonMeasure P ν μ.val t A = besqDriftHorizonMeasure P ν μ.val s A := by
  letI := hP.1
  let init := P.map (fun p => p 0)
  have hinit : ∀ᵐ a ∂init, besqDriftGaugeWeight ν μ.val a ≠ 0 :=
    ae_of_all _ (fun a => (besqDriftGaugeWeight_pos_finite hν μ hμ a).1.ne')
  have h := processDoob_probability_and_consistency P init
    (S.doobSemigroup hν).transitionFamily (fun t p => p t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
    (section5_markovFDD_of_hasMarkovLaw hP) (besqDriftGaugeWeight ν μ.val)
    (besqDriftDiscount μ.val) (besqDriftGaugeEigenData_of_source hν μ hμ S) hinit
  exact ⟨h.2.1,h.2.2⟩

/-- The exact discount is at most one for nonnegative drift spectra. -/
theorem besqDriftDiscount_le_one {n : ℕ} (μ : ClosedChamber n) (T : Time) :
    besqDriftDiscount μ.val T ≤ 1 := by
  rw [besqDriftDiscount,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => μ.property.1 i)) T.property) (by norm_num)

/-- One finite constant controls the terminal RN ratio whenever the terminal
row lies in a fixed bounded closed chamber. The constant is uniform in the
horizon and in the initial strict row, including starts approaching collisions. -/
theorem exists_besqDriftDensity_local_bound {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (T : Time) (p : C(Time,Chamber n)),
      ‖(p T).val‖ ≤ R →
        processDoobDensity (fun t p => p t) (besqDriftGaugeWeight ν μ.val)
          (besqDriftDiscount μ.val) T p ≤ C := by
  let c := ∏ i : Fin n, CompactHaarSchur.besselCoefficient ν i.val
  have hc : 0 < c := Finset.prod_pos fun i _ => besselSeries_coefficient_pos ν hν i.val
  obtain ⟨B,hB,hupper⟩ := exists_besqDriftGauge_upper hν μ.val hμ R
  refine ⟨ENNReal.ofReal B / ENNReal.ofReal c,
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hc).ne',?_⟩
  intro T p hp
  have hterm : besqDriftGaugeWeight ν μ.val (p T) ≤ ENNReal.ofReal B := by
    apply ENNReal.ofReal_le_ofReal
    exact hupper ⟨(p T).val,⟨fun i => ((p T).property.1 i).le,
      (p T).property.2.monotone⟩⟩ hp
  have hstart : ENNReal.ofReal c ≤ besqDriftGaugeWeight ν μ.val (p 0) := by
    apply ENNReal.ofReal_le_ofReal
    exact besqDriftGauge_lower_closed hν μ.val hμ μ.property.1
      ⟨(p 0).val,⟨fun i => ((p 0).property.1 i).le,(p 0).property.2.monotone⟩⟩
  unfold processDoobDensity
  apply ENNReal.div_le_div ?_ hstart
  exact (mul_le_mul_of_nonneg_right (besqDriftDiscount_le_one μ T) (show 0 ≤ besqDriftGaugeWeight ν μ.val (p T) from zero_le)).trans (by simpa using hterm)

/-- Every measurable event restricted by the terminal bounded-state condition
has a uniform local comparison under the explicit finite-horizon tilt. -/
theorem exists_besqDriftHorizon_local_comparison {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (P : Measure C(Time,Chamber n)) (T : Time)
      (A : Set C(Time,Chamber n)), MeasurableSet A →
      (∀ p ∈ A, ‖(p T).val‖ ≤ R) → besqDriftHorizonMeasure P ν μ.val T A ≤ C * P A := by
  obtain ⟨C,hC,hbound⟩ := exists_besqDriftDensity_local_bound hν μ hμ R
  refine ⟨C,hC,?_⟩
  intro P T A hA hAR
  rw [besqDriftHorizonMeasure,processDoobMeasure,withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ _p in A, C ∂P := lintegral_mono_ae
      ((ae_restrict_mem hA).mono fun p hp => hbound T p (hAR p hp))
    _ = C * P A := by rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]

end MatrixBMDrift
