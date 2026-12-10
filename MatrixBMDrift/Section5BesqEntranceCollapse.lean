module

public import MatrixBMDrift.Section5BesqEntranceCollapseGibbs

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The probability-valued zero-entrance extension is weakly continuous
at its singular starting time. -/
theorem continuousAt_wideBesqZeroEntranceProbability_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ContinuousAt (wideBesqZeroEntranceProbability hν μ hμ) 0 := by
  have h : ContinuousWithinAt (wideBesqZeroEntranceProbability hν μ hμ) (Ioi 0) 0 := by
    simpa [ContinuousWithinAt,wideBesqZeroEntranceProbability]
      using tendsto_wideBesqZeroEntranceProbability_zero hν μ hμ
  have hc := continuousWithinAt_Ioi_iff_Ici.mp h
  have he : Ici (0 : Time) = univ := by ext t; simp
  rw [he,continuousWithinAt_univ] at hc
  exact hc

/-- The positive-time Gibbs extension is likewise weakly continuous
at the zero half-array. -/
theorem continuousAt_besqZeroEntranceGibbsProbability_zero {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ContinuousAt (besqZeroEntranceGibbsProbability hn δ hδ μ hμ) 0 := by
  have h : ContinuousWithinAt (besqZeroEntranceGibbsProbability hn δ hδ μ hμ) (Ioi 0) 0 := by
    simpa [ContinuousWithinAt,besqZeroEntranceGibbsProbability]
      using tendsto_besqZeroEntranceGibbsProbability_zero hn δ hδ μ hμ
  have hc := continuousWithinAt_Ioi_iff_Ici.mp h
  have he : Ici (0 : Time) = univ := by ext t; simp
  rw [he,continuousWithinAt_univ] at hc
  exact hc

/-- Weak collapse at zero gives quantitative concentration in every
fixed norm ball; the closed tail is a continuity set of the point mass. -/
theorem tendsto_measure_norm_ge_zero_of_tendsto_dirac_zero
    {E ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {μs : ι → ProbabilityMeasure E}
    (hμ : Tendsto μs l (𝓝 (⟨Measure.dirac (0 : E),inferInstance⟩ : ProbabilityMeasure E)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (μs i : Measure E) {z | ε ≤ ‖z‖}) l (𝓝 0) := by
  have hClosed : IsClosed {z : E | ε ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hNot : (0 : E) ∉ {z : E | ε ≤ ‖z‖} := by simpa using hε.not_ge
  have hNotF : (0 : E) ∉ frontier {z : E | ε ≤ ‖z‖} :=
    fun hz => hNot (hClosed.frontier_subset hz)
  have hNull : (Measure.dirac (0 : E)) (frontier {z : E | ε ≤ ‖z‖}) = 0 := by
    simp [hNotF]
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hNull
  simpa [hNot] using hh

/-- The actual confluent BESQ entrance measures concentrate at the
coincident origin as t↓0. -/
theorem tendsto_wideBesqZeroEntranceMeasure_norm_ge_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : Time => wideBesqZeroEntranceMeasure ν μ t {z | ε ≤ ‖z‖})
      (𝓝[>] 0) (𝓝 0) := by
  apply (tendsto_measure_norm_ge_zero_of_tendsto_dirac_zero
    (tendsto_wideBesqZeroEntranceProbability_zero hν μ hμ) hε).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [wideBesqZeroEntranceProbability,dite_eq_left ht',ProbabilityMeasure.coe_mk]

/-- The actual positive-time Gibbs laws concentrate at the zero array. -/
theorem tendsto_besqZeroEntranceGibbs_norm_ge_zero {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : Time => besqZeroEntranceGibbs hn δ μ t {z | ε ≤ ‖z‖})
      (𝓝[>] 0) (𝓝 0) := by
  apply (tendsto_measure_norm_ge_zero_of_tendsto_dirac_zero
    (tendsto_besqZeroEntranceGibbsProbability_zero hn δ hδ μ hμ) hε).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [besqZeroEntranceGibbsProbability,dite_eq_left ht',ProbabilityMeasure.coe_mk]

end MatrixBMDrift
