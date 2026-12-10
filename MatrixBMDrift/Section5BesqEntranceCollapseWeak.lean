module

public import MatrixBMDrift.Section5BesqEntranceCollapseLimit

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem besqEntranceFullDensity_nonneg {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t) (y : Row n) :
    0 ≤ besqEntranceFullDensity ν μ t y := by
  by_cases hy : y ∈ positiveChamber n
  · rw [besqEntranceFullDensity,indicator_of_mem hy]
    exact driftSpectralDensity_zero_nonneg_of_strict hν μ hμ t ht hy
  · simp [besqEntranceFullDensity,hy]

theorem wideBesqZeroEntranceMeasure_eq_fullDensity {n : ℕ} (ν : ℝ)
    (μ : ClosedChamber n) (t : Time) :
    wideBesqZeroEntranceMeasure ν μ t =
      volume.withDensity (fun y => ENNReal.ofReal (besqEntranceFullDensity ν μ t y)) := by
  rw [wideBesqZeroEntranceMeasure,densityOn,← withDensity_indicator (measurableSet_positiveChamber n)]
  congr 1
  funext y
  by_cases hy : y ∈ positiveChamber n <;> simp [besqEntranceFullDensity,hy]

theorem integral_wideBesqZeroEntranceMeasure_eq_rescaled {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t)
    (F : Row n → ℝ) :
    (∫ y, F y ∂wideBesqZeroEntranceMeasure ν μ t) =
      ∫ z, besqEntranceRescaledDensity ν μ t z * F ((t : ℝ) • z) := by
  have hf := integrable_besqEntranceFullDensity hν μ hμ ht
  rw [wideBesqZeroEntranceMeasure_eq_fullDensity,
    integral_withDensity_eq_integral_toReal_smul₀ hf.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (besqEntranceFullDensity_nonneg hν μ hμ ht _),smul_eq_mul]
  symm
  calc
    _ = (t : ℝ)^n * ∫ z, besqEntranceFullDensity ν μ t ((t : ℝ) • z) *
        F ((t : ℝ) • z) := by
      rw [← integral_const_mul]
      congr 1
      funext z
      dsimp [besqEntranceRescaledDensity]
      ring
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume
        (fun z => besqEntranceFullDensity ν μ t z * F z) (t : ℝ) (hR := t.coe_nonneg),
        Module.finrank_pi,Fintype.card_fin,smul_eq_mul,← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n (show (0 : ℝ) < t from ht).ne'),one_mul]

/-- Bounded continuous tests of the original entrance rows collapse to
point evaluation at zero, for every real BESQ index ν≥0. -/
theorem tendsto_integral_wideBesqZeroEntranceMeasure_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (F : BoundedContinuousFunction (Row n) ℝ) :
    Tendsto (fun t : Time => ∫ y, F y ∂wideBesqZeroEntranceMeasure ν μ t)
      (𝓝[>] 0) (𝓝 (F 0)) := by
  let g := besqEntranceCentralDensity (n := n) ν
  let f := besqEntranceRescaledDensity ν μ
  have hg := besqEntranceCentralDensity_integrable_nonneg_mass (n := n) hν
  have hcoe : Tendsto (fun t : Time => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_subtype_val.tendsto 0).mono_left nhdsWithin_le_nhds
  have hMeas (t : Time) : AEStronglyMeasurable (fun z : Row n => F ((t : ℝ) • z)) volume :=
    (show Continuous (fun z : Row n => F ((t : ℝ) • z)) by fun_prop).aestronglyMeasurable
  have hBound (t : Time) : ∀ᵐ z : Row n ∂volume, ‖F ((t : ℝ) • z)‖ ≤ ‖F‖ :=
    ae_of_all _ fun _ => F.norm_coe_le_norm _
  have hG : Tendsto (fun t : Time => ∫ z, g z * F ((t : ℝ) • z)) (𝓝[>] 0)
      (𝓝 (F 0)) := by
    have he : (∫ z, g z * F 0) = F 0 := by
      rw [integral_mul_const,hg.2.2,one_mul]
    rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => g z * ‖F‖)
      (Eventually.of_forall fun t => hg.1.1.mul (hMeas t))
      (Eventually.of_forall fun t => ae_of_all _ fun z => ?_) (hg.1.mul_const _)
      (ae_of_all _ fun z => ?_)
    · change ‖g z * F ((t : ℝ) • z)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hg.2.1 z)]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (hg.2.1 z)
    · have hz : Tendsto (fun t : Time => (t : ℝ) • z) (𝓝[>] 0) (𝓝 (0 : Row n)) := by
        simpa using hcoe.smul (tendsto_const_nhds (x := z))
      exact tendsto_const_nhds.mul ((F.continuous.tendsto 0).comp hz)
  have hDiff : Tendsto (fun t : Time => ∫ z, (f t z-g z) * F ((t : ℝ) • z))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hL := (tendsto_integral_besqEntranceRescaledDensity_sub hν μ hμ).mul_const ‖F‖
    simp only [zero_mul] at hL
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hL
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hf := (integral_besqEntranceRescaledDensity hν μ hμ ht).1
    calc
      _ ≤ ∫ z, ‖(f t z-g z) * F ((t : ℝ) • z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, |f t z-g z| * ‖F‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((hf.sub hg.1).abs.mul_const _)
        exact ae_of_all _ fun z => by
          change ‖(f t z-g z) * F ((t : ℝ) • z)‖ ≤ |f t z-g z| * ‖F‖
          rw [norm_mul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
      _ = _ := integral_mul_const _ _
  have hSum := hG.add hDiff
  simp only [add_zero] at hSum
  apply hSum.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [integral_wideBesqZeroEntranceMeasure_eq_rescaled hν μ hμ ht F]
  have hf := (integral_besqEntranceRescaledDensity hν μ hμ ht).1
  have hgi : Integrable (fun z => g z * F ((t : ℝ) • z)) := hg.1.mul_bdd (hMeas t) (hBound t)
  have hdi : Integrable (fun z => (f t z-g z) * F ((t : ℝ) • z)) := (hf.sub hg.1).mul_bdd (hMeas t) (hBound t)
  rw [← integral_add hgi hdi]
  congr 1
  funext z
  dsimp [f,g]
  ring

/-- A probability-valued version, extended at time zero by the point mass. -/
def wideBesqZeroEntranceProbability {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) : ProbabilityMeasure (Row n) :=
  if ht : 0 < t then ⟨wideBesqZeroEntranceMeasure ν μ t,
    isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ t ht⟩ else ⟨Measure.dirac 0,inferInstance⟩

/-- The exact zero entrance in Lemma 5.9 tends weakly to the coincident
zero row at time zero; no integer restriction on the BESQ index is used. -/
theorem tendsto_wideBesqZeroEntranceProbability_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    Tendsto (wideBesqZeroEntranceProbability hν μ hμ) (𝓝[>] 0)
      (𝓝 (⟨Measure.dirac (0 : Row n),inferInstance⟩ : ProbabilityMeasure (Row n))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  simp only [ProbabilityMeasure.coe_mk,integral_dirac]
  apply (tendsto_integral_wideBesqZeroEntranceMeasure_zero hν μ hμ F).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [wideBesqZeroEntranceProbability,dite_eq_left ht',ProbabilityMeasure.coe_mk]

end MatrixBMDrift
