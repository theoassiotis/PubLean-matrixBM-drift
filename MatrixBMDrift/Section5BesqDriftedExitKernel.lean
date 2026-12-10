module

public import MatrixBMDrift.Section5BesqDriftedExitGauge
public import MatrixBMDrift.BesqVandermondeSupport
public import MatrixBMDrift.Section5BesqEntranceTopPathZero
public import InterlacingDiffusions.Kernel.ProcessDoobNormalization

/-! Exact strict-state drift/central change of kernel, with the positive
confluent gauge and its normalization derived from the actual drift semigroup. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The positive finite drift gauge on the actual strict state space. -/
def besqDriftGaugeWeight {n : ℕ} (ν : ℝ) (μ : Row n) (x : Chamber n) : ℝ≥0∞ :=
  ENNReal.ofReal (besqDriftGauge ν μ x.val)

theorem continuous_besqDriftGaugeWeight {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) : Continuous (besqDriftGaugeWeight ν μ) := by
  apply ENNReal.continuous_ofReal.comp
  exact (continuousOn_besqDriftGauge hν μ hμ).comp_continuous continuous_subtype_val
    (fun x => x.property.2.monotone)

theorem besqDriftGaugeWeight_pos_finite {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (x : Chamber n) :
    0 < besqDriftGaugeWeight ν μ.val x ∧ besqDriftGaugeWeight ν μ.val x < ∞ := by
  refine ⟨ENNReal.ofReal_pos.mpr ?_,ENNReal.ofReal_lt_top⟩
  exact besqDriftGauge_pos_closed hν μ.val hμ μ.property.1
    ⟨x.val,⟨fun i => (x.property.1 i).le,x.property.2.monotone⟩⟩

/-- Exponential discount in the literal drifted density. -/
def besqDriftDiscount {n : ℕ} (μ : Row n) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(∑ i, μ i) * (t:ℝ) / 2))

private def gaugeAmbient {n : ℕ} (ν : ℝ) (μ : Row n) (x : Row n) : ℝ := by
  classical
  exact if x ∈ closedChamber n then besqDriftGauge ν μ x else 0

private theorem measurable_gaugeAmbient {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (hμ : StrictMono μ) : Measurable (gaugeAmbient ν μ) := by
  classical
  change Measurable ((closedChamber n).piecewise (besqDriftGauge ν μ) (fun _ => 0))
  exact ((continuousOn_besqDriftGauge hν μ hμ).mono (fun _ hx => hx.2)).measurable_piecewise
    continuous_const.continuousOn (isClosed_closedChamber n).measurableSet

private theorem gaugeAmbient_nonneg {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (x : Row n) :
    0 ≤ gaugeAmbient ν μ.val x := by
  classical
  dsimp [gaugeAmbient]
  split_ifs with hx
  · exact (besqDriftGauge_pos_closed hν μ.val hμ μ.property.1 ⟨x,hx⟩).le
  · exact le_rfl

private theorem gaugeAmbient_chamber {n : ℕ} (ν : ℝ) (μ : Row n) (x : Chamber n) :
    gaugeAmbient ν μ x.val = besqDriftGauge ν μ x.val := by
  classical
  exact ite_eq_left (show x.val ∈ closedChamber n from
    ⟨fun i => (x.property.1 i).le,x.property.2.monotone⟩)

/-- The exact gauge weighting of the conservative central transition. -/
def besqDriftWeightedKernel {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : Row n) (t : Time) (ht : 0 < t) : Kernel (Chamber n) (Chamber n) := by
  letI := isMarkovKernel_besqVandermondeKernel n hν t ht
  exact weightedKernel (besqVandermondeKernel n ν t) (besqDriftDiscount μ t)
    (besqDriftGaugeWeight ν μ) (besqDriftGaugeWeight ν μ)

/-- The actual drifted strict-state transition equals the central transition
weighted by its exact finite positive gauge ratio. The reference central kernel
is the proved BESQ Vandermonde transform, not an assumed path law. -/
theorem besqDrift_kernel_eq_weighted_central {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (t : Time) (ht : 0 < t) (x : Chamber n) :
    Q.kernel t x.val =
      (besqDriftWeightedKernel hν μ.val t ht x).map
          (Subtype.val : Chamber n → Row n) := by
  letI := isMarkovKernel_besqVandermondeKernel n hν t ht
  change Q.kernel t x.val = ((weightedKernel (besqVandermondeKernel n ν t)
    (besqDriftDiscount μ.val t) (besqDriftGaugeWeight ν μ.val)
      (besqDriftGaugeWeight ν μ.val)) x).map Subtype.val
  let g : Row n → ℝ := fun y =>
    Real.exp (-(∑ i, μ.val i) * (t:ℝ) / 2) * gaugeAmbient ν μ.val y /
      besqDriftGauge ν μ.val x.val
  have hg : Measurable g :=
    (measurable_const.mul (measurable_gaugeAmbient hν μ.val hμ)).div_const _
  have hxP : 0 < besqDriftGauge ν μ.val x.val :=
    (ENNReal.ofReal_pos.mp (besqDriftGaugeWeight_pos_finite hν μ hμ x).1)
  have hgP : ∀ y, 0 ≤ g y := fun y => div_nonneg
    (mul_nonneg (Real.exp_pos _).le (gaugeAmbient_nonneg hν μ hμ y)) hxP.le
  have hW : (weightedKernel (besqVandermondeKernel n ν t) (besqDriftDiscount μ.val t)
      (besqDriftGaugeWeight ν μ.val) (besqDriftGaugeWeight ν μ.val)) x =
      (besqVandermondeKernel n ν t x).withDensity (fun y => ENNReal.ofReal (g y.val)) := by
    rw [weightedKernel, Kernel.withDensity_apply _
      (measurable_weight (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable
        (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable _)]
    apply withDensity_congr_ae
    apply ae_of_all
    intro y
    dsimp [besqDriftDiscount,besqDriftGaugeWeight,g]
    rw [gaugeAmbient_chamber,
      ENNReal.ofReal_div_of_pos hxP,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hW,map_withDensity_comp (besqVandermondeKernel n ν t x)
    Subtype.val measurable_subtype_coe (fun y => ENNReal.ofReal (g y)) hg.ennreal_ofReal]
  have hd := (besqVandermondeKernel_map_hasDensityOn hν t ht x).withDensity_mul hg hgP
  have he : (fun y => centralSpectralDensity ν t x.val y * g y) =ᵐ[
      volume.restrict (positiveChamber n)] driftSpectralDensity ν μ.val t x.val := by
    filter_upwards [ae_restrict_mem (measurableSet_positiveChamber n)] with y hy
    simp only [g,driftSpectralDensity,besqDriftGauge]
    rw [show gaugeAmbient ν μ.val y = besqDriftGauge ν μ.val y from
      gaugeAmbient_chamber ν μ.val ⟨y,hy⟩]
    unfold besqDriftGauge
    ring
  exact (hQ x.val x.property t ht).2.2.trans (hd.congr_ae he).2.2.symm

/-- The exact gauge-weighted central kernel is conservative because it is
identified with the actual Section-3 drifted transition. -/
theorem isMarkovKernel_besqDriftWeightedKernel {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (t : Time) (ht : 0 < t) :
    IsMarkovKernel (besqDriftWeightedKernel hν μ.val t ht) := by
  constructor
  intro x
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
  rw [← besqDrift_kernel_eq_weighted_central hν μ hμ Q hQ t ht x]
  letI := Q.isMarkov t
  infer_instance

/-- Exact discounted gauge eigenintegral under the canonical central kernel;
normalization is a conclusion of the drifted transition identification. -/
theorem besqDriftGauge_eigen_central {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (t : Time) (ht : 0 < t) (x : Chamber n) :
    besqDriftDiscount μ.val t *
      (∫⁻ y, besqDriftGaugeWeight ν μ.val y ∂besqVandermondeKernel n ν t x) =
        besqDriftGaugeWeight ν μ.val x := by
  letI := isMarkovKernel_besqVandermondeKernel n hν t ht
  letI := isMarkovKernel_besqDriftWeightedKernel hν μ hμ Q hQ t ht
  have hm : besqDriftWeightedKernel hν μ.val t ht x univ = 1 := measure_univ
  change weightedKernel (besqVandermondeKernel n ν t) (besqDriftDiscount μ.val t)
    (besqDriftGaugeWeight ν μ.val) (besqDriftGaugeWeight ν μ.val) x univ = 1 at hm
  rw [weightedKernel_apply_univ _ _ (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable
    (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable] at hm
  exact (ENNReal.div_eq_one_iff (besqDriftGaugeWeight_pos_finite hν μ hμ x).1.ne'
    (besqDriftGaugeWeight_pos_finite hν μ hμ x).2.ne).mp hm

@[simp] theorem besqDriftDiscount_zero {n : ℕ} (μ : Row n) :
    besqDriftDiscount μ 0 = 1 := by simp [besqDriftDiscount]

theorem besqDriftDiscount_add {n : ℕ} (μ : Row n) (s t : Time) :
    besqDriftDiscount μ (s+t) = besqDriftDiscount μ s * besqDriftDiscount μ t := by
  simp only [besqDriftDiscount,NNReal.coe_add]
  rw [show -(∑ i, μ i) * ((s:ℝ)+(t:ℝ)) / 2 =
    -(∑ i, μ i) * (s:ℝ) / 2 + -(∑ i, μ i) * (t:ℝ) / 2 by ring,
    Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Every actual killed BESQ source's central semigroup satisfies the full
all-time eigeninterface for the exact drift gauge and discount. -/
theorem besqDriftGaugeEigenData {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν : ℝ}
    {x : Chamber n} (hν : 0 ≤ ν) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (Q : MarkovSemigroup (Row n)) (hQ : HasInteriorDensity Q (driftSpectralDensity ν μ.val))
    (S : BesqKilledPathSource (Ω := Ω) n ν x) :
    ProcessDoobEigenData (S.doobSemigroup hν).transitionFamily
      (besqDriftGaugeWeight ν μ.val) (besqDriftDiscount μ.val) where
  measurable_h := (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable
  finite_h _ := ENNReal.ofReal_ne_top
  positive_r _ := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  finite_r _ := ENNReal.ofReal_ne_top
  zero_r := besqDriftDiscount_zero _
  add_r := besqDriftDiscount_add _
  eigen s t _ z := by
    change besqDriftDiscount μ.val (t-s) *
      (∫⁻ y, besqDriftGaugeWeight ν μ.val y ∂(S.doobSemigroup hν).kernel (t-s) z) = _
    by_cases he : t-s = 0
    · rw [he,(S.doobSemigroup hν).zero,Kernel.id_apply,besqDriftDiscount_zero,one_mul,
        lintegral_dirac' _ (continuous_besqDriftGaugeWeight hν μ.val hμ).measurable]
    · have ht : 0 < t-s := lt_of_le_of_ne bot_le (Ne.symm he)
      rw [S.doobSemigroup_kernel_pos hν (t-s) ht]
      exact besqDriftGauge_eigen_central hν μ hμ Q hQ (t-s) ht z

/-- The actual strict-start Section-3 construction supplies the drifted
semigroup needed for normalization at every real BESQ index. -/
theorem exists_besqDrift_semigroup_density {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    ∃ Q : MarkovSemigroup (Row n), HasInteriorDensity Q (driftSpectralDensity ν μ.val) := by
  obtain ⟨Q,hQ,_⟩ := exists_besq_positive_time_top_entrance (2*(ν+1)) (by linarith) μ hμ
  have he : 2*(ν+1)/2-1 = ν := by ring
  rw [he] at hQ
  exact ⟨Q,hQ⟩

/-- No drifted semigroup, gauge eigenrelation, or Doob normalization premise
is needed by a central-source receiver: each is discharged by the actual
strict-start construction and the exact density comparison. -/
theorem besqDriftGaugeEigenData_of_source {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {ν : ℝ} {x : Chamber n} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (S : BesqKilledPathSource (Ω := Ω) n ν x) :
    ProcessDoobEigenData (S.doobSemigroup hν).transitionFamily
      (besqDriftGaugeWeight ν μ.val) (besqDriftDiscount μ.val) := by
  obtain ⟨Q,hQ⟩ := exists_besqDrift_semigroup_density hν μ hμ
  exact besqDriftGaugeEigenData hν μ hμ Q hQ S

end MatrixBMDrift
