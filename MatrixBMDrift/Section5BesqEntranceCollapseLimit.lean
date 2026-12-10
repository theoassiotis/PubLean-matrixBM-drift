module

public import MatrixBMDrift.Section5BesqEntranceCollapseScaling
public import MatrixBMDrift.Section5DensityLimit
public import MatrixBMDrift.UnitaryBesselConfluenceDouble

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open MatrixBMDrift.CompactHaarSchur
namespace MatrixBMDrift

/-- The fixed central reference density for the dilated entrance rows. -/
def besqEntranceCentralDensity {n : ℕ} (ν : ℝ) : Row n → ℝ :=
  (positiveChamber n).indicator (centralSpectralDensity ν 1 0)

theorem tendsto_besqEntranceRescaledDensity {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (y : Row n) :
    Tendsto (fun t : Time => besqEntranceRescaledDensity ν μ t y)
      (𝓝[>] 0) (𝓝 (besqEntranceCentralDensity ν y)) := by
  have ht : ∀ᶠ t : Time in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hcoe : Tendsto (fun t : Time => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_subtype_val.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmul : Tendsto (fun t : Time => (t : ℝ) • y) (𝓝[>] 0) (𝓝 (0 : Row n)) := by
    simpa using hcoe.smul (tendsto_const_nhds (x := y))
  by_cases hy : y ∈ positiveChamber n
  · have hB := (tendsto_doubleAlternant_besselSeries_right_of_strict hν μ.val
      (0 : Row n) hμ.injective).comp (tendsto_nhdsWithin_iff.mpr
        ⟨hsmul,ht.mono fun t h => ((positiveChamber_smul_iff (show (0 : ℝ) < t from h) y).mpr hy).2⟩)
    have hB0 : doubleAlternant (fun a z => besselSeries ν (a*z)) μ.val (0 : Row n) ≠ 0 := by
      rw [doubleAlternant_besselSeries_zero_right hν]
      exact (Finset.prod_pos fun i _ => doubleBesselZeroCoefficient_pos hν i.val).ne'
    have hExp : Tendsto (fun t : Time => Real.exp (-(∑ i, μ.val i) * (t : ℝ) / 2))
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def,mul_zero,zero_div,Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp
        ((hcoe.const_mul (-(∑ i, μ.val i))).div_const 2)
    have hh := (hExp.mul (hB.div_const (doubleAlternant (fun a z => besselSeries ν (a*z)) μ.val (0 : Row n)))).mul_const (centralSpectralDensity ν 1 0 y)
    simp only [div_self hB0,one_mul] at hh
    simp only [besqEntranceCentralDensity,indicator_of_mem hy]
    apply hh.congr'
    filter_upwards [ht] with t ht
    dsimp only [besqEntranceRescaledDensity,besqEntranceFullDensity]
    rw [indicator_of_mem ((positiveChamber_smul_iff (show (0 : ℝ) < t from ht) y).mpr hy),
      driftSpectralDensity]
    have he := centralSpectralDensity_zero_dilation hν ht hy
    simp only [Function.comp_def]
    rw [← he]
    ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [ht] with t ht
    dsimp [besqEntranceRescaledDensity,besqEntranceFullDensity,besqEntranceCentralDensity]
    simp only [indicator_of_notMem hy,indicator_of_notMem
      (fun h => hy ((positiveChamber_smul_iff (show (0 : ℝ) < t from ht) y).mp h)),mul_zero]

theorem besqEntranceCentralDensity_integrable_nonneg_mass {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) :
    Integrable (besqEntranceCentralDensity (n := n) ν) ∧
      (∀ y, 0 ≤ besqEntranceCentralDensity (n := n) ν y) ∧
      (∫ y, besqEntranceCentralDensity (n := n) ν y) = 1 := by
  refine ⟨(integrable_indicator_iff (measurableSet_positiveChamber n)).mpr
    (integrableOn_centralSpectralDensity_zero hν 1 zero_lt_one),?_,?_⟩
  · intro y
    by_cases hy : y ∈ positiveChamber n
    · rw [besqEntranceCentralDensity,indicator_of_mem hy,
        centralSpectralDensity_zero_eq_gammaVandermonde hν 1 zero_lt_one hy]
      apply div_nonneg
      · unfold gammaVandermondeWeight
        exact mul_nonneg (Finset.prod_nonneg fun j _ => gammaPDFReal_nonneg (by linarith) (by positivity) _) (sq_nonneg _)
      · exact (gammaVandermondeNormalizer_pos (by linarith : 0 < ν+1) (by positivity) n).le
    · simp [besqEntranceCentralDensity,hy]
  · rw [besqEntranceCentralDensity,integral_indicator (measurableSet_positiveChamber n),
      integral_centralSpectralDensity_zero_eq_one hν 1 zero_lt_one]

theorem besqEntranceRescaledDensity_nonneg {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) {t : Time} (ht : 0 < t) (y : Row n) :
    0 ≤ besqEntranceRescaledDensity ν μ t y := by
  apply mul_nonneg (pow_nonneg t.coe_nonneg n)
  by_cases hy : (t : ℝ) • y ∈ positiveChamber n
  · rw [besqEntranceFullDensity,indicator_of_mem hy]
    exact driftSpectralDensity_zero_nonneg_of_strict hν μ hμ t ht hy
  · simp [besqEntranceFullDensity,hy]

/-- All real BESQ indices ν≥0 have the same central small-time rescaling,
in the strong L¹ sense needed to control bounded tests. -/
theorem tendsto_integral_besqEntranceRescaledDensity_sub {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    Tendsto (fun t : Time => ∫ y, |besqEntranceRescaledDensity ν μ t y -
      besqEntranceCentralDensity ν y|) (𝓝[>] 0) (𝓝 0) := by
  have hg := besqEntranceCentralDensity_integrable_nonneg_mass (n := n) hν
  apply tendsto_integral_abs_sub_of_density_limit volume _ hg.1
    (ae_of_all _ hg.2.1) hg.2.2 (ae_of_all _ (tendsto_besqEntranceRescaledDensity hν μ hμ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hf := integral_besqEntranceRescaledDensity hν μ hμ ht
  exact ⟨hf.1,ae_of_all _ (besqEntranceRescaledDensity_nonneg hν μ hμ ht),hf.2⟩

end MatrixBMDrift
