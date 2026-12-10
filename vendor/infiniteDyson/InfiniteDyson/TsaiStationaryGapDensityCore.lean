module

public import InfiniteDyson.TsaiStationaryAverages
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! The fixed-time passage in Tsai, arXiv:1405.6692v3, Lemma 5.4,
first part (page 22). Nonnegative stationary decreasing observables retain
an almost-sure lower density because their orbit limits retain their means. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem stationaryGapDensity_orbit_mono (T : Ω → Ω)
    {f g : Ω → ℝ≥0∞} {ω : Ω} (hfg : ∀ i : ℕ, f (T^[i] ω) ≤ g (T^[i] ω))
    (k : ℕ) : nonnegativeOrbitAverage T f k ω ≤ nonnegativeOrbitAverage T g k ω := by
  unfold nonnegativeOrbitAverage birkhoffSum
  apply ENNReal.div_le_div_right
  exact Finset.sum_le_sum (fun i _ => hfg i)

/-- Tsai's stationary fixed-time density passage. The decreasing hypothesis
is needed only almost surely, and no ergodicity assumption is made. -/
theorem ae_stationary_antitone_orbit_lower_density
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (hanti : ∀ᵐ ω ∂μ, Antitone (fun n => g n ω))
    (hfin : (∫⁻ ω, g 0 ω ∂μ) ≠ ∞)
    {c : ℝ≥0∞}
    (hdensity : ∀ n, ∀ᵐ ω ∂μ,
      c ≤ liminf (fun k => nonnegativeOrbitAverage T (g n) k ω) atTop) :
    ∀ᵐ ω ∂μ, c ≤ liminf
      (fun k => nonnegativeOrbitAverage T (fun v => ⨅ n, g n v) k ω) atTop := by
  let G : Ω → ℝ≥0∞ := fun ω => ⨅ n, g n ω
  have hG : Measurable G := Measurable.iInf hg
  have hGfin : (∫⁻ ω, G ω ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono (fun ω => iInf_le _ 0))
  have hgnfin (n : ℕ) : (∫⁻ ω, g n ω ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfin
    apply lintegral_mono_ae
    filter_upwards [hanti] with ω hω
    exact hω (Nat.zero_le n)
  choose L hLm hLconv hLint using fun n =>
    exists_nonnegativeOrbitAverage_limit hT (hg n) (hgnfin n)
  obtain ⟨Llim, hLlimm, hLlimconv, hLlimint⟩ :=
    exists_nonnegativeOrbitAverage_limit hT hG hGfin
  have hconvs : ∀ᵐ ω ∂μ, ∀ n, Tendsto
      (fun k => nonnegativeOrbitAverage T (g n) k ω) atTop (𝓝 (L n ω)) :=
    ae_all_iff.mpr hLconv
  have horbitanti : ∀ᵐ ω ∂μ, ∀ i : ℕ, Antitone (fun n => g n (T^[i] ω)) :=
    ae_all_iff.mpr (fun i => (hT.iterate i).quasiMeasurePreserving.ae hanti)
  have hLanti : ∀ᵐ ω ∂μ, Antitone (fun n => L n ω) := by
    filter_upwards [hconvs, horbitanti] with ω hc ha
    intro n m hnm
    exact le_of_tendsto_of_tendsto' (hc m) (hc n) (fun k =>
      stationaryGapDensity_orbit_mono T (fun i => ha i hnm) k)
  have hLbelow : ∀ᵐ ω ∂μ, Llim ω ≤ ⨅ n, L n ω := by
    filter_upwards [hconvs, hLlimconv] with ω hc hlim
    apply le_iInf
    intro n
    exact le_of_tendsto_of_tendsto' hlim (hc n) (fun k =>
      stationaryGapDensity_orbit_mono T (fun i => iInf_le _ n) k)
  have hL0fin : (∫⁻ ω, L 0 ω ∂μ) ≠ ∞ := by rwa [hLint 0]
  have hInfint : (∫⁻ ω, ⨅ n, L n ω ∂μ) = ∫⁻ ω, Llim ω ∂μ := by
    rw [lintegral_iInf' (fun n => (hLm n).aemeasurable) hLanti hL0fin]
    simp_rw [hLint]
    rw [← lintegral_iInf' (fun n => (hg n).aemeasurable) hanti hfin]
    exact hLlimint.symm
  have hLlimfin : (∫⁻ ω, Llim ω ∂μ) ≠ ∞ := by rwa [hLlimint]
  have heq : Llim =ᵐ[μ] (fun ω => ⨅ n, L n ω) :=
    ae_eq_of_ae_le_of_lintegral_le hLbelow hLlimfin
      (Measurable.iInf hLm).aemeasurable hInfint.le
  have hden := ae_all_iff.mpr hdensity
  filter_upwards [hconvs, hLlimconv, heq, hden] with ω hc hlim he hd
  rw [hlim.liminf_eq, he]
  apply le_iInf
  intro n
  simpa only [(hc n).liminf_eq] using hd n

end InfiniteDyson
