module

public import InfiniteDyson.DenseWegnerResolvent
public import Mathlib.MeasureTheory.Integral.Prod

/-! The independent-probe probability bridge in APS-S-S v4 §§3–4.
The one-vector tail, probe projection probability, and probe first
moment are displayed as precise inputs. No GUE or Dyson law is assumed
through a definition or discharged by this abstract bridge. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace InfiniteDyson

/-- Independent probing converts an exact one-vector inverse tail into
a spectral-hit bound. The dimension factors are `sqrt N` in the tail
and `sqrt N` in the probe first moment, hence exactly `N`. -/
theorem spectral_hit_probability_of_probe_and_vector_tail
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {γ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {hit : Set Ω} (hHit : MeasurableSet hit) {R : Ω → E → E}
    (hR : Measurable (fun p : Ω × E => R p.1 p.2))
    {p C N δ : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hN : 0 ≤ N) (hδ : 0 < δ)
    (hDetect : ∀ᵐ ω ∂μ, ω ∈ hit → ENNReal.ofReal p ≤ γ {g : E | δ⁻¹ ≤ ‖R ω g‖})
    (hTail : ∀ g : E, μ {ω : Ω | δ⁻¹ ≤ ‖R ω g‖} ≤
      ENNReal.ofReal (C * Real.sqrt N * δ * ‖g‖))
    (hInt : Integrable (fun g : E => ‖g‖) γ)
    (hMoment : (∫ g : E, ‖g‖ ∂γ) ≤ Real.sqrt N) :
    μ.real hit ≤ C * N * δ / p := by
  let tail : Set (Ω × E) := {z | δ⁻¹ ≤ ‖R z.1 z.2‖}
  have hMeas : MeasurableSet tail := measurableSet_le measurable_const hR.norm
  have hLower : ENNReal.ofReal p * μ hit ≤
      ∫⁻ ω, γ {g : E | δ⁻¹ ≤ ‖R ω g‖} ∂μ := by
    calc
      _ = ∫⁻ ω, hit.indicator (fun _ : Ω => ENNReal.ofReal p) ω ∂μ := by
        rw [lintegral_indicator hHit, lintegral_const]
        simp only [Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [hDetect] with ω hω
        by_cases hh : ω ∈ hit
        · rw [indicator_of_mem hh]
          exact hω hh
        · rw [indicator_of_notMem hh]
          exact bot_le)
  have hSwap : (∫⁻ ω, γ {g : E | δ⁻¹ ≤ ‖R ω g‖} ∂μ) =
      ∫⁻ g, μ {ω : Ω | δ⁻¹ ≤ ‖R ω g‖} ∂γ := by
    simpa only [tail, Set.preimage_ofPred_eq] using (Measure.prod_apply hMeas).symm.trans (Measure.prod_apply_symm hMeas)
  have hNorm : (∫⁻ g : E, ENNReal.ofReal ‖g‖ ∂γ) = ENNReal.ofReal (∫ g : E, ‖g‖ ∂γ) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall norm_nonneg)).symm
  have hUpper : (∫⁻ g, μ {ω : Ω | δ⁻¹ ≤ ‖R ω g‖} ∂γ) ≤ ENNReal.ofReal (C * N * δ) := by
    calc
      _ ≤ ∫⁻ g : E, ENNReal.ofReal (C * Real.sqrt N * δ * ‖g‖) ∂γ := lintegral_mono hTail
      _ = ENNReal.ofReal (C * Real.sqrt N * δ) * ENNReal.ofReal (∫ g : E, ‖g‖ ∂γ) := by
        simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.sqrt N * δ)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hNorm]
      _ ≤ ENNReal.ofReal (C * Real.sqrt N * δ) * ENNReal.ofReal (Real.sqrt N) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hMoment)
      _ = ENNReal.ofReal (C * N * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * Real.sqrt N * δ)]
        congr 1
        calc
          _ = C * δ * (Real.sqrt N) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hN]; ring
  have hBound := hLower.trans (hSwap ▸ hUpper)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C * N * δ), ← measureReal_def] at hReal
  exact (le_div_iff₀ hp).mpr (by nlinarith [hReal])


/-- The APS threshold range `τ ≥ 1` implies the all-threshold input used
by the probe argument. The source vector is required nonzero: a closed
`≥` tail at the zero vector would otherwise be the whole probability
space. The complementary threshold range uses only probability ≤ 1. -/
theorem inverse_tail_all_thresholds_of_source
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (R : Ω → E → E)
    (hZero : ∀ ω, R ω 0 = 0) {C N δ : ℝ}
    (hC : 1 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (hSource : ∀ g : E, g ≠ 0 → ∀ τ : ℝ, 1 ≤ τ →
      μ {ω | τ * Real.sqrt N * ‖g‖ ≤ ‖R ω g‖} ≤ ENNReal.ofReal (C / τ)) :
    ∀ g : E, μ {ω | δ⁻¹ ≤ ‖R ω g‖} ≤
      ENNReal.ofReal (C * Real.sqrt N * δ * ‖g‖) := by
  intro g
  by_cases hg : g = 0
  · subst g
    have he : {ω | δ⁻¹ ≤ ‖R ω 0‖} = ∅ := by
      ext ω
      simp [hZero, not_le.mpr (inv_pos.mpr hδ)]
    rw [he, measure_empty]
    exact bot_le
  have hnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  let τ := δ⁻¹ / (Real.sqrt N * ‖g‖)
  have hτ : 0 < τ := div_pos (inv_pos.mpr hδ) (mul_pos hsqrt hnorm)
  have hscale : τ * Real.sqrt N * ‖g‖ = δ⁻¹ := by
    dsimp [τ]
    field_simp
  by_cases ht : 1 ≤ τ
  · have hh := hSource g hg τ ht
    rw [hscale] at hh
    have hc : C / τ = C * Real.sqrt N * δ * ‖g‖ := by
      dsimp [τ]
      field_simp
    rwa [hc] at hh
  · apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hlt : δ⁻¹ < Real.sqrt N * ‖g‖ := by
      simpa only [one_mul] using (div_lt_iff₀ (mul_pos hsqrt hnorm)).mp (lt_of_not_ge ht)
    have hi : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
    have h1 : 1 ≤ Real.sqrt N * δ * ‖g‖ := by
      have hh := mul_lt_mul_of_pos_right hlt hδ
      nlinarith
    have hh := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ Real.sqrt N * δ * ‖g‖)
    nlinarith

end InfiniteDyson
