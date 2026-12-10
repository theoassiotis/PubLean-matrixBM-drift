module

public import InfiniteDyson.TsaiStationaryGapDensity
public import InfiniteDyson.TsaiStationaryGapDensityUpgrade
public import InfiniteDyson.TsaiStationaryGapDensityComparison

/-! Tsai, arXiv:1405.6692v3, Lemma 5.4: the actual compact-time lower
density of the nonnegative limit of stationary constant-start iterates.
The finite-stage fixed-time densities are supplied by Lemma 5.3; all
stationary and short-window limiting steps are discharged here. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace InfiniteDyson

/-- Complete fixed-to-compact-time passage for stationary forced iterates.
The limiting field is not assumed continuous, strictly positive, adapted,
or to solve an equation. -/
theorem ae_uniformGapLowerDensity_of_stationary_forced_iterate_limit
    {F : Filtration Time (inferInstance : MeasurableSpace TsaiBrownianSample)}
    {B : Particles TsaiBrownianSample} (hB : BrownianFamily tsaiBrownianProduct F B)
    {β γ : ℝ} (hβ : 1≤β)
    {q : ℕ → Particles TsaiBrownianSample} {z : Particles TsaiBrownianSample}
    {a : ℕ → ℤ → ℝ} {C : ℕ → ℤ → TsaiBrownianSample → ℝ → Time → ℝ}
    (hqm : ∀ n i t, Measurable (q n i t))
    (hanti : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i t, Antitone (fun n => q n i t ω))
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n i t,
      q n i t (tsaiBrownianShift k ω) = q n (i+k) t ω)
    (hfin : ∀ t, (∫⁻ ω, ENNReal.ofReal (q 0 0 t ω) ∂tsaiBrownianProduct) ≠ ∞)
    (hlim : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i t,
      Tendsto (fun n => q n i t ω) atTop (𝓝 (z i t ω)))
    (hden : ∀ n t, ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiFixedGapLowerDensity γ (fun i => q n i t ω))
    (hpath : ∀ n, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => q n i t ω) ∧ (∀ t,0<q n i t ω) ∧
      Continuous (fun t => C n i ω (q n i t ω) t) ∧ (∀ t,0≤C n i ω (q n i t ω) t) ∧
      TsaiForcedGapEquation β (a n i) (fun t => B (i+1) t ω-B i t ω)
        (fun t => q n i t ω) (C n i ω)) :
    ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity γ (fun t i => z i t ω) := by
  have hpaths := ae_all_iff.mpr hpath
  have hfixed (t : Time) : ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiFixedGapLowerDensity γ (fun i => z i t ω) := by
    apply ae_tsaiFixedGapLowerDensity_of_stationary_antitone_limit
      (fun n i => hqm n i t) _ _ _ (hfin t) _ (fun n => hden n t)
    · exact hpaths.mono (fun ω hω n i => (hω n i).2.1 t |>.le)
    · exact hanti.mono (fun ω hω i => hω i t)
    · exact fun k => (hcov k).mono (fun ω hω n i => hω n i t)
    · exact hlim.mono (fun ω hω i => hω i t)
  apply ae_uniformGapLowerDensity_of_fixed_density_bessel_controls hB hβ
    (fun t i ω => z i t ω) hfixed
  intro s T h hsT hTh Q hQ
  have hcomp (n : ℕ) := ae_tsaiForcedGapEquation_elapsed_bessel_control
    (by linarith : 0≤β) (hpath n) s T h hsT hTh Q hQ
  filter_upwards [ae_all_iff.mpr hcomp,hlim] with ω hc hl
  intro u hu i
  exact le_of_tendsto ((hl i T).sub (hl i u))
    (Eventually.of_forall (fun n => hc n u hu i))

/-- Literal pointwise infimum version, so no separate convergence premise
is needed when this theorem is applied to the monotone construction. -/
theorem ae_uniformGapLowerDensity_stationary_forced_iterate_iInf
    {F : Filtration Time (inferInstance : MeasurableSpace TsaiBrownianSample)}
    {B : Particles TsaiBrownianSample} (hB : BrownianFamily tsaiBrownianProduct F B)
    {β γ : ℝ} (hβ : 1≤β)
    {q : ℕ → Particles TsaiBrownianSample}
    {a : ℕ → ℤ → ℝ} {C : ℕ → ℤ → TsaiBrownianSample → ℝ → Time → ℝ}
    (hqm : ∀ n i t, Measurable (q n i t))
    (hanti : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i t, Antitone (fun n => q n i t ω))
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n i t,
      q n i t (tsaiBrownianShift k ω) = q n (i+k) t ω)
    (hfin : ∀ t, (∫⁻ ω, ENNReal.ofReal (q 0 0 t ω) ∂tsaiBrownianProduct) ≠ ∞)
    (hden : ∀ n t, ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiFixedGapLowerDensity γ (fun i => q n i t ω))
    (hpath : ∀ n, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => q n i t ω) ∧ (∀ t,0<q n i t ω) ∧
      Continuous (fun t => C n i ω (q n i t ω) t) ∧ (∀ t,0≤C n i ω (q n i t ω) t) ∧
      TsaiForcedGapEquation β (a n i) (fun t => B (i+1) t ω-B i t ω)
        (fun t => q n i t ω) (C n i ω)) :
    ∀ᵐ ω ∂tsaiBrownianProduct,
      UniformGapLowerDensity γ (fun t i => ⨅ n, q n i t ω) := by
  apply ae_uniformGapLowerDensity_of_stationary_forced_iterate_limit hB hβ hqm hanti hcov hfin
    (z := fun i t ω => ⨅ n, q n i t ω) _ hden hpath
  filter_upwards [ae_all_iff.mpr hpath,hanti] with ω hp ha
  intro i t
  apply tendsto_atTop_ciInf (ha i t)
  exact ⟨0, by rintro y ⟨n,rfl⟩; exact (hp n i).2.1 t |>.le⟩

end InfiniteDyson
