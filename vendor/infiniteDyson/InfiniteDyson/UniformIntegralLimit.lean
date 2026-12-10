module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform dominated convergence for the parameter-dependent contour integrals
in Assiotis–Li, arXiv:2609.26386v1, Proposition 3.8. This module packages the
analytic limiting step; the contour estimates and convergence hypotheses must
be supplied by the caller. No topology or compactness of the parameter set is needed. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace InfiniteDyson

/-- Uniform convergence is convergence of differences along the product of the
index filter and the principal filter of the parameter set. -/
theorem tendstoUniformlyOn_iff_tendsto_sub
    {I Q E : Type*} [NormedAddCommGroup E]
    {F : I → Q → E} {f : Q → E} {l : Filter I} {B : Set Q} :
    TendstoUniformlyOn F f l B ↔
      Tendsto (fun p : I × Q => F p.1 p.2 - f p.2) (l ×ˢ 𝓟 B) (𝓝 0) := by
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  rfl

/-- Uniform dominated convergence for integrals, with an eventual joint bound.
The almost-everywhere hypothesis uses one exceptional set for uniform convergence
in all parameters. The dominating function and both function families may be
merely almost-everywhere measurable. -/
theorem tendstoUniformlyOn_integral_of_dominated_convergence
    {I Q A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure A} {l : Filter I} [l.IsCountablyGenerated]
    {B : Set Q} {F : I → Q → A → E} {f : Q → A → E} {bound : A → ℝ}
    (hF_meas : ∀ᶠ n in l, ∀ q ∈ B, AEStronglyMeasurable (F n q) μ)
    (hf_meas : ∀ q ∈ B, AEStronglyMeasurable (f q) μ)
    (hF_bound : ∀ᶠ n in l, ∀ᵐ a ∂μ, ∀ q ∈ B, ‖F n q a‖ ≤ bound a)
    (hf_bound : ∀ᵐ a ∂μ, ∀ q ∈ B, ‖f q a‖ ≤ bound a)
    (hbound : Integrable bound μ)
    (hlim : ∀ᵐ a ∂μ,
      TendstoUniformlyOn (fun n q => F n q a) (fun q => f q a) l B) :
    TendstoUniformlyOn (fun n q => ∫ a, F n q a ∂μ) (fun q => ∫ a, f q a ∂μ) l B := by
  have hf_int (q : Q) (hq : q ∈ B) : Integrable (f q) μ :=
    hbound.mono' (hf_meas q hq) (hf_bound.mono fun a ha => ha q hq)
  have hF_int : ∀ᶠ n in l, ∀ q ∈ B, Integrable (F n q) μ := by
    filter_upwards [hF_meas, hF_bound] with n hm hb q hq
    exact hbound.mono' (hm q hq) (hb.mono fun a ha => ha q hq)
  have hmeas : ∀ᶠ p : I × Q in l ×ˢ 𝓟 B,
      AEStronglyMeasurable (fun a => F p.1 p.2 a - f p.2 a) μ := by
    rw [eventually_prod_principal_iff]
    filter_upwards [hF_meas] with n hn q hq
    exact (hn q hq).sub (hf_meas q hq)
  have hcap : ∀ᶠ p : I × Q in l ×ˢ 𝓟 B,
      ∀ᵐ a ∂μ, ‖F p.1 p.2 a - f p.2 a‖ ≤ 2 * bound a := by
    rw [eventually_prod_principal_iff]
    filter_upwards [hF_bound] with n hn q hq
    filter_upwards [hn, hf_bound] with a ha hb
    calc
      _ ≤ ‖F n q a‖ + ‖f q a‖ := norm_sub_le _ _
      _ ≤ bound a + bound a := add_le_add (ha q hq) (hb q hq)
      _ = _ := by ring
  have hconv : ∀ᵐ a ∂μ,
      Tendsto (fun p : I × Q => F p.1 p.2 a - f p.2 a) (l ×ˢ 𝓟 B) (𝓝 0) :=
    hlim.mono fun a ha => tendstoUniformlyOn_iff_tendsto_sub.mp ha
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun a => 2 * bound a) hmeas hcap (hbound.const_mul 2) hconv
  simp only [integral_zero] at hi
  rw [tendstoUniformlyOn_iff_tendsto_sub]
  apply hi.congr'
  change ∀ᶠ p : I × Q in l ×ˢ 𝓟 B,
    (∫ a, F p.1 p.2 a - f p.2 a ∂μ) =
      (∫ a, F p.1 p.2 a ∂μ) - ∫ a, f p.2 a ∂μ
  rw [eventually_prod_principal_iff]
  filter_upwards [hF_int] with n hn q hq
  exact integral_sub (hn q hq) (hf_int q hq)

end InfiniteDyson
