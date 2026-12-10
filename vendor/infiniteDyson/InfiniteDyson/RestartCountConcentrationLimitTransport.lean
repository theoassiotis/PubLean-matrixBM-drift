module

public import InfiniteDyson.RestartCountConcentrationFiniteAssembly
public import InfiniteDyson.RestartVagueAnnuli

/-! The count-moment passage in Assiotis–Li, arXiv:2609.26386v1,
Remark 6.12. A supplied actual vague coupling and convergence of the
deterministic density means are used; concentration is not assumed for
the limiting random configuration. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem lintegral_bound_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} {B : ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hb : ∀ n, (∫⁻ ω, f n ω ∂μ) ≤ B) : (∫⁻ ω, g ω ∂μ) ≤ B := by
  have he : (fun ω => liminf (fun n => f n ω) atTop) =ᵐ[μ] g :=
    ht.mono (fun ω h => h.liminf_eq)
  rw [← lintegral_congr_ae he]
  exact (lintegral_liminf_le' hf).trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))

theorem measurable_restartCountMoment (density : ℝ → ℝ) (s : Bool) (L : ℝ) (p : ℕ) :
    Measurable (fun ξ : Configuration => ENNReal.ofReal (|restartCountDiscrepancy ξ density s L|^p)) := by
  simpa only [Real.norm_eq_abs] using!
    ((measurable_restartCountDiscrepancy density s L).norm.pow_const p).ennreal_ofReal

/-- Count moments pass to a fixed one-time limiting law by actual vague
coupling, fixed-point non-atomicity and Fatou. The deterministic means are
allowed to vary with the finite law, exactly as in Remark 6.12. -/
theorem count_moment_bound_of_coupled_vague_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Qn : ℕ → Measure Configuration) (Q : Measure Configuration)
    (Zn : ℕ → Ω → Configuration) (Z : Ω → Configuration)
    (hZn : ∀ n, HasLaw (Zn n) (Qn n) μ) (hZ : HasLaw Z Q μ)
    (densityn : ℕ → ℝ → ℝ) (density : ℝ → ℝ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Zn n ω) atTop (𝓝 (Z ω)))
    (hno : ∀ z : ℝ, ∀ᵐ ω ∂μ, (Z ω).mass {z} = 0)
    {L : ℝ} (hL : 0 ≤ L) (s : Bool) (p : ℕ) {B : ℝ≥0∞}
    (hmean : Tendsto (fun n => restartOneSidedMean (densityn n) s L) atTop
      (𝓝 (restartOneSidedMean density s L)))
    (hmoment : ∀ n, (∫⁻ ξ, ENNReal.ofReal (|restartCountDiscrepancy ξ (densityn n) s L|^p) ∂Qn n) ≤ B) :
    (∫⁻ ξ, ENNReal.ofReal (|restartCountDiscrepancy ξ density s L|^p) ∂Q) ≤ B := by
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => restartCountDiscrepancy (Zn n ω) (densityn n) s L) atTop
      (𝓝 (restartCountDiscrepancy (Z ω) density s L)) := by
    filter_upwards [hvague, hno 0, hno L, hno (-L)] with ω hv h0 hplus hminus
    have hc : Tendsto (fun n => restartOneSidedCount (Zn n ω) s L) atTop
        (𝓝 (restartOneSidedCount (Z ω) s L)) := by
      cases s
      · have he := eventually_interval_mass_eq_of_vague hv hminus h0 measurableSet_Ico
          Ioo_subset_Ico_self Ico_subset_Icc_self
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        change ((Z ω).mass (Ico (-L) 0)).toReal = ((Zn n ω).mass (Ico (-L) 0)).toReal
        rw [hn]
      · have he := eventually_interval_mass_eq_of_vague hv h0 hplus measurableSet_Ioc
          Ioo_subset_Ioc_self Ioc_subset_Icc_self
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        change ((Z ω).mass (Ioc 0 L)).toReal = ((Zn n ω).mass (Ioc 0 L)).toReal
        rw [hn]
    exact hc.sub hmean
  rw [← hZ.lintegral_comp (measurable_restartCountMoment density s L p).aemeasurable]
  apply lintegral_bound_of_ae_tendsto μ
    (fun n => ((measurable_restartCountMoment (densityn n) s L p).comp_aemeasurable (hZn n).aemeasurable))
  · filter_upwards [hconv] with ω hω
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hω.abs).pow p)
  · intro n
    change (∫⁻ ω, ENNReal.ofReal (|restartCountDiscrepancy (Zn n ω) (densityn n) s L|^p) ∂μ) ≤ B
    rw [(hZn n).lintegral_comp (measurable_restartCountMoment (densityn n) s L p).aemeasurable]
    exact hmoment n

end
end InfiniteDyson
