module
public import MatrixBMDrift.AppendixAGlobalConditionedExhaustion
public import MatrixBMDrift.AppendixAGlobalConditionedBrownianCharacterizationSpectral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # True global spectral martingales by actual conditioned chart exhaustion -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A horizon-bounded adapted process is a true martingale when actual capped
versions are eventually true martingales and the caps eventually equal their
horizon a.s. Conditional dominated convergence is applied to each history event. -/
theorem appendix_martingale_of_eventually_capped_versions
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (S : Time → Ω → E) (ha : StronglyAdapted ℱ S)
    (hbound : ∀ T : Time, ∃ C : ℝ, ∀ r ≤ T, ∀ w, ‖S r w‖ ≤ C)
    (q : Time → ℕ → Ω → Time)
    (hcap : ∀ T : Time, ∀ᵐ w ∂P, ∀ᶠ k : ℕ in atTop, q T k w = T)
    (hlocal : ∀ T : Time, ∀ᶠ k : ℕ in atTop,
      ∃ M : Time → Ω → E, Martingale M ℱ P ∧
        (∀ᵐ w ∂P, ∀ r, M r w = S (min r (q T k w)) w)) :
    Martingale S ℱ P := by
  have hi (t : Time) : Integrable (S t) P := by
    obtain ⟨C,hC⟩ := hbound t
    exact (integrable_const C).mono' ((ha t).mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ (hC t le_rfl))
  have hhistory (s t : Time) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (∫ w in A, S s w ∂P) = ∫ w in A, S t w ∂P := by
    let U := fun k r w => S (min r (q t k w)) w
    obtain ⟨C,hC⟩ := hbound t
    have hmeas (r : Time) : ∀ᶠ k : ℕ in atTop, AEStronglyMeasurable (U k r) (P.restrict A) := by
      filter_upwards [hlocal t] with k hk
      obtain ⟨M,hM,hMe⟩ := hk
      have heq : M r =ᵐ[P] U k r := hMe.mono (fun w hw => hw r)
      exact ((hM.integrable r).congr heq).aestronglyMeasurable.restrict
    have hlim (r : Time) (hrt : r ≤ t) : ∀ᵐ w ∂P.restrict A,
        Tendsto (fun k => U k r w) atTop (𝓝 (S r w)) := by
      apply ae_restrict_of_ae
      filter_upwards [hcap t] with w hw
      have heq : (fun k => U k r w) =ᶠ[atTop] (fun _ => S r w) := by
        filter_upwards [hw] with k hk
        simp only [U,hk,min_eq_left hrt]
      exact tendsto_const_nhds.congr' heq.symm
    have hconv (r : Time) (hrt : r ≤ t) :
        Tendsto (fun k => ∫ w in A, U k r w ∂P) atTop (𝓝 (∫ w in A, S r w ∂P)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => C) (hmeas r)
        (Eventually.of_forall (fun k => ae_of_all _ (fun w => hC _ ((min_le_left r _).trans hrt) w)))
        (integrable_const C) (hlim r hrt)
    have hevent : ∀ᶠ k : ℕ in atTop,
        (∫ w in A, U k s w ∂P) = ∫ w in A, U k t w ∂P := by
      filter_upwards [hlocal t] with k hk
      obtain ⟨M,hM,hMe⟩ := hk
      have hs : M s =ᵐ[P] U k s := hMe.mono (fun w hw => hw s)
      have ht : M t =ᵐ[P] U k t := hMe.mono (fun w hw => hw t)
      exact (setIntegral_congr_ae (ℱ.le s A hA) (hs.mono (fun _ h _ => h))).symm.trans
        ((hM.setIntegral_eq hst hA).trans (setIntegral_congr_ae (ℱ.le s A hA) (ht.mono (fun _ h _ => h))))
    have hsconv := (hconv s hst).congr' hevent
    exact tendsto_nhds_unique hsconv (hconv t le_rfl)
  refine ⟨ha,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) _ (ha s).aestronglyMeasurable
  intro A hA _
  exact hhistory s t hst A hA

theorem norm_appendixBrownianSpectralProcess {ι Ω : Type*} [Fintype ι]
    (B : Time → Ω → ι → ℝ) (θ : ι → ℝ) (t : Time) (w : Ω) :
    ‖appendixBrownianSpectralProcess B θ t w‖ = Real.exp ((∑ i, θ i^2)*(t : ℝ)/2) := by
  unfold appendixBrownianSpectralProcess
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero]

theorem stronglyAdapted_appendixBrownianSpectralProcess {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (B : Time → Ω → ι → ℝ) (hBa : StronglyAdapted ℱ B) (θ : ι → ℝ) :
    StronglyAdapted ℱ (appendixBrownianSpectralProcess B θ) := by
  have hp := appendix_projection_stronglyAdapted ℱ B hBa θ
  intro t
  exact Complex.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_const.add (((Complex.continuous_ofReal.comp_stronglyMeasurable (hp t))).mul stronglyMeasurable_const))

/-- Exact actual-law application: local true projection spectral martingale
versions, capped at the explicit compact exits, give global true spectral
martingales. The uniform exponential norm bound and exact Q-a.s. finite-prefix
chart exhaustion are proved here, not assumed as uniform integrability. -/
theorem appendixBrownianSpectral_martingale_of_chart_exit_versions
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) {n : ℕ} (hn : 0<n)
    (rate x : Row n)
    [IsProbabilityMeasure (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval))]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Time → EnsemblePath n → ι → ℝ)
    (hBa : StronglyAdapted (appendixObservationFiltration n) B)
    (hlocal : ∀ (T : Time) (θ : ι → ℝ), ∀ᶠ k : ℕ in atTop,
      ∃ M : Time → EnsemblePath n → ℂ,
        Martingale M (appendixObservationFiltration n)
          (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) ∧
        (∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
          ∀ t, M t w = appendixBrownianSpectralProcess B θ
            (min t (appendixCompactExit (appendixCompactChart n k) observe T w)) w)) :
    ∀ θ : ι → ℝ, Martingale (appendixBrownianSpectralProcess B θ) (appendixObservationFiltration n)
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) := by
  intro θ
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  have hBound : ∀ T : Time, ∃ C : ℝ, ∀ r ≤ T, ∀ w, ‖appendixBrownianSpectralProcess B θ r w‖ ≤ C := by
    intro T
    refine ⟨Real.exp ((∑ i, θ i^2)*(T : ℝ)/2),fun r hrt w => ?_⟩
    rw [norm_appendixBrownianSpectralProcess]
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hrt)
      (Finset.sum_nonneg (fun i _ => sq_nonneg (θ i)))) (by positivity)
  exact appendix_martingale_of_eventually_capped_versions Q (appendixObservationFiltration n)
    (appendixBrownianSpectralProcess B θ) (stronglyAdapted_appendixBrownianSpectralProcess _ B hBa θ) hBound
    (fun T k => appendixCompactExit (appendixCompactChart n k) observe T)
    (fun T => (appendixConditioned_actual_chart_exits_eventually_eq_cap D hI hn rate x).mono (fun w hw => hw T))
    (fun T => hlocal T θ)



theorem DiffusionFamily.IsAdmissible.appendixBrownianSpectral_martingale_of_chart_exit_versions
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) {n : ℕ} (hn : 0<n)
    (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x : Row n) (hx : x ∈ orderedIn D.interval n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Time → EnsemblePath n → ι → ℝ)
    (hBa : StronglyAdapted (appendixObservationFiltration n) B)
    (hlocal : ∀ (T : Time) (θ : ι → ℝ), ∀ᶠ k : ℕ in atTop,
      ∃ M : Time → EnsemblePath n → ℂ,
        Martingale M (appendixObservationFiltration n)
          (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) ∧
        (∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval),
          ∀ t, M t w = appendixBrownianSpectralProcess B θ
            (min t (appendixCompactExit (appendixCompactChart n k) observe T w)) w)) :
    ∀ θ : ι → ℝ, Martingale (appendixBrownianSpectralProcess B θ) (appendixObservationFiltration n)
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) := by
  let := hD.appendixConditioned_probability hAO rate horder hr x hx
  exact MatrixBMDrift.appendixBrownianSpectral_martingale_of_chart_exit_versions D hI hn rate x B hBa hlocal

end MatrixBMDrift
