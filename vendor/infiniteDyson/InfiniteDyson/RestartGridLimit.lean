module

public import InfiniteDyson.RestartTransition
public import InfiniteDyson.RestartInitialLaw

/-! The bounded-expectation limit in the proof of Proposition 6.9.
The coupling and convergence of the restart state remain explicit. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal Topology BoundedContinuousFunction

namespace InfiniteDyson

private theorem norm_integral_eval_le_norm (P : ConfigurationLaw) [IsProbabilityMeasure P]
    (t : ℝ) (φ : Configuration →ᵇ ℝ) : ‖∫ x, φ (x t) ∂P‖ ≤ ‖φ‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := P)
    (Eventually.of_forall fun (x : ℝ → Configuration) => φ.norm_coe_le_norm (x t))
  simpa [Measure.real_def] using h

/-- The measurable natural transition can be bounded everywhere by the
test norm, with its exact expectations on natural and finite starts. -/
theorem TheoremAConstruction.exists_bounded_naturalRestartTransition
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) :
    ∃ T : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ,
      (∀ t > 0, ∀ φ, Measurable (T t φ)) ∧
      (∀ t φ η, ‖T t φ η‖ ≤ ‖φ‖) ∧
      (∀ t > 0, ∀ φ (η : Configuration) (b : ℝ) (v : ExtendedInitial b),
        NaturalData η v → T t φ η = ∫ x, φ (x t) ∂Xi b v) ∧
      (∀ t > 0, ∀ φ η P, FiniteDysonLaw η P → T t φ η = ∫ x, φ (x t) ∂P) := by
  obtain ⟨T, hTm, hN, hF⟩ := hXi.exists_naturalRestartTransition
  let S (t : ℝ) (φ : Configuration →ᵇ ℝ) (η : Configuration) := realClamp ‖φ‖ (T t φ η)
  have hClamp {x B : ℝ} (h : ‖x‖ ≤ B) : realClamp B x = x := by
    rw [Real.norm_eq_abs, abs_le] at h
    rw [realClamp, min_eq_right h.2, max_eq_right h.1]
  refine ⟨S, fun t ht φ => (continuous_realClamp _).measurable.comp (hTm t ht φ),
    fun t φ η => norm_realClamp_le (norm_nonneg _) _, ?_, ?_⟩
  · intro t ht φ ξ b v hv
    have : IsProbabilityMeasure (Xi b v) := (hXi b hv.1.1 v).1.1
    change realClamp ‖φ‖ (T t φ ξ) = _
    rw [hN t ht φ ξ b v hv, hClamp (norm_integral_eval_le_norm (Xi b v) t φ)]
  · intro t ht φ ξ P hP
    have : IsProbabilityMeasure P := hP.1
    change realClamp ‖φ‖ (T t φ ξ) = _
    rw [hF t ht φ ξ P hP, hClamp (norm_integral_eval_le_norm P t φ)]

/-- The natural transition respects parameter convergence on a common
admissible cutoff. This is the scalar convergence used after Lemma 6.17. -/
theorem TheoremAConstruction.tendsto_restartTransition_of_naturalData
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {T : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ}
    (hT : ∀ t > 0, ∀ φ (η : Configuration) (b : ℝ) (v : ExtendedInitial b),
        NaturalData η v → T t φ η = ∫ x, φ (x t) ∂Xi b v)
    {ξ : Configuration} {ξN : ℕ → Configuration}
    {b : ℝ} {v : ExtendedInitial b} {u : ℕ → ExtendedInitial b}
    (hv : NaturalData ξ v) (hu : ∀ n, NaturalData (ξN n) (u n))
    (h : ExtendedInitial.Converges u v) {t : ℝ} (ht : 0 < t) (φ : Configuration →ᵇ ℝ) :
    Tendsto (fun N => T t φ (ξN N)) atTop (𝓝 (T t φ ξ)) := by
  have hs : t ∈ v.times := by rw [hv.times_eq_positive]; exact ht
  simpa only [hT t ht φ _ b _ hv, hT t ht φ _ b _ (hu _)] using
    (((hXi b hv.1.1 v).2.2.2 u h).2.tendsto_integral_single_time hs φ)

/-- The actual two expectations of Definition 6.8 pass through a common
finite-grid coupling. This makes the dominated-convergence step independent
of how the coupling and its transition convergence are obtained. -/
theorem restartGrid_identity_of_coupled_limits {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ) (times : Fin (m + 2) → ℝ) (tests : Fin (m + 2) → Configuration →ᵇ ℝ)
    (T : Configuration → ℝ) (hTm : Measurable T) {C : ℝ} (hC : 0 ≤ C)
    (hTbound : ∀ x, ‖T x‖ ≤ C)
    (PN : ℕ → ConfigurationLaw) (P : ConfigurationLaw)
    (XN : ℕ → Ω → Fin (m + 2) → Configuration) (X : Ω → Fin (m + 2) → Configuration)
    (hXN : ∀ n, HasLaw (XN n) ((PN n).map (fun x i => x (times i))) μ)
    (hX : HasLaw X (P.map (fun x i => x (times i))) μ)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => XN n ω) atTop (𝓝 (X ω)) ∧
      Tendsto (fun n => T (XN n ω (Fin.last m).castSucc)) atTop
        (𝓝 (T (X ω (Fin.last m).castSucc))))
    (hFinite : ∀ n,
      (∫ x, ∏ i, tests i (x (times i)) ∂PN n) =
        ∫ x, (∏ i : Fin (m + 1), tests i.castSucc (x (times i.castSucc))) *
          T (x (times (Fin.last m).castSucc)) ∂PN n) :
    (∫ x, ∏ i, tests i (x (times i)) ∂P) =
      ∫ x, (∏ i : Fin (m + 1), tests i.castSucc (x (times i.castSucc))) *
        T (x (times (Fin.last m).castSucc)) ∂P := by
  let A (y : Fin (m + 2) → Configuration) : ℝ := ∏ i, tests i (y i)
  let B (y : Fin (m + 2) → Configuration) : ℝ := ∏ i : Fin (m + 1), tests i.castSucc (y i.castSucc)
  let H (y : Fin (m + 2) → Configuration) : ℝ := B y * T (y (Fin.last m).castSucc)
  have hA : Continuous A :=
    continuous_finset_prod _ fun i _ => (tests i).continuous.comp (continuous_apply i)
  have hB : Continuous B :=
    continuous_finset_prod _ fun i _ => (tests i.castSucc).continuous.comp (continuous_apply _)
  have hH : Measurable H := hB.measurable.mul (hTm.comp (measurable_pi_apply _))
  have hEval : Measurable (fun x : ℝ → Configuration => fun i => x (times i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (times i)
  have hLawIntegral (Q : ConfigurationLaw) (Y : Ω → Fin (m + 2) → Configuration)
      (hY : HasLaw Y (Q.map (fun x i => x (times i))) μ)
      {G : (Fin (m + 2) → Configuration) → ℝ} (hG : Measurable G) :
      (∫ ω, G (Y ω) ∂μ) = ∫ x, G (fun i => x (times i)) ∂Q := by
    exact (hY.integral_comp hG.aestronglyMeasurable).trans
      (integral_map hEval.aemeasurable hG.aestronglyMeasurable)
  have hlimA : Tendsto (fun n => ∫ ω, A (XN n ω) ∂μ) atTop (𝓝 (∫ ω, A (X ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ∏ i, ‖tests i‖)
    · intro n
      exact (hA.measurable.comp_aemeasurable (hXN n).aemeasurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun ω => by
        dsimp only [A]
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (tests i).norm_coe_le_norm _)
    · exact hconv.mono (fun ω hω => hA.continuousAt.tendsto.comp hω.1)
  have hlimH : Tendsto (fun n => ∫ ω, H (XN n ω) ∂μ) atTop (𝓝 (∫ ω, H (X ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (∏ i : Fin (m + 1), ‖tests i.castSucc‖) * C)
    · intro n
      exact (hH.comp_aemeasurable (hXN n).aemeasurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun ω => by
        dsimp only [H, B]
        rw [norm_mul, norm_prod]
        exact mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (tests i.castSucc).norm_coe_le_norm _))
          (hTbound _) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · exact hconv.mono (fun ω hω => (hB.continuousAt.tendsto.comp hω.1).mul hω.2)
  have hEq (n : ℕ) : (∫ ω, A (XN n ω) ∂μ) = ∫ ω, H (XN n ω) ∂μ := by
    rw [hLawIntegral (PN n) (XN n) (hXN n) hA.measurable,
      hLawIntegral (PN n) (XN n) (hXN n) hH]
    exact hFinite n
  have hEqLim := tendsto_nhds_unique hlimA
    (hlimH.congr' (Eventually.of_forall fun n => (hEq n).symm))
  exact (hLawIntegral P X hX hA.measurable).symm.trans
    (hEqLim.trans (hLawIntegral P X hX hH))

end InfiniteDyson
