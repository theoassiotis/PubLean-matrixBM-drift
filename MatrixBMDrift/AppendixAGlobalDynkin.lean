module
public import MatrixBMDrift.AppendixAGlobalTestIto

/-! # Exact stopped Dynkin identity on each actual compact chart -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Every compact system satisfies the literal original-coefficient Dynkin
identity at its genuine bounded closed exit, with all integrability proved. -/
theorem AppendixChartSystem.stopped_dynkin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : Set (Row n)} {ξ : Ω → Row n}
    (S : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ K ξ)
    (hK : IsCompact K) (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (f : Row n → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x i, ‖vectorPartial f i x‖ ≤ (C₁:ℝ))
    (h₂ : ∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂:ℝ)) (T : Time) :
    let q := appendixCompactExit K S.Y T
    Integrable (fun ω => f (S.Y (q ω) ω)) P ∧ Integrable (fun ω => f (ξ ω)) P ∧
      Integrable (fun ω => ∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) P ∧
      (∫ ω, f (S.Y (q ω) ω) ∂P) = (∫ ω, f (ξ ω) ∂P)+
        ∫ ω, (∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) ∂P := by
  dsimp only
  let q := appendixCompactExit K S.Y T
  let sensor := fun t ω => Metric.infDist (S.Y t ω) Kᶜ
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable (S.solution.1 t)
  have hsc : ∀ᵐ ω ∂P, Continuous (fun t => sensor t ω) :=
    S.solution.2.1.mono (fun _ h => (Metric.continuous_infDist_pt _).comp h)
  obtain ⟨M,hMa,hMm,hMc,hM2,hMmean,hIto⟩ := appendixStrongSolution_testIto B hB ℱ hBa hind hcross hjoint
    S.b S.σ (continuous_pi (fun i => (S.b_lipschitz i).continuous))
    (continuous_pi (fun i => (S.σ_lipschitz i).continuous)) S.Cσ S.σ_bound ξ S.Y S.solution f hf C₁ C₂ h₁ h₂
  have hMi := continuous_martingale_closed_exit_mean ℱ sensor hsa hsc M hMm hMc T
  have hq : q = boundedClosedExitTime sensor T := rfl
  rw [← hq] at hMi
  have hstay : ∀ᵐ ω ∂P, ∀ t ≤ q ω, S.Y t ω ∈ K := by
    filter_upwards [S.solution.2.1,S.solution.2.2.2.1,hξK] with ω hc hzero hinit
    exact appendixCompactExit_prefix K hK.isClosed S.Y T ω hc (hzero ▸ hinit)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hfm : AEStronglyMeasurable (fun ω => f (S.Y (q ω) ω)) P := by
    have hm := closed_exit_stopped_vector_aestronglyMeasurable ℱ sensor hsa hsc n S.Y
      S.solution.1 S.solution.2.1 T T
    have he : (fun ω => S.Y (min T (boundedClosedExitTime sensor T ω)) ω) = fun ω => S.Y (q ω) ω := by
      funext ω
      rw [min_eq_right (boundedClosedExitTime_le sensor T ω),← hq]
    rw [he] at hm
    exact hf.continuous.comp_aestronglyMeasurable hm
  have hfi : Integrable (fun ω => f (S.Y (q ω) ω)) P :=
    (integrable_const C).mono' hfm (hstay.mono (fun ω h => hC _ (h _ le_rfl)))
  have h0m : AEStronglyMeasurable (fun ω => f (S.Y 0 ω)) P :=
    hf.continuous.comp_aestronglyMeasurable ((S.solution.1 0).mono (ℱ.le 0)).aestronglyMeasurable
  have h0i : Integrable (fun ω => f (S.Y 0 ω)) P :=
    (integrable_const C).mono' h0m (hstay.mono (fun ω h => hC _ (h 0 bot_le)))
  have hξi : Integrable (fun ω => f (ξ ω)) P := h0i.congr (S.solution.2.2.2.1.mono (fun _ h => congrArg f h))
  have hidentity : (fun ω => f (S.Y (q ω) ω)-f (S.Y 0 ω)) =ᵐ[P]
      (fun ω => M (q ω) ω+∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) := by
    filter_upwards [hIto,hstay] with ω hω hs
    have h := hω (q ω)
    have hint : (∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator S.b S.σ f (S.Y r.toNNReal ω)) =
        ∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hm := hs r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      simp only [appendixItoGenerator,S.b_eq hm,S.σ_eq hm]
    rw [hint] at h
    exact h
  have hGi : Integrable (fun ω => ∫ r in Ioc (0:ℝ) (q ω:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) P := by
    apply ((hfi.sub h0i).sub hMi.1).congr
    filter_upwards [hidentity] with ω hω
    dsimp only [Pi.sub_apply]
    linarith only [hω]
  refine ⟨hfi,hξi,hGi,?_⟩
  have he := integral_congr_ae hidentity
  rw [integral_sub hfi h0i,integral_add hMi.1 hGi,hMi.2.2,hMmean 0,zero_add] at he
  have hξeq := integral_congr_ae (S.solution.2.2.2.1.mono (fun _ h => congrArg f h))
  linarith only [he,hξeq]

end MatrixBMDrift
