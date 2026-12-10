module
public import MatrixBMDrift.AppendixAGlobalDynkin
public import MatrixBMDrift.AppendixAGlobalLyapunov
public import MatrixBMDrift.AppendixAGlobalMaximalSDE
public import LaguerreEvolution.Internal.IntegralGronwallBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPath

/-! # Uniform stopped Lyapunov estimates on actual compact solutions -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

lemma appendixItoGenerator_continuous {n : ℕ} (b σ : Row n → Row n) (f : Row n → ℝ)
    (hf : ContDiff ℝ 2 f) (hb : Continuous b) (hσ : Continuous σ) :
    Continuous (appendixItoGenerator b σ f) := by
  unfold appendixItoGenerator
  apply Continuous.add
  · exact continuous_finsetSum _ (fun i _ => (vectorPartial_continuous f hf i).mul ((continuous_apply i).comp hb))
  · exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      (vectorSecondPartial_continuous f hf i i).mul (((continuous_apply i).comp hσ).pow 2)))

/-- A nonnegative compact-chart test with generator at most `L f` obeys the
exponential first-moment estimate at its genuine bounded closed exit. -/
theorem AppendixChartSystem.stopped_test_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : Set (Row n)} {x : Row n}
    (S : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ K (fun _ => x))
    (hK : IsCompact K) (hx : x ∈ K)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (f : Row n → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x i, ‖vectorPartial f i x‖ ≤ (C₁:ℝ))
    (h₂ : ∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂:ℝ))
    (L : ℝ) (hL : 0 ≤ L) (hfn : ∀ y ∈ K, 0 ≤ f y)
    (hgen : ∀ y ∈ K, appendixItoGenerator b₀ σ₀ f y ≤ L*f y) (T : Time) :
    Integrable (fun ω => f (S.Y (appendixCompactExit K S.Y T ω) ω)) P ∧
      (∫ ω, f (S.Y (appendixCompactExit K S.Y T ω) ω) ∂P) ≤ f x*Real.exp (L*T) := by
  let q := appendixCompactExit K S.Y T
  let sensor := fun t ω => Metric.infDist (S.Y t ω) Kᶜ
  let U := fun t ω => f (S.Y (min t (q ω)) ω)
  let D := fun t => ∫ ω, U t ω ∂P
  have hsa : StronglyAdapted ℱ sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable (S.solution.1 t)
  have hsc : ∀ᵐ ω ∂P, Continuous (fun t => sensor t ω) :=
    S.solution.2.1.mono (fun _ h => (Metric.continuous_infDist_pt _).comp h)
  have hstay : ∀ᵐ ω ∂P, ∀ t ≤ q ω, S.Y t ω ∈ K := by
    filter_upwards [S.solution.2.1,S.solution.2.2.2.1] with ω hc hzero
    exact appendixCompactExit_prefix K hK.isClosed S.Y T ω hc (by rw [hzero]; exact hx)
  have hm (t) : AEStronglyMeasurable (U t) P :=
    hf.continuous.comp_aestronglyMeasurable
      (closed_exit_stopped_vector_aestronglyMeasurable ℱ sensor hsa hsc n S.Y
        S.solution.1 S.solution.2.1 T t)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    S.solution.2.1.mono (fun _ h => (hf.continuous.comp h).comp
      (continuous_id.min continuous_const))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖U t ω‖ ≤ (C':ℝ) :=
    hstay.mono (fun ω h t => (hC _ (h _ (min_le_right _ _))).trans (le_max_left _ _))
  have hi (t) : Integrable (U t) P :=
    (integrable_const (C':ℝ)).mono' (hm t) (hb.mono (fun _ h => h t))
  have hn (t) : 0 ≤ D t := integral_nonneg_of_ae
    (hstay.mono (fun ω h => hfn _ (h _ (min_le_right _ _))))
  have hDc : Continuous D := bounded_process_expectation_continuous U hm hc C' hb
  have htime (t) := bounded_process_time_expectation U hm hc C' hb t
  have hvol (t : Time) (ht : t ≤ T) : D t ≤ f x+L*∫ r in Ioc (0:ℝ) (t:ℝ), D r.toNNReal := by
    have hd := S.stopped_dynkin hK (ae_of_all _ (fun _ => hx)) hcross hjoint f hf C₁ C₂ h₁ h₂ t
    have hq (ω) : appendixCompactExit K S.Y t ω = min t (q ω) :=
      (boundedClosedExitTime_eq_min_of_le sensor ht ω).trans (min_comm _ _)
    have hDrift : ∀ᵐ ω ∂P,
        (∫ r in Ioc (0:ℝ) (appendixCompactExit K S.Y t ω:ℝ),
          appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) ≤
        L*∫ r in Ioc (0:ℝ) (t:ℝ), U r.toNNReal ω := by
      filter_upwards [S.solution.2.1,hstay] with ω hcontinuous hs
      let p := appendixCompactExit K S.Y t ω
      have hp : p ≤ q ω := by rw [show p = min t (q ω) from hq ω]; exact min_le_right _ _
      have hpt : p ≤ t := appendixCompactExit_le K S.Y t ω
      have hUi : IntegrableOn (fun r : ℝ => U r.toNNReal ω) (Ioc (0:ℝ) (t:ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
          (((hf.continuous.comp hcontinuous).comp
            (continuous_real_toNNReal.min continuous_const)).intervalIntegrable 0 t)
      have hgcont := appendixItoGenerator_continuous S.b S.σ f hf
        (continuous_pi (fun i => (S.b_lipschitz i).continuous))
        (continuous_pi (fun i => (S.σ_lipschitz i).continuous))
      have hGi : IntegrableOn (fun r : ℝ => appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω))
          (Ioc (0:ℝ) (p:ℝ)) := by
        apply ((((hgcont.comp hcontinuous).comp continuous_real_toNNReal).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
        intro r hr
        have hy := hs r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hp)
        simp only [Function.comp_apply,appendixItoGenerator,S.b_eq hy,S.σ_eq hy]
      have hle : (∫ r in Ioc (0:ℝ) (p:ℝ), appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) ≤
          L*∫ r in Ioc (0:ℝ) (p:ℝ), U r.toNNReal ω := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on hGi ((hUi.mono_set (Ioc_subset_Ioc_right hpt)).const_mul L) measurableSet_Ioc
        intro r hr
        have hrq : r.toNNReal ≤ q ω := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hp
        simpa only [U,min_eq_left hrq] using hgen _ (hs _ hrq)
      apply hle.trans
      apply mul_le_mul_of_nonneg_left _ hL
      apply setIntegral_mono_set hUi
      · exact (ae_restrict_mem measurableSet_Ioc).mono (fun r _ => hfn _ (hs _ (min_le_right _ _)))
      · exact ae_of_all _ (Ioc_subset_Ioc_right hpt)
    have hmono := integral_mono_ae hd.2.2.1 ((htime t).1.const_mul L) hDrift
    rw [integral_const_mul,(htime t).2] at hmono
    have hmean : D t = f x + ∫ ω, (∫ r in Ioc (0:ℝ) (appendixCompactExit K S.Y t ω:ℝ),
        appendixItoGenerator b₀ σ₀ f (S.Y r.toNNReal ω)) ∂P := by
      simpa only [D,U,← hq,integral_const,probReal_univ,one_smul] using hd.2.2.2
    rw [hmean]
    exact add_le_add_right hmono _
  have hgr := continuous_volterra_le_exp (fun r : ℝ => D r.toNNReal)
    (hDc.comp continuous_real_toNNReal) (f x) L T (hfn x hx) hL
    (fun r _ => hn r.toNNReal) (by
      intro r hr
      have h := hvol r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      rw [Real.coe_toNNReal r hr.1] at h
      rw [intervalIntegral.integral_of_le hr.1]
      exact h)
  have hT := hgr T ⟨T.coe_nonneg,le_rfl⟩
  have he (ω) : min T (q ω) = q ω := min_eq_right (appendixCompactExit_le K S.Y T ω)
  simpa only [Real.toNNReal_coe,D,U,he] using And.intro (hi T) hT

/-- The physical potential has a chart-independent stopped first-moment bound
for every retained actual compact solution, on the supplied Brownian basis. -/
theorem AppendixMaximalLocalSDE.stopped_lyapunov_expectation
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    (hI : D.interval = Ioi 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {n : ℕ} {rate x : Row n} (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    (S : AppendixMaximalLocalSDE D rate x B hB ℱ hBa hind)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (k : ℕ) (T : Time) :
    let q := appendixCompactExit (appendixCompactChart n (S.k₀+k)) (S.system k).Y T
    Integrable (fun ω => appendixLyapunov D rate ((S.system k).Y (q ω) ω)) P ∧
      (∫ ω, appendixLyapunov D rate ((S.system k).Y (q ω) ω) ∂P) ≤
        appendixLyapunov D rate x*Real.exp ((n:ℝ)*T) := by
  dsimp only
  let K := appendixCompactChart n (S.k₀+k)
  let q := appendixCompactExit K (S.system k).Y T
  have hK := isCompact_appendixCompactChart n (S.k₀+k)
  have hKP : K ⊆ positiveChamber n := appendixCompactChart_subset_positiveChamber n (S.k₀+k)
  have hKU : K ⊆ appendixRegularDomain D rate := hKP.trans
    (hD.positiveChamber_subset_appendixRegularDomain hI hentrance rate horder hr)
  obtain ⟨f,C₁,C₂,hf,h₁,h₂,hmatch⟩ := hD.exists_appendixLyapunov_itoTest hI rate hr hK hKU
  have hb (y : Row n) (hy : y ∈ K) := hD.appendixLyapunov_bounds hAO hI rate y horder hr
    (show y ∈ orderedIn D.interval n from ⟨fun i => hI ▸ (hKP hy).1 i,(hKP hy).2⟩)
  have hfn : ∀ y ∈ K, 0 ≤ f y := by
    intro y hy
    rw [(hmatch y hy).1]
    exact zero_le_one.trans ((hb y hy).1.1.trans (hb y hy).1.2)
  have hgen : ∀ y ∈ K, appendixItoGenerator (appendixSingularDrift D rate)
      (appendixDiffusionCoefficient D) f y ≤ (n:ℝ)*f y := by
    intro y hy
    rw [(hmatch y hy).2,(hmatch y hy).1]
    exact mul_le_mul_of_nonneg_left (hb y hy).1.2 (Nat.cast_nonneg n)
  have he := (S.system k).stopped_test_expectation hK (S.initial_all_charts k)
    hcross hjoint f hf C₁ C₂ h₁ h₂ n (Nat.cast_nonneg n) hfn hgen T
  have hstay : ∀ᵐ ω ∂P, (S.system k).Y (q ω) ω ∈ K := by
    filter_upwards [(S.system k).solution.2.1,(S.system k).solution.2.2.2.1] with ω hc hzero
    exact appendixCompactExit_prefix K hK.isClosed (S.system k).Y T ω hc
      (by rw [hzero]; exact S.initial_all_charts k) _ le_rfl
  have heq : (fun ω => f ((S.system k).Y (q ω) ω)) =ᵐ[P]
      (fun ω => appendixLyapunov D rate ((S.system k).Y (q ω) ω)) :=
    hstay.mono (fun ω hy => (hmatch _ hy).1)
  refine ⟨he.1.congr heq,?_⟩
  rw [← integral_congr_ae heq,← (hmatch x (S.initial_all_charts k)).1]
  exact he.2

end MatrixBMDrift
