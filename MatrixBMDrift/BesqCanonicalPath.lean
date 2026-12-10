module

public import MatrixBMDrift.BesqBackwardLaplace
public import MatrixBMDrift.DiffusionMartingaleCutoffs
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkinData
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictSupport
import Mathlib.Tactic

/-! Canonical continuous-path adapters for the constructed interior SDE families. 


-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- A continuous-path version, measurable in the evaluation sigma-algebra,
of an almost surely continuous measurable scalar process. -/
theorem exists_measurable_realPath_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Time → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : ℝ) :
    ∃ V : Ω → RealPath, Measurable V ∧ ∀ᵐ ω ∂P, ∀ t, (V ω).val t = X t ω := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let W : Ω → Time → ℝ := fun ω t => if ω ∈ N then x else X t ω
  have hW (ω : Ω) : Continuous (W ω) := by
    by_cases hh : ω ∈ N
    · simpa only [W,ite_eq_left hh] using (continuous_const : Continuous (fun _ : Time => x))
    · have hhC : Continuous (fun t => X t ω) := by
        by_contra hn
        exact hh (hN hn)
      simpa only [W,ite_eq_right hh] using hhC
  let V : Ω → RealPath := fun ω => ⟨W ω,hW ω⟩
  refine ⟨V,?_,?_⟩
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro t
    change Measurable (fun ω => if ω ∈ N then x else X t ω)
    exact Measurable.ite hNm measurable_const (hm t)
  · have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
      apply ae_iff.mpr
      simpa only [not_not,Set.ofPred_mem_eq] using hN0
    filter_upwards [hNae] with ω hω t
    exact ite_eq_right hω

/-- A common almost-sure equality at all times preserves a natural Markov
law, including events in the full natural past. -/
theorem HasMarkovLaw.congr_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Time → Ω → ℝ} {Q : MarkovSemigroup ℝ}
    (h : HasMarkovLaw P X Q) (hY : ∀ t, Measurable (Y t))
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : HasMarkovLaw P Y Q := by
  refine ⟨h.1,hY,?_⟩
  intro s t A D hA hD
  rw [naturalPast_eq_comap_restriction Y s] at hA
  obtain ⟨U,hU,rfl⟩ := hA
  let AX := (fun ω (u : Iic s) => X u ω) ⁻¹' U
  let AY := (fun ω (u : Iic s) => Y u ω) ⁻¹' U
  have hAX : MeasurableSet[naturalPast X s] AX := by
    rw [naturalPast_eq_comap_restriction]
    exact ⟨U,hU,rfl⟩
  have hAA : AX =ᵐ[P] AY := by
    filter_upwards [heq] with ω hh
    have he : (fun u : Iic s => X u ω) = fun u : Iic s => Y u ω := funext fun u => hh u
    change ((fun u : Iic s => X u ω) ∈ U) = ((fun u : Iic s => Y u ω) ∈ U)
    rw [he]
  have hEvent : AX ∩ X (s+t) ⁻¹' D =ᵐ[P] AY ∩ Y (s+t) ⁻¹' D := by
    filter_upwards [hAA,heq] with ω ha hh
    change (ω ∈ AX ∧ X (s+t) ω ∈ D) = (ω ∈ AY ∧ Y (s+t) ω ∈ D)
    rw [ha,hh]
  change P (AY ∩ Y (s+t) ⁻¹' D) = ∫⁻ ω in AY, Q.kernel t (Y s ω) D ∂P
  rw [← measure_congr hEvent, h.2.2 s t AX D hAX hD, ← Measure.restrict_congr_set hAA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with ω hh
  rw [hh s]

/-- Passing a process to its measurable canonical continuous-path version
preserves the exact natural-filtration Markov law. -/
theorem hasMarkovLaw_map_realPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (V : Ω → RealPath) (hm : Measurable V) {Q : MarkovSemigroup ℝ}
    (h : HasMarkovLaw P (fun t ω => (V ω).val t) Q) :
    HasMarkovLaw (P.map V) (fun t (w : RealPath) => w.val t) Q := by
  have hEval (t : Time) : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  refine ⟨by have := h.1; infer_instance,hEval,?_⟩
  intro s t A D hA hD
  have hAm : MeasurableSet A := naturalPast_le _ hEval s _ hA
  have hPast : MeasurableSet[naturalPast (fun t ω => (V ω).val t) s] (V ⁻¹' A) := by
    rw [naturalPast_eq_comap_restriction] at hA ⊢
    obtain ⟨U,hU,rfl⟩ := hA
    exact ⟨U,hU,rfl⟩
  have hh := h.2.2 s t (V ⁻¹' A) D hPast hD
  rw [Measure.map_apply hm (hAm.inter (hEval (s+t) hD)),
    Measure.restrict_map hm hAm]
  rw [lintegral_map (show Measurable (fun w : RealPath => Q.kernel t (w.val s) D) from
    ((Q.kernel t).measurable_coe hD).comp (hEval s)) hm]
  exact hh

lemma measurableSet_realPath_forall_mem_open {I : Set ℝ} (hI : IsOpen I) :
    MeasurableSet {w : RealPath | ∀ t, w.val t ∈ I} := by
  have h (n : ℕ) : MeasurableSet {w : RealPath | ∀ t : Iic (n : Time), w.val t ∈ I} := by
    let : CompactSpace (Iic (n : Time)) := isCompact_iff_compactSpace.mp (by
      convert (isCompact_Icc : IsCompact (Icc (0 : Time) n)) using 1
      ext t; simp)
    exact measurableSet_forall_mem_open_of_continuous_paths
      (fun (t : Iic (n : Time)) (w : RealPath) => w.val t)
      (fun t => (measurable_pi_apply (t : Time)).comp measurable_subtype_coe)
      (fun w => w.property.comp continuous_subtype_val) hI
  convert MeasurableSet.iInter h using 1
  ext w
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  · exact fun hw n t => hw t
  · intro hw t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact hw n ⟨t,hn.le⟩

/-- Every conservative constructed interior family admits a canonical law
with the same ordinary paths almost surely and with exact state support. -/
theorem exists_constructed_canonicalPath {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤) :
    ∃ V : ConstructedScalarSample → RealPath, Measurable V ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = X.path t ω) ∧
      ∀ᵐ w ∂constructedScalarMeasure.map V, w.val 0 = x ∧ ∀ t, 0 < w.val t := by
  have hc : ∀ᵐ ω ∂constructedScalarMeasure, Continuous (fun t => X.path t ω) := by
    filter_upwards [hAlive,X.path_continuousAt_before_lifetime] with ω hL hp
    exact continuous_iff_continuousAt.mpr fun t => hp t (hL ▸ WithTop.coe_lt_top t)
  obtain ⟨V,hm,heq⟩ := exists_measurable_realPath_version constructedScalarMeasure X.path
    (fun t => ((X.path_adapted t).mono (constructedScalarFiltration.le t)).measurable) hc x
  refine ⟨V,hm,heq,?_⟩
  apply (ae_map_iff hm.aemeasurable ?_).mpr
  · filter_upwards [heq,hAlive,X.path_mem_before_lifetime] with ω he hL hp
    exact ⟨(he 0).trans (X.path_initial ω),fun t => (he t) ▸ hp t (hL ▸ WithTop.coe_lt_top t)⟩
  · apply MeasurableSet.inter
    · exact measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_subtype_coe) measurable_const
    · exact measurableSet_realPath_forall_mem_open isOpen_Ioi

lemma diffusionGenerator_eq_scalarGenerator (a b f : ℝ → ℝ) :
    diffusionGenerator a b f = scalarDiffusionGenerator a b f := by
  funext y
  simp only [diffusionGenerator,scalarDiffusionGenerator,show (2 : ℕ) = 1+1 from rfl,
    iteratedDeriv_succ,iteratedDeriv_zero]

 
def interiorTestCompensator {Ω : Type*} (a b f : ℝ → ℝ) (X : Time → Ω → ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  f (X t ω) - f (X 0 ω) - ∫ q in Ioc (0 : ℝ) (t : ℝ),
    scalarDiffusionGenerator a b f (X q.toNNReal ω)

/-- The genuine prefix Itô martingales give the compact-test martingale
problem for the ordinary conservative constructed process. -/
theorem constructed_interior_test_martingale {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ Ioi 0) :
    (∀ t, Integrable (interiorTestCompensator a b f X.path t) constructedScalarMeasure) ∧
    ∀ s t A, s ≤ t → MeasurableSet[constructedScalarFiltration s] A →
      (∫ ω in A, interiorTestCompensator a b f X.path t ω ∂constructedScalarMeasure) =
      ∫ ω in A, interiorTestCompensator a b f X.path s ω ∂constructedScalarMeasure := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hddf : Continuous (deriv (deriv f)) := by
    simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
      using hf2.continuous_iteratedDeriv' 2
  obtain ⟨Cf,hfB⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨C₁,h₁⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hdf hK.deriv
  obtain ⟨C₂,h₂⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hddf hK.deriv.deriv
  obtain ⟨hg,hgK,_⟩ := ScalarStartLaw.scalarGenerator_continuous_compactSupport R hf2 hK hKI
  obtain ⟨Cg,hgB⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hg hgK
  choose M hMm hMc hM0 hRep using fun n =>
    (X.prefix_data n).exit_ito_representation (X.noise_cap n) (X.noise_bound n)
      (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
      (fun y hy => (R.positive y (E.inside n hy)).le) f hf2 C₁ C₂ h₁
      (fun y => by simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using h₂ y)
  let τ := fun n t ω => min t (X.clock n ω)
  let G := fun n t ω => f ((X.prefix_data n).path (τ n t ω) ω) - f x -
    ∫ q in Ioc (0 : ℝ) (τ n t ω : ℝ),
      scalarDiffusionGenerator a b f ((X.prefix_data n).path q.toNNReal ω)
  have hGM (n : ℕ) : ∀ᵐ ω ∂constructedScalarMeasure, ∀ t, G n t ω = M n (τ n t ω) ω := by
    filter_upwards [hRep n] with ω hh t
    have h := hh (τ n t ω) (min_le_right _ _)
    dsimp only [G]
    linarith only [h]
  have hMean (n : ℕ) (s t : Time) (hst : s ≤ t) (A : Set ConstructedScalarSample)
      (hA : MeasurableSet[constructedScalarFiltration s] A) :
      Integrable (fun ω => G n t ω-G n s ω) constructedScalarMeasure ∧
      (∫ ω in A, G n t ω-G n s ω ∂constructedScalarMeasure) = 0 := by
    have h := continuous_martingale_closed_exit_prefix_setIntegral_increment_zero
      constructedScalarFiltration
      (scalarInteriorSensor (X.prefix_data n).path (E.lower n) (E.upper n))
      (scalarInteriorSensor_adapted _ _ _ _ (X.prefix_data n).adapted)
      (ae_of_all _ fun ω => scalarInteriorSensor_continuous _ _ _ ω ((X.prefix_data n).continuous_path ω))
      (M n) (hMm n) (hMc n) (scalarInteriorHorizon n) s t hst A hA
    have he : (fun ω => G n t ω-G n s ω) =ᵐ[constructedScalarMeasure]
        (fun ω => M n (τ n t ω) ω-M n (τ n s ω) ω) := by
      filter_upwards [hGM n] with ω hh
      rw [hh t,hh s]
    exact ⟨h.1.congr he.symm,(integral_congr_ae (ae_restrict_of_ae he)).trans h.2⟩
  have hGI (n : ℕ) (t : Time) : Integrable (G n t) constructedScalarMeasure := by
    have h := (hMean n 0 t bot_le univ MeasurableSet.univ).1
    apply h.congr
    exact ae_of_all _ fun ω => by simp [G,τ,(X.prefix_data n).initial]
  have hBound (n : ℕ) (t : Time) (ω : ConstructedScalarSample) :
      ‖G n t ω‖ ≤ 2*(Cf:ℝ)+(Cg:ℝ)*(t:ℝ) := by
    have hInt : ‖∫ q in Ioc (0 : ℝ) (τ n t ω : ℝ),
        scalarDiffusionGenerator a b f ((X.prefix_data n).path q.toNNReal ω)‖ ≤ (Cg:ℝ)*(t:ℝ) := by
      rw [← intervalIntegral.integral_of_le (τ n t ω).coe_nonneg]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun q _ => hgB _)).trans (by
        rw [sub_zero,abs_of_nonneg (τ n t ω).coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left t (X.clock n ω)) Cg.coe_nonneg)
    exact (norm_sub_le _ _).trans (by
      have hF := (norm_sub_le (f ((X.prefix_data n).path (τ n t ω) ω)) (f x)).trans
        (add_le_add (hfB _) (hfB x))
      linarith)
  have hTend (t : Time) : ∀ᵐ ω ∂constructedScalarMeasure,
      Tendsto (fun n => G n t ω) atTop (𝓝 (interiorTestCompensator a b f X.path t ω)) := by
    filter_upwards [X.consistency_event,hAlive,X.path_prefix] with ω hC hL hp
    obtain ⟨N,hN⟩ := (X.clock_lt_lifetime_coverage ω t).mp (hL ▸ WithTop.coe_lt_top t)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc := hN.trans_le (hC N n hn).1
    dsimp only [G,τ,interiorTestCompensator]
    rw [min_eq_left hc.le,← hp n t hc.le,X.path_initial]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q hq
    dsimp only
    rw [← hp n q.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hc.le)]
  have hVI (t : Time) : Integrable (interiorTestCompensator a b f X.path t) constructedScalarMeasure := by
    have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hGI n t).aestronglyMeasurable) (hTend t)
    apply Integrable.of_bound hm (2*(Cf:ℝ)+(Cg:ℝ)*(t:ℝ))
    filter_upwards [hTend t] with ω hω
    exact le_of_tendsto (hω.norm) (Eventually.of_forall fun n => hBound n t ω)
  refine ⟨hVI,?_⟩
  intro s t A hst hA
  have hLim : Tendsto (fun n => ∫ ω in A, G n t ω-G n s ω ∂constructedScalarMeasure) atTop
      (𝓝 (∫ ω in A, interiorTestCompensator a b f X.path t ω-
        interiorTestCompensator a b f X.path s ω ∂constructedScalarMeasure)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun _ => (2*(Cf:ℝ)+(Cg:ℝ)*(t:ℝ))+(2*(Cf:ℝ)+(Cg:ℝ)*(s:ℝ)))
    · exact fun n => (hMean n s t hst A hA).1.integrableOn.aestronglyMeasurable
    · exact integrableOn_const (measure_lt_top constructedScalarMeasure A).ne
    · exact fun n => ae_of_all _ fun ω => (norm_sub_le _ _).trans
        (add_le_add (hBound n t ω) (hBound n s ω))
    · filter_upwards [ae_restrict_of_ae (hTend t),ae_restrict_of_ae (hTend s)] with ω ht hs
      exact ht.sub hs
  have heq : (fun n => ∫ ω in A, G n t ω-G n s ω ∂constructedScalarMeasure) = fun _ => (0:ℝ) :=
    funext fun n => (hMean n s t hst A hA).2
  rw [heq] at hLim
  have hz := tendsto_nhds_unique hLim tendsto_const_nhds
  rw [integral_sub (hVI t).integrableOn (hVI s).integrableOn] at hz
  linarith only [hz]



theorem solvesDiffusionMartingaleProblem_constructed_canonical
    {a b : ℝ → ℝ} {x : ℝ} {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily a b E) (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (V : ConstructedScalarSample → RealPath) (hm : Measurable V)
    (heq : ∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = X.path t ω) :
    SolvesDiffusionMartingaleProblem (Ioi 0) a b (constructedScalarMeasure.map V) := by
  intro f hf hK hKI
  have hSrc := constructed_interior_test_martingale X R hAlive hf hK hKI
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hG : Continuous (diffusionGenerator a b f) := by
    rw [diffusionGenerator_eq_scalarGenerator]
    exact (ScalarStartLaw.scalarGenerator_continuous_compactSupport R hf2 hK hKI).1
  have hM (t : Time) : StronglyMeasurable (diffusionTestCompensator a b f t) :=
    (stronglyMeasurable_diffusionTestCompensator a b f hf.continuous hG t).mono (diffusionPathHistory.le t)
  have hMatch (t : Time) : (fun ω => diffusionTestCompensator a b f t (V ω)) =ᵐ[constructedScalarMeasure]
      interiorTestCompensator a b f X.path t := by
    filter_upwards [heq] with ω hh
    dsimp only [diffusionTestCompensator,interiorTestCompensator]
    rw [hh t,hh 0,intervalIntegral.integral_of_le t.coe_nonneg,diffusionGenerator_eq_scalarGenerator]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q _
    dsimp only
    rw [hh q.toNNReal]
  refine ⟨?_,?_⟩
  · intro t
    apply (integrable_map_measure (hM t).aestronglyMeasurable hm.aemeasurable).mpr
    exact (hSrc.1 t).congr (hMatch t).symm
  · intro s t A hst hA
    have hEval (r : Time) : Measurable (fun w : RealPath => w.val r) :=
      (measurable_pi_apply r).comp measurable_subtype_coe
    have hAm : MeasurableSet A := naturalPast_le _ hEval s _ hA
    rw [naturalPast_eq_comap_restriction] at hA
    obtain ⟨U,hU,rfl⟩ := hA
    let AX := (fun ω (r : Iic s) => X.path r ω) ⁻¹' U
    have hAX : MeasurableSet[constructedScalarFiltration s] AX := by
      let : MeasurableSpace ConstructedScalarSample := constructedScalarFiltration s
      apply (Measurable.of_eval (fun r : Iic s => ?_)) hU
      exact (X.path_adapted r.1).measurable.mono (constructedScalarFiltration.mono r.2) le_rfl
    have hAA : V ⁻¹' ((fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U) =ᵐ[constructedScalarMeasure] AX := by
      filter_upwards [heq] with ω hh
      have he : (fun r : Iic s => (V ω).val r) = fun r : Iic s => X.path r ω := funext fun r => hh r
      change ((fun r : Iic s => (V ω).val r) ∈ U) = ((fun r : Iic s => X.path r ω) ∈ U)
      rw [he]
    have hTr (v : Time) : (∫ w in (fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U,
        diffusionTestCompensator a b f v w ∂constructedScalarMeasure.map V) =
        ∫ ω in AX, interiorTestCompensator a b f X.path v ω ∂constructedScalarMeasure := by
      rw [Measure.restrict_map hm hAm, integral_map hm.aemeasurable (hM v).aestronglyMeasurable,
        Measure.restrict_congr_set hAA]
      exact integral_congr_ae (ae_restrict_of_ae (hMatch v))
    change (∫ w in _, diffusionTestCompensator a b f t w ∂_) =
      ∫ w in _, diffusionTestCompensator a b f s w ∂_
    rw [hTr t,hTr s]
    exact hSrc.2 s t AX hst hAX

/-- A generic actual interior source family, together with any proved
ordinary Markov law, supplies a canonical continuous diffusion law with
initial point, strict positivity, exact Markov law, and martingale problem. -/
theorem exists_constructed_canonical_diffusion {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (Q : MarkovSemigroup ℝ) (hMarkov : HasMarkovLaw constructedScalarMeasure X.path Q) :
    ∃ V : ConstructedScalarSample → RealPath, Measurable V ∧
      (∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = X.path t ω) ∧
      (∀ᵐ w ∂constructedScalarMeasure.map V, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
      HasMarkovLaw (constructedScalarMeasure.map V) (fun t w => w.val t) Q ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) a b (constructedScalarMeasure.map V) := by
  obtain ⟨V,hm,heq,hSupport⟩ := exists_constructed_canonicalPath X hAlive
  refine ⟨V,hm,heq,hSupport,?_,solvesDiffusionMartingaleProblem_constructed_canonical X R hAlive V hm heq⟩
  apply hasMarkovLaw_map_realPath V hm
  apply hMarkov.congr_process
  · exact fun t => ((measurable_pi_apply t).comp measurable_subtype_coe).comp hm
  · exact heq.mono fun ω hh t => (hh t).symm

/-- The canonical law form used when assembling an actual diffusion family. -/
theorem exists_constructed_canonical_law {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hAlive : ∀ᵐ ω ∂constructedScalarMeasure, X.lifetime ω = ⊤)
    (Q : MarkovSemigroup ℝ) (hMarkov : HasMarkovLaw constructedScalarMeasure X.path Q) :
    ∃ P : Measure RealPath, IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
      HasMarkovLaw P (fun t w => w.val t) Q ∧ SolvesDiffusionMartingaleProblem (Ioi 0) a b P := by
  obtain ⟨V,hm,heq,hs,hM,hMP⟩ := exists_constructed_canonical_diffusion X R hAlive Q hMarkov
  exact ⟨constructedScalarMeasure.map V,inferInstance,hs,hM,hMP⟩



theorem exists_besq_canonical_law {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    ∃ P : Measure RealPath, IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
      HasMarkovLaw P (fun t w => w.val t) (besqMarkovSemigroup ν hν) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y) (fun _ => 2*(ν+1)) P := by
  obtain ⟨E,X,ha,h0,hAlive,hPath⟩ := exists_besq_conservative_interior_family hν hx
  exact exists_constructed_canonical_law X (besq_regularOn ν) hAlive (besqMarkovSemigroup ν hν)
    (hasMarkovLaw_besqInteriorFamily hν X hAlive)

end MatrixBMDrift
