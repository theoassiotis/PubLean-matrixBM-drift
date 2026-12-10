module

public import MatrixBMDrift.BesqKilledDualCompletion

/-! Compact-test martingales for the actual zero-absorbed source path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

theorem constructed_absorbed_test_martingale {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ Ioi 0) :
    (∀ t, Integrable (interiorTestCompensator a b f (zeroAbsorbedPath X) t) constructedScalarMeasure) ∧
    ∀ s t A, s ≤ t → MeasurableSet[constructedScalarFiltration s] A →
      (∫ ω in A, interiorTestCompensator a b f (zeroAbsorbedPath X) t ω ∂constructedScalarMeasure) =
      ∫ ω in A, interiorTestCompensator a b f (zeroAbsorbedPath X) s ω ∂constructedScalarMeasure := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hddf : Continuous (deriv (deriv f)) := by
    simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
      using hf2.continuous_iteratedDeriv' 2
  obtain ⟨Cf,hfB⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨C₁,h₁⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hdf hK.deriv
  obtain ⟨C₂,h₂⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hddf hK.deriv.deriv
  obtain ⟨hg,hgK,hgsupp⟩ := ScalarStartLaw.scalarGenerator_continuous_compactSupport R hf2 hK hKI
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
  have hF0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hKI h))
  have hG0 : scalarDiffusionGenerator a b f 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0)
      (hKI (hgsupp h)))
  have hTend (t : Time) : ∀ᵐ ω ∂constructedScalarMeasure,
      Tendsto (fun n => G n t ω) atTop
        (𝓝 (interiorTestCompensator a b f (zeroAbsorbedPath X) t ω)) := by
    filter_upwards [X.consistency_event,X.path_prefix] with ω hC hp
    have hCut (g : ℝ → ℝ) (hg0 : g 0 = 0) (u : Time) :
        Tendsto (fun n => scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time))
          X.path g u ω) atTop (𝓝 (g (zeroAbsorbedPath X u ω))) := by
      apply tendsto_const_nhds.congr'
      by_cases hu : (u : WithTop Time) < X.lifetime ω
      · obtain ⟨N,hN⟩ := (X.clock_lt_lifetime_coverage ω u).mp hu
        filter_upwards [eventually_ge_atTop N] with n hn
        have hun : u < X.clock n ω := hN.trans_le (hC N n hn).1
        simp only [scalarLifetimeCutoff,WithTop.coe_lt_coe,hun,ite_true,
          zeroAbsorbedPath,ite_eq_left hu]
      · apply Eventually.of_forall
        intro n
        have hun : ¬ u < X.clock n ω := fun h =>
          hu ((X.clock_lt_lifetime_coverage ω u).mpr ⟨n,h⟩)
        simp only [scalarLifetimeCutoff,WithTop.coe_lt_coe,hun,ite_false,
          zeroAbsorbedPath,ite_eq_right hu,hg0]
    obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
    obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers t
    have hGEq : ∀ᶠ n : ℕ in atTop, G n t ω =
        scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path f t ω - f x -
          ∫ q in Ioc (0 : ℝ) (t : ℝ),
            scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path
              (scalarDiffusionGenerator a b f) q.toNNReal ω := by
      filter_upwards [eventually_ge_atTop (max N M)] with n hn
      have hKn := hN n ((le_max_left N M).trans hn)
      have hTn := hM.trans_le (scalarInteriorHorizon_monotone ((le_max_right N M).trans hn))
      have hTouch (hclock : X.clock n ω ≤ t) :
          (X.prefix_data n).path (X.clock n ω) ω = E.lower n ∨
            (X.prefix_data n).path (X.clock n ω) ω = E.upper n := by
        have h := boundedClosedExitTime_touch
          (scalarInteriorSensor (X.prefix_data n).path (E.lower n) (E.upper n))
          (scalarInteriorHorizon n) ω
          (scalarInteriorSensor_continuous _ _ _ ω ((X.prefix_data n).continuous_path ω))
          (show X.clock n ω < scalarInteriorHorizon n from hclock.trans_lt hTn)
        have hb := (X.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n)
          (E.lower_initial n) (E.upper_initial n) ω (t := X.clock n ω) le_rfl
        change min ((X.prefix_data n).path (X.clock n ω) ω-E.lower n)
          (E.upper n-(X.prefix_data n).path (X.clock n ω) ω) ≤ 0 at h
        rcases min_le_iff.mp h with hl | hu
        · exact Or.inl (le_antisymm (by linarith) hb.1)
        · exact Or.inr (le_antisymm hb.2 (by linarith))
      have hTerminal : f ((X.prefix_data n).path (τ n t ω) ω) =
          scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path f t ω := by
        by_cases hs : t < X.clock n ω
        · simp only [τ,min_eq_left hs.le,scalarLifetimeCutoff,WithTop.coe_lt_coe,hs,ite_true]
          exact congrArg f (hp n t hs.le).symm
        · have hclock := le_of_not_gt hs
          simp only [τ,min_eq_right hclock,scalarLifetimeCutoff,WithTop.coe_lt_coe,hs,ite_false]
          apply image_eq_zero_of_notMem_tsupport
          intro h
          have hi := hKn h
          rcases hTouch hclock with hl | hu
          · exact (lt_irrefl _) (hl ▸ hi.1)
          · exact (lt_irrefl _) (hu ▸ hi.2)
      have hOcc : (∫ q in Ioc (0 : ℝ) (t : ℝ),
          scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path
            (scalarDiffusionGenerator a b f) q.toNNReal ω) =
          ∫ q in Ioc (0 : ℝ) (τ n t ω : ℝ),
            scalarDiffusionGenerator a b f ((X.prefix_data n).path q.toNNReal ω) := by
        simp only [scalarLifetimeCutoff,WithTop.coe_lt_coe]
        refine (ScalarStartLaw.integral_strict_occupation_eq_stopped
          (fun u => X.path u ω) (scalarDiffusionGenerator a b f) t (X.clock n ω)).trans ?_
        apply setIntegral_congr_fun measurableSet_Ioc
        intro q hq
        have hqc : q.toNNReal ≤ X.clock n ω :=
          (Real.toNNReal_le_iff_le_coe.mpr hq.2).trans (min_le_right _ _)
        exact congrArg (scalarDiffusionGenerator a b f) (hp n q.toNNReal hqc)
      dsimp only [G]
      rw [hTerminal,hOcc]
    have hInt : Tendsto (fun n => ∫ q in Ioc (0 : ℝ) (t : ℝ),
        scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path
          (scalarDiffusionGenerator a b f) q.toNNReal ω) atTop
        (𝓝 (∫ q in Ioc (0 : ℝ) (t : ℝ),
          scalarDiffusionGenerator a b f (zeroAbsorbedPath X q.toNNReal ω))) := by
      let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
      let : IsFiniteMeasure μ := ⟨by
        dsimp only [μ]
        rw [Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top⟩
      apply tendsto_integral_of_dominated_convergence (fun _ => (Cg : ℝ))
      · intro n
        have hmOcc : Measurable (fun p : ℝ × ConstructedScalarSample =>
            scalarLifetimeCutoff (fun η => (X.clock n η : WithTop Time)) X.path
              (scalarDiffusionGenerator a b f) p.1.toNNReal p.2) :=
          ScalarStartLaw.measurable_occupation_integrand X.path_joint_measurable
            (X.clock_isStoppingTime n).measurable' hg.measurable
        exact (hmOcc.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        apply ae_of_all _
        intro q
        unfold scalarLifetimeCutoff
        split_ifs
        · exact hgB _
        · simpa only [norm_zero] using Cg.coe_nonneg
      · exact ae_of_all _ fun q => hCut _ hG0 q.toNNReal
    have hh := ((hCut f hF0 t).sub_const (f x)).sub hInt
    have h0 : zeroAbsorbedPath X 0 ω = x := zeroAbsorbedPath_initial X ω
    simpa only [interiorTestCompensator,h0] using hh.congr' (hGEq.mono fun n hn => hn.symm)
  have hVI (t : Time) : Integrable (interiorTestCompensator a b f (zeroAbsorbedPath X) t) constructedScalarMeasure := by
    have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hGI n t).aestronglyMeasurable) (hTend t)
    apply Integrable.of_bound hm (2*(Cf:ℝ)+(Cg:ℝ)*(t:ℝ))
    filter_upwards [hTend t] with ω hω
    exact le_of_tendsto (hω.norm) (Eventually.of_forall fun n => hBound n t ω)
  refine ⟨hVI,?_⟩
  intro s t A hst hA
  have hLim : Tendsto (fun n => ∫ ω in A, G n t ω-G n s ω ∂constructedScalarMeasure) atTop
      (𝓝 (∫ ω in A, interiorTestCompensator a b f (zeroAbsorbedPath X) t ω-
        interiorTestCompensator a b f (zeroAbsorbedPath X) s ω ∂constructedScalarMeasure)) := by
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


theorem solvesDiffusionMartingaleProblem_absorbed_canonical
    {a b : ℝ → ℝ} {x : ℝ} {E : ScalarInteriorExhaustion (Ioi 0) x}
    (X : ConstructedBesqInteriorFamily a b E) (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (V : ConstructedScalarSample → RealPath) (hm : Measurable V)
    (heq : ∀ᵐ ω ∂constructedScalarMeasure, ∀ t, (V ω).val t = zeroAbsorbedPath X t ω) :
    SolvesDiffusionMartingaleProblem (Ioi 0) a b (constructedScalarMeasure.map V) := by
  intro f hf hK hKI
  have hSrc := constructed_absorbed_test_martingale X R hf hK hKI
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hG : Continuous (diffusionGenerator a b f) := by
    rw [diffusionGenerator_eq_scalarGenerator]
    exact (ScalarStartLaw.scalarGenerator_continuous_compactSupport R hf2 hK hKI).1
  have hM (t : Time) : StronglyMeasurable (diffusionTestCompensator a b f t) :=
    (stronglyMeasurable_diffusionTestCompensator a b f hf.continuous hG t).mono (diffusionPathHistory.le t)
  have hMatch (t : Time) : (fun ω => diffusionTestCompensator a b f t (V ω)) =ᵐ[constructedScalarMeasure]
      interiorTestCompensator a b f (zeroAbsorbedPath X) t := by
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
    let AX := (fun ω (r : Iic s) => zeroAbsorbedPath X r ω) ⁻¹' U
    have hAX : MeasurableSet[constructedScalarFiltration s] AX := by
      let : MeasurableSpace ConstructedScalarSample := constructedScalarFiltration s
      apply (Measurable.of_eval (fun r : Iic s => ?_)) hU
      exact (zeroAbsorbedPath_adapted X r.1).mono (constructedScalarFiltration.mono r.2) le_rfl
    have hAA : V ⁻¹' ((fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U) =ᵐ[constructedScalarMeasure] AX := by
      filter_upwards [heq] with ω hh
      have he : (fun r : Iic s => (V ω).val r) = fun r : Iic s => zeroAbsorbedPath X r ω := funext fun r => hh r
      change ((fun r : Iic s => (V ω).val r) ∈ U) = ((fun r : Iic s => zeroAbsorbedPath X r ω) ∈ U)
      rw [he]
    have hTr (v : Time) : (∫ w in (fun w : RealPath => fun r : Iic s => w.val r) ⁻¹' U,
        diffusionTestCompensator a b f v w ∂constructedScalarMeasure.map V) =
        ∫ ω in AX, interiorTestCompensator a b f (zeroAbsorbedPath X) v ω ∂constructedScalarMeasure := by
      rw [Measure.restrict_map hm hAm, integral_map hm.aemeasurable (hM v).aestronglyMeasurable,
        Measure.restrict_congr_set hAA]
      exact integral_congr_ae (ae_restrict_of_ae (hMatch v))
    change (∫ w in _, diffusionTestCompensator a b f t w ∂_) =
      ∫ w in _, diffusionTestCompensator a b f s w ∂_
    rw [hTr t,hTr s]
    exact hSrc.2 s t AX hst hAX



/-- An actual lifetime family with zero finite endpoint traces gives the
full canonical continuous absorbed diffusion law and the exact source kernel. -/
theorem exists_constructed_absorbed_canonical_diffusion {a b : ℝ → ℝ} {c : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) c}
    (F : ConstructedBesqLifetimeKernelFamily a b E)
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (x : Ioi (0 : ℝ))
    (hEnd : ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      (F.interior x).lifetime ω = (L : WithTop Time) → (F.interior x).endpoint ω = 0) :
    ∃ L : Measure RealPath, IsProbabilityMeasure L ∧
      (∀ᵐ w ∂L, w.val 0 = x.val ∧ (∀ t, 0 ≤ w.val t) ∧
        ∀ s t, s ≤ t → w.val s = 0 → w.val t = 0) ∧
      HasMarkovLaw L (fun t w => w.val t) (constructedZeroAbsorbedSemigroup F R) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) a b L ∧
      ∀ t, ((L.map (fun w : RealPath => w.val t)).restrict (Ioi 0)) = F.kernel R (x,t) := by
  obtain ⟨V,hm,he,hMarg⟩ := exists_zeroAbsorbed_canonicalPath (F.interior x) R hEnd
  refine ⟨constructedScalarMeasure.map V,inferInstance,
    zeroAbsorbed_canonical_support (F.interior x) V hm he,?_,
    solvesDiffusionMartingaleProblem_absorbed_canonical (F.interior x) R V hm he,hMarg⟩
  apply hasMarkovLaw_map_realPath V hm
  apply (zeroAbsorbedPath_hasMarkovLaw F R x).congr_process
  · intro t
    exact ((measurable_pi_apply t).comp measurable_subtype_coe).comp hm
  · exact he.mono fun ω hh t => (hh t).symm

end MatrixBMDrift
