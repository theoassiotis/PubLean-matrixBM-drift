module

public import MatrixBMDrift.WideBesqZeroPathMarkov
public import MatrixBMDrift.BesqInteriorConditioning
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace MatrixBMDrift

private theorem integrable_of_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

/-- The full-past Markov property also holds for every bounded real test. -/
theorem HasMarkovLaw.setIntegral_transition_bounded {P : Measure RealPath}
    {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    {s t : Time} (hst : s ≤ t) (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun t (w : RealPath) => w.val t) s] A)
    {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    (∫ w in A, f (w.val t) ∂P) =
      ∫ w in A, (∫ y, f y ∂K.kernel (t-s) (w.val s)) ∂P := by
  letI := hP.1
  letI := K.isMarkov (t-s)
  let μ := (P.restrict A).map (fun w => w.val s)
  have hfi : Integrable (fun p : ℝ × ℝ => f p.2) (μ ⊗ₘ K.kernel (t-s)) :=
    integrable_of_measurable_bounded _ (hf.comp measurable_snd) C (fun p => hC p.2)
  rw [← integral_map (hP.2.1 t).aemeasurable hf.aestronglyMeasurable,
    hP.restrict_map_eq_bind hst A hA,
    ← Measure.snd_compProd,Measure.snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hfi,
    integral_map (hP.2.1 s).aemeasurable hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable]

/-- Bounded continuous occupations can be integrated in either order. -/
theorem integral_path_occupation_swap {P : Measure RealPath} [IsFiniteMeasure P]
    (G : ℝ → ℝ) (hG : Continuous G) (C : ℝ) (hC : ∀ x, ‖G x‖ ≤ C)
    (s t : ℝ) :
    (∫ w : RealPath, (∫ r in s..t, G (w.val r.toNNReal)) ∂P) =
      ∫ r in s..t, (∫ w, G (w.val r.toNNReal) ∂P) := by
  have hm : Measurable (fun p : RealPath × ℝ => G (p.1.val p.2.toNNReal)) := by
    apply (measurable_uncurry_of_continuous_of_measurable
      (fun w : RealPath => hG.comp (w.property.comp continuous_real_toNNReal))
      (fun r : ℝ => hG.measurable.comp
        ((measurable_pi_apply r.toNNReal).comp measurable_subtype_coe))).comp measurable_swap
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc s t)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hi : Integrable (fun p : RealPath × ℝ => G (p.1.val p.2.toNNReal))
      (P.prod ((volume : Measure ℝ).restrict (uIoc s t))) :=
    integrable_of_measurable_bounded _ hm C (fun p => hC _)
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [integral_smul, integral_integral_swap hi]

/-- A genuine positive-start martingale problem determines the bounded
semigroup Dynkin identity; the time occupation is justified by Fubini. -/
theorem semigroup_dynkin_of_pathLaw {P : Measure RealPath} {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    {x : ℝ} (hinit : ∀ᵐ w ∂P, w.val 0 = x)
    {a b f : ℝ → ℝ} (hMP : HasDiffusionTestMartingaleIdentities P a b f)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f))
    (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf)
    (hGB : ∀ y, ‖diffusionGenerator a b f y‖ ≤ Cg) (t : Time) :
    (∫ y, f y ∂K.kernel t x) = f x +
      ∫ r in (0 : ℝ)..(t : ℝ), (∫ y, diffusionGenerator a b f y ∂K.kernel r.toNNReal x) := by
  letI := hP.1
  have hfit (u : Time) : Integrable (fun w : RealPath => f (w.val u)) P :=
    integrable_of_measurable_bounded P (hf.measurable.comp (hP.2.1 u)) Cf (fun w => hfB _)
  have hocc : Integrable (fun w : RealPath => ∫ r in (0 : ℝ)..(t : ℝ),
      diffusionGenerator a b f (w.val r.toNNReal)) P := by
    apply ((hfit t).sub (hfit 0) |>.sub (hMP.1 t)).congr
    exact ae_of_all _ fun w => by simp only [Pi.sub_apply,diffusionTestCompensator]; ring
  have hh := hMP.2 0 t univ bot_le MeasurableSet.univ
  simp only [Measure.restrict_univ,diffusionTestCompensator,NNReal.coe_zero,
    intervalIntegral.integral_same,sub_self,sub_zero,integral_zero] at hh
  rw [integral_sub (f := fun w : RealPath => f (w.val t)-f (w.val 0))
      (g := fun w => ∫ r in (0 : ℝ)..(t : ℝ), diffusionGenerator a b f (w.val r.toNNReal))
      ((hfit t).sub (hfit 0)) hocc,
    integral_sub (f := fun w : RealPath => f (w.val t))
      (g := fun w => f (w.val 0)) (hfit t) (hfit 0)] at hh
  have hi : (∫ w, f (w.val 0) ∂P) = f x := integral_eq_const (hinit.mono fun w hw => congrArg f hw)
  rw [hi,integral_path_occupation_swap _ hG Cg hGB] at hh
  have hmap (u : Time) (F : ℝ → ℝ) (hF : Continuous F) :
      (∫ w, F (w.val u) ∂P) = ∫ y, F y ∂K.kernel u x := by
    rw [← integral_map (hP.2.1 u).aemeasurable hF.aestronglyMeasurable,
      hP.map_eq_kernel hinit u]
  rw [hmap t f hf] at hh
  have heq : (fun r : ℝ => ∫ w, diffusionGenerator a b f (w.val r.toNNReal) ∂P) =
      fun r : ℝ => ∫ y, diffusionGenerator a b f y ∂K.kernel r.toNNReal x :=
    funext fun r => hmap r.toNNReal _ hG
  rw [heq] at hh
  linarith

/-- Continuity in elapsed time of bounded continuous semigroup tests follows
from an actual continuous-path law, including the value at elapsed time zero. -/
theorem continuous_kernel_integral_of_pathLaw {P : Measure RealPath} {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    {x : ℝ} (hinit : ∀ᵐ w ∂P, w.val 0 = x)
    (G : ℝ → ℝ) (hG : Continuous G) (C : ℝ) (hGB : ∀ y, ‖G y‖ ≤ C) :
    Continuous (fun t : Time => ∫ y, G y ∂K.kernel t x) := by
  letI := hP.1
  have heq : (fun t : Time => ∫ y, G y ∂K.kernel t x) =
      fun t : Time => ∫ w : RealPath, G (w.val t) ∂P := by
    funext t
    rw [← hP.map_eq_kernel hinit t,
      integral_map (hP.2.1 t).aemeasurable hG.aestronglyMeasurable]
  rw [heq]
  exact continuous_of_dominated
    (fun t => (hG.measurable.comp (hP.2.1 t)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun w => hGB _)
    (integrable_const C) (ae_of_all _ fun w => hG.comp w.property)

theorem diffusionTestCompensator_norm_le {a b f : ℝ → ℝ}
    (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf)
    (hGB : ∀ y, ‖diffusionGenerator a b f y‖ ≤ Cg) (t : Time) (w : RealPath) :
    ‖diffusionTestCompensator a b f t w‖ ≤ 2*Cf+Cg*(t : ℝ) := by
  have hInt : ‖∫ r in (0 : ℝ)..(t : ℝ), diffusionGenerator a b f (w.val r.toNNReal)‖ ≤
      Cg*(t : ℝ) := by
    simpa only [sub_zero,abs_of_nonneg t.coe_nonneg] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (fun r _ => hGB (w.val r.toNNReal))
  unfold diffusionTestCompensator
  have hF := (norm_sub_le (f (w.val t)) (f (w.val 0))).trans (add_le_add (hfB _) (hfB _))
  exact (norm_sub_le _ _).trans (by linarith)

/-- Entrance time zero is recovered from the interior martingale identities
by bounded convergence of continuous compact-test compensators. -/
theorem test_martingale_of_positive_times {P : Measure RealPath} [IsProbabilityMeasure P]
    {a b f : ℝ → ℝ} (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f))
    (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf)
    (hGB : ∀ y, ‖diffusionGenerator a b f y‖ ≤ Cg)
    (hM : ∀ (s t : Time) (A : Set RealPath), 0 < s → s ≤ t →
      MeasurableSet[naturalPast (fun u (w : RealPath) => w.val u) s] A →
      ∫ w in A, diffusionTestCompensator a b f t w ∂P =
        ∫ w in A, diffusionTestCompensator a b f s w ∂P) :
    HasDiffusionTestMartingaleIdentities P a b f := by
  have hMi (t : Time) : Integrable (diffusionTestCompensator a b f t) P :=
    Integrable.of_bound
      ((stronglyMeasurable_diffusionTestCompensator a b f hf hG t).mono
        (diffusionPathHistory.le t)).aestronglyMeasurable (2*Cf+Cg*(t : ℝ))
      (ae_of_all _ (diffusionTestCompensator_norm_le Cf Cg hfB hGB t))
  refine ⟨hMi,?_⟩
  intro s t A hst hA
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs | hs
  · subst s
    by_cases ht : t = 0
    · subst t; rfl
    have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
    let u (n : ℕ) : Time := t * (1/(n+1 : Time))
    have hu0 (n : ℕ) : 0 < u n := by dsimp only [u]; positivity
    have hut (n : ℕ) : u n ≤ t := by
      dsimp only [u]
      apply mul_le_of_le_one_right t.property
      exact (div_le_one₀ (by positivity : (0 : Time) < n+1)).mpr
        (le_add_of_nonneg_left (show (0 : Time) ≤ n from bot_le))
    have hu : Tendsto u atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1/(n+1 : Time)) atTop (𝓝 0))
    have hMA (n : ℕ) : MeasurableSet[naturalPast (fun u (w : RealPath) => w.val u) (u n)] A := by
      have hmono : naturalPast (fun u (w : RealPath) => w.val u) 0 ≤
          naturalPast (fun u (w : RealPath) => w.val u) (u n) :=
        iSup_le fun (r : Iic (0 : Time)) =>
          le_iSup_of_le (⟨r.val,r.property.trans (show (0 : Time) ≤ u n from bot_le)⟩ : Iic (u n)) le_rfl
      exact hmono A hA
    have hCg : 0 ≤ Cg := (norm_nonneg (diffusionGenerator a b f 0)).trans (hGB 0)
    have hLim : Tendsto (fun n => ∫ w in A, diffusionTestCompensator a b f (u n) w ∂P)
        atTop (𝓝 (∫ w in A, diffusionTestCompensator a b f 0 w ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 2*Cf+Cg*(t : ℝ))
        (fun n => (hMi (u n)).aestronglyMeasurable.restrict) (integrable_const _)
      · intro n
        exact ae_of_all _ fun w => (diffusionTestCompensator_norm_le Cf Cg hfB hGB (u n) w).trans
          (by gcongr; exact_mod_cast hut n)
      · exact ae_of_all _ fun w => (continuous_diffusionTestCompensator_path a b f hf hG w).tendsto 0 |>.comp hu
    have heq : (fun n => ∫ w in A, diffusionTestCompensator a b f (u n) w ∂P) =
        fun _ : ℕ => ∫ w in A, diffusionTestCompensator a b f t w ∂P :=
      funext fun n => (hM (u n) t A (hu0 n) (hut n) (hMA n)).symm
    rw [heq] at hLim
    exact tendsto_nhds_unique tendsto_const_nhds hLim
  · exact hM s t A hs hst hA

private theorem integral_interval_swap_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : ℝ → Ω → ℝ)
    (hm : Measurable F.uncurry) (C : ℝ) (hC : ∀ r w, ‖F r w‖ ≤ C) (s t : ℝ) :
    (∫ w, (∫ r in s..t, F r w) ∂P) = ∫ r in s..t, (∫ w, F r w ∂P) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc s t)) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hi : Integrable (fun p : Ω × ℝ => F p.2 p.1)
      (P.prod ((volume : Measure ℝ).restrict (uIoc s t))) :=
    integrable_of_measurable_bounded _ (hm.comp measurable_swap) C (fun p => hC _ _)
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [integral_smul,integral_integral_swap hi]

/-- The interior semigroup Dynkin formula gives every conditional Dynkin
increment of a positive-time entrance law. -/
theorem markov_test_increment_of_interior_dynkin {P : Measure RealPath}
    {K : MarkovSemigroup ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    (hpos : ∀ᵐ w ∂P, ∀ s : Time, 0 < s → 0 < w.val s)
    (f G : ℝ → ℝ) (hf : Continuous f) (hG : Continuous G)
    (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf) (hGB : ∀ y, ‖G y‖ ≤ Cg)
    (hTime : ∀ x : ℝ, 0 < x → Continuous (fun t : Time => ∫ y, G y ∂K.kernel t x))
    (hDynkin : ∀ x : ℝ, 0 < x → ∀ t : Time,
      (∫ y, f y ∂K.kernel t x) = f x +
        ∫ r in (0 : ℝ)..(t : ℝ), (∫ y, G y ∂K.kernel r.toNNReal x))
    (s t : Time) (hs : 0 < s) (hst : s ≤ t) (A : Set RealPath)
    (hA : MeasurableSet[naturalPast (fun u (w : RealPath) => w.val u) s] A) :
    (∫ w in A, f (w.val t) ∂P) = (∫ w in A, f (w.val s) ∂P) +
      ∫ w in A, (∫ r in (s : ℝ)..(t : ℝ), G (w.val r.toNNReal)) ∂P := by
  letI := hP.1
  let (u : Time) : IsMarkovKernel (K.kernel u) := K.isMarkov u
  let H (r : ℝ) (w : RealPath) := if 0 < w.val s then
    ∫ y, G y ∂K.kernel (r-(s : ℝ)).toNNReal (w.val s) else 0
  have hH : Measurable H.uncurry := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro w
      by_cases hw : 0 < w.val s
      · simpa only [H,ite_eq_left hw,Function.comp_def,Pi.sub_apply,id_eq] using
          (hTime (w.val s) hw).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
      · simp only [H,ite_eq_right hw]
        exact continuous_const
    · intro r
      exact Measurable.ite (measurableSet_lt measurable_const (hP.2.1 s))
        (hG.stronglyMeasurable.integral_kernel.measurable.comp (hP.2.1 s)) measurable_const
  have hCg : 0 ≤ Cg := (norm_nonneg (G 0)).trans (hGB 0)
  have hHB (r : ℝ) (w : RealPath) : ‖H r w‖ ≤ Cg := by
    dsimp only [H]
    split_ifs
    · simpa using norm_integral_le_of_norm_le_const (μ := K.kernel (r-(s : ℝ)).toNNReal (w.val s))
        (ae_of_all _ hGB)
    · simpa only [norm_zero] using hCg
  have hfi : Integrable (fun w : RealPath => f (w.val s)) (P.restrict A) :=
    integrable_of_measurable_bounded _ (hf.measurable.comp (hP.2.1 s)) Cf (fun w => hfB _)
  have hOi : Integrable (fun w : RealPath => ∫ r in (s : ℝ)..(t : ℝ), H r w) (P.restrict A) := by
    have hm : Measurable (fun w : RealPath => ∫ r in (s : ℝ)..(t : ℝ), H r w) := by
      simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
      exact ((hH.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (uIoc (s : ℝ) (t : ℝ)))).measurable.const_smul (if (s : ℝ) ≤ (t : ℝ) then (1 : ℝ) else -1)
    apply Integrable.of_bound hm.aestronglyMeasurable (Cg*|(t : ℝ)-(s : ℝ)|)
    exact ae_of_all _ fun w => intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hHB r w)
  have hd : (∫ w in A, (∫ y, f y ∂K.kernel (t-s) (w.val s)) ∂P) =
      (∫ w in A, f (w.val s) ∂P) +
        ∫ w in A, (∫ r in (s : ℝ)..(t : ℝ), H r w) ∂P := by
    rw [← integral_add hfi hOi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with w hw
    have hh := hDynkin (w.val s) (hw s hs) (t-s)
    have heq : (∫ r in (s : ℝ)..(t : ℝ), H r w) =
        ∫ r in (0 : ℝ)..((t-s : Time) : ℝ), (∫ y, G y ∂K.kernel r.toNNReal (w.val s)) := by
      simp only [H,ite_eq_left (hw s hs)]
      simpa only [sub_self,NNReal.coe_sub hst] using
        intervalIntegral.integral_comp_sub_right
          (fun r : ℝ => ∫ y, G y ∂K.kernel r.toNNReal (w.val s))
          (a := (s : ℝ)) (b := (t : ℝ)) (s : ℝ)
    rw [heq]
    exact hh
  rw [hP.setIntegral_transition_bounded hst A hA hf.measurable Cf hfB,hd,
    integral_interval_swap_bounded (P.restrict A) H hH Cg hHB,
    integral_path_occupation_swap G hG Cg hGB]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hrs : (s : ℝ) ≤ r := by
    rw [uIcc_of_le hstR] at hr
    exact hr.1
  have hrs' : s ≤ r.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rwa [Real.coe_toNNReal _ (s.coe_nonneg.trans hrs)]
  have heq : (r-(s : ℝ)).toNNReal = r.toNNReal-s := by
    apply NNReal.eq
    rw [NNReal.coe_sub hrs',Real.coe_toNNReal _ (sub_nonneg.mpr hrs),
      Real.coe_toNNReal _ (s.coe_nonneg.trans hrs)]
  change (∫ w in A, H r w ∂P) = ∫ w in A, G (w.val r.toNNReal) ∂P
  rw [hP.setIntegral_transition_bounded hrs' A hA hG.measurable Cg hGB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hpos] with w hw
  simp only [H,ite_eq_left (hw s hs),heq]

/-- An entrance law with the exact interior semigroup inherits the compact
test martingale problem from genuine positive-start laws. -/
theorem solvesDiffusionMartingaleProblem_of_interior_pathLaws
    {P : Measure RealPath} {K : MarkovSemigroup ℝ} {a b : ℝ → ℝ}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) K)
    (hpos : ∀ᵐ w ∂P, ∀ s : Time, 0 < s → 0 < w.val s)
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hInterior : ∀ x : ℝ, 0 < x → ∃ R : Measure RealPath,
      (∀ᵐ w ∂R, w.val 0 = x) ∧
      HasMarkovLaw R (fun t (w : RealPath) => w.val t) K ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) a b R) :
    SolvesDiffusionMartingaleProblem (Ioi 0) a b P := by
  intro f hf hK hKI
  letI := hP.1
  have hG : Continuous (diffusionGenerator a b f) :=
    continuous_diffusionGenerator_of_support isOpen_Ioi ha hb hf hKI
  have hGK : HasCompactSupport (diffusionGenerator a b f) := by
    change HasCompactSupport (fun y => a y * iteratedDeriv 2 f y + b y * deriv f y)
    have h2 : HasCompactSupport (iteratedDeriv 2 f) := by
      simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hK.deriv.deriv
    exact h2.mul_left.add hK.deriv.mul_left
  obtain ⟨Cf,hfB⟩ := InterlacingDiffusions.Stochastic.ScalarStartLaw.exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨Cg,hGB⟩ := InterlacingDiffusions.Stochastic.ScalarStartLaw.exists_nnreal_bound_of_compactSupport hG hGK
  have hTime : ∀ x : ℝ, 0 < x → Continuous
      (fun t : Time => ∫ y, diffusionGenerator a b f y ∂K.kernel t x) := by
    intro x hx
    obtain ⟨R,hRi,hRm,hRMP⟩ := hInterior x hx
    exact continuous_kernel_integral_of_pathLaw hRm hRi _ hG Cg hGB
  have hDynkin : ∀ x : ℝ, 0 < x → ∀ t : Time,
      (∫ y, f y ∂K.kernel t x) = f x +
        ∫ r in (0 : ℝ)..(t : ℝ), (∫ y, diffusionGenerator a b f y ∂K.kernel r.toNNReal x) := by
    intro x hx t
    obtain ⟨R,hRi,hRm,hRMP⟩ := hInterior x hx
    exact semigroup_dynkin_of_pathLaw hRm hRi (hRMP.test_martingale_identities f hf hK hKI)
      hf.continuous hG Cf Cg hfB hGB t
  apply test_martingale_of_positive_times hf.continuous hG Cf Cg hfB hGB
  intro s t A hs hst hA
  let O (u v : Time) (w : RealPath) :=
    ∫ r in (u : ℝ)..(v : ℝ), diffusionGenerator a b f (w.val r.toNNReal)
  have hfi (u : Time) : Integrable (fun w : RealPath => f (w.val u)) (P.restrict A) :=
    integrable_of_measurable_bounded _ (hf.continuous.measurable.comp (hP.2.1 u)) Cf (fun w => hfB _)
  have hMi (u : Time) : Integrable (diffusionTestCompensator a b f u) (P.restrict A) :=
    Integrable.of_bound
      (((stronglyMeasurable_diffusionTestCompensator a b f hf.continuous hG u).mono
        (diffusionPathHistory.le u)).aestronglyMeasurable) (2*Cf+Cg*(u : ℝ))
      (ae_of_all _ (diffusionTestCompensator_norm_le Cf Cg hfB hGB u))
  have hOi (u : Time) : Integrable (O 0 u) (P.restrict A) := by
    apply ((hfi u).sub (hfi 0) |>.sub (hMi u)).congr
    exact ae_of_all _ fun w => by simp only [Pi.sub_apply,diffusionTestCompensator,O,NNReal.coe_zero]; ring
  have hAdd (w : RealPath) : O 0 t w = O 0 s w + O s t w := by
    have hc : Continuous (fun r : ℝ => diffusionGenerator a b f (w.val r.toNNReal)) :=
      hG.comp (w.property.comp continuous_real_toNNReal)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0 : ℝ) (s : ℝ)) (hc.intervalIntegrable (s : ℝ) (t : ℝ))).symm
  have hOst : Integrable (O s t) (P.restrict A) := by
    apply ((hOi t).sub (hOi s)).congr
    exact ae_of_all _ fun w => by simp only [Pi.sub_apply]; rw [hAdd w]; ring
  have hEO : (∫ w in A, O 0 t w ∂P) =
      (∫ w in A, O 0 s w ∂P) + ∫ w in A, O s t w ∂P := by
    rw [show O 0 t = fun w => O 0 s w+O s t w from funext hAdd]
    exact integral_add (hOi s) hOst
  have hEM (u : Time) : (∫ w in A, diffusionTestCompensator a b f u w ∂P) =
      (∫ w in A, f (w.val u) ∂P) - (∫ w in A, f (w.val 0) ∂P) - ∫ w in A, O 0 u w ∂P := by
    change (∫ w in A, f (w.val u)-f (w.val 0)-O 0 u w ∂P) = _
    rw [integral_sub (f := fun w => f (w.val u)-f (w.val 0)) (g := O 0 u)
      ((hfi u).sub (hfi 0)) (hOi u),
      integral_sub (f := fun w : RealPath => f (w.val u)) (g := fun w : RealPath => f (w.val 0)) (hfi u) (hfi 0)]
  have hinc := markov_test_increment_of_interior_dynkin hP hpos f (diffusionGenerator a b f)
    hf.continuous hG Cf Cg hfB hGB hTime hDynkin s t hs hst A hA
  change (∫ w in A, f (w.val t) ∂P) = (∫ w in A, f (w.val s) ∂P) +
    ∫ w in A, O s t w ∂P at hinc
  rw [hEM t,hEM s,hEO]
  linarith

/-- The positive-start wide BESQ laws identify the generator of any
positive-time entrance law with their exact semigroup. -/
theorem solvesDiffusionMartingaleProblem_wideBesq_entrance {ν rate : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) {Q : Measure RealPath}
    (hQ : HasMarkovLaw Q (fun t (w : RealPath) => w.val t)
      (wideBesqMarkovSemigroup ν rate hν hrate))
    (hpos : ∀ᵐ w ∂Q, ∀ t : Time, 0 < t → 0 < w.val t) :
    SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y)
      (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) Q := by
  apply solvesDiffusionMartingaleProblem_of_interior_pathLaws hQ hpos
    (by fun_prop) (wideBesq_regularOn hν hrate).drift
  intro x hx
  obtain ⟨P,hP,hPi,hPm,hPMP⟩ := exists_wideBesq_canonical_law hν hrate hx
  exact ⟨P,hPi.mono (fun w hw => hw.1),hPm,hPMP⟩




theorem exists_wideBesq_zero_complete_pathLaw {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    {P : Measure RealPath}
    (hP : HasMarkovLaw P (fun t (w : RealPath) => w.val t) (besqMarkovSemigroup ν hν))
    (hinit : ∀ᵐ w ∂P, w.val 0 = 0)
    (hNonneg : ∀ᵐ w ∂P, ∀ t, 0 ≤ w.val t)
    (hpos : ∀ᵐ w ∂P, ∀ t : Time, 0 < t → 0 < w.val t) :
    ∃ Q : Measure RealPath, IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, w.val 0 = 0 ∧ ∀ t : Time, 0 < t → 0 < w.val t) ∧
      HasMarkovLaw Q (fun t (w : RealPath) => w.val t)
        (wideBesqMarkovSemigroup ν rate hν hrate) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun y => 2*y)
        (wideDrift (fun y => 2*y) (fun _ => 2*(ν+1)) (besselPhi ν rate)) Q ∧
      ∀ T, Q.map (clampRealPath T) =
        (P.withDensity (wideBesqZeroPathLikelihood ν rate T)).map (clampRealPath T) := by
  obtain ⟨Q,hQ,hQT⟩ := exists_wideBesq_zero_markov_pathLaw hν hrate hP hinit hNonneg
  have hs := wideBesq_zero_path_support hQT hinit hpos
  exact ⟨Q,hQ.1,hs,hQ,solvesDiffusionMartingaleProblem_wideBesq_entrance hν hrate hQ
    (hs.mono fun w hw => hw.2),hQT⟩

end MatrixBMDrift
