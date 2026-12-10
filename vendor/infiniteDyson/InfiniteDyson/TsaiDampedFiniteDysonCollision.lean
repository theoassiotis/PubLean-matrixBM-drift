module

public import InfiniteDyson.TsaiDampedFiniteDysonLog

/-! Stopped collision bounds for the finite linearly damped Dyson equation
in Tsai, arXiv:1405.6692v3, Lemma 3.5. The checked separated log generator
loses at most ell times the square of the number of particles per unit
time. The stopping and barrier estimates apply with this loss in the
initial barrier budget. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2

namespace InfiniteDyson

noncomputable section

/-- Actual stopped log-Dynkin lower bound. The geometric premise says
only that the path remains separated up to the genuine bounded stopping
time. The martingale, optional sampling and generator lower bound are proved. -/
theorem tsaiDampedCutoff_stopped_log_lower
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXp : IsStronglyProgressive F X)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hτT : ∀ ω, τ ω ≤ (T : WithTop Time))
    (hregion : ∀ᵐ ω ∂P, ‖X (τ ω).untopA ω‖ ≤ R ∧
      ∀ s ≤ (τ ω).untopA, ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j|) :
    jacobiSmoothLogVandermonde I.card δ x - ell * (I.card : ℝ) ^ 2 * (T : ℝ) ≤
      ∫ ω, jacobiSmoothLogVandermonde I.card δ (X (τ ω).untopA ω) ∂P := by
  classical
  let f := jacobiSmoothLogVandermonde I.card δ
  obtain ⟨M, hM, hMc, _hM2, hM0, he⟩ := exists_tsaiDampedCutoff_log_martingale hB I β ell δ hδ X hXa hXc x hXe
  obtain ⟨hMi, hMs⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hMc τ hτ T hτT
  have hMmean : (∫ ω, stoppedValue M τ ω ∂P) = 0 := by
    have hm := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.trans (martingale_integral_eq_zero_of_initial hM hM0 (T + 1))
  have hX0 : X 0 =ᵐ[P] (fun _ => x) := by
    filter_upwards [hXe, ae_all_iff.mpr (fun i : Fin I.card =>
      (hB.1 (I.equivFin.symm i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  have hZm : AEStronglyMeasurable (fun ω => X (τ ω).untopA ω) P :=
    ((stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)).aestronglyMeasurable
  have hZi := dysonLogBarrier_integrable_of_region I.card δ R hδ hR _ hZm
    (hregion.mono fun ω hr => ⟨hr.1, hr.2 _ le_rfl⟩)
  let initial := f x - ell * (I.card : ℝ) ^ 2 * (T : ℝ)
  have hlower : ∀ᵐ ω ∂P, initial + stoppedValue M τ ω ≤ f (X (τ ω).untopA ω) := by
    filter_upwards [he, hregion, hX0, hXc] with ω he hr hx0 hcont
    let t := (τ ω).untopA
    have ht : t ≤ T := WithTop.untopA_le (hτT ω)
    let gen (r : ℝ) := tsaiDampedLogGenerator I.card β ell δ (X r.toNNReal ω)
    have hgen := (((continuous_tsaiDampedLogGenerator I.card β ell δ hδ).comp hcont).comp
      continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hInt : -(ell * (I.card : ℝ) ^ 2) * (t : ℝ) ≤ ∫ r in (0 : ℝ)..(t : ℝ), gen r := by
      have hbound := intervalIntegral.integral_mono_on t.coe_nonneg
        (f := fun _ => -(ell * (I.card : ℝ) ^ 2)) intervalIntegrable_const hgen (fun r hrt => by
          have hs : r.toNNReal ≤ t := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hrt.1]
            exact hrt.2
          exact tsaiDampedLogGenerator_lower I.card β ell δ hβ hell hδ _ (hr.2 _ hs))
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, Function.comp_def, gen] using hbound
    have hg := (mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr ht)
      (neg_nonpos.mpr (mul_nonneg hell (sq_nonneg (I.card : ℝ))))).trans hInt
    have hh := he t
    rw [hx0] at hh
    change f (X t ω) - f x = M t ω + ∫ r in (0 : ℝ)..(t : ℝ), gen r at hh
    change initial + M t ω ≤ f (X t ω)
    dsimp only [initial]
    linarith only [hh, hg]
  have hi := integral_mono_ae ((integrable_const initial).add hMi) hZi hlower
  have hi' : (∫ ω, initial + stoppedValue M τ ω ∂P) ≤
      ∫ ω, f (X (τ ω).untopA ω) ∂P := by convert! hi using 1
  have hh : (∫ ω, initial + stoppedValue M τ ω ∂P) = initial := by
    rw [integral_add (integrable_const _) hMi, hMmean]
    simp
  rw [hh] at hi'
  exact hi'

/-- Quantitative collision probability at an actual separated bounded
stopping time, with no assumed local-supermartingale or stopped-Dynkin input. -/
theorem tsaiDampedCutoff_stopped_collision_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXp : IsStronglyProgressive F X)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ) (T : Time)
    (hτT : ∀ ω, τ ω ≤ (T : WithTop Time))
    (hregion : ∀ᵐ ω ∂P, ‖X (τ ω).untopA ω‖ ≤ R ∧
      ∀ s ≤ (τ ω).untopA, ∀ i j, i ≠ j → δ ≤ |X s ω i - X s ω j|) :
    P.real {ω | ∃ i j, i ≠ j ∧ |X (τ ω).untopA ω i - X (τ ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x +
        ell * (I.card : ℝ) ^ 2 * (T : ℝ)) / (-Real.log δ) := by
  have hLower := tsaiDampedCutoff_stopped_log_lower hB I β ell δ R hβ hell hδ hR
    X hXa hXc hXp x hXe τ hτ T hτT hregion
  have h := dysonLogBarrier_collision_probability_of_stopped_Dynkin I.card δ R hδ hδ1 hR
    (fun ω => X (τ ω).untopA ω)
    (((stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)).aestronglyMeasurable)
    (hregion.mono fun ω hr => ⟨hr.1, hr.2 _ le_rfl⟩) _ hLower
  convert h using 1
  ring

/-! The first-exit geometry uses the same separated region as finite Dyson. -/

theorem tsaiDampedCutoff_first_exit_collision_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x +
        ell * (I.card : ℝ) ^ 2 * (T : ℝ)) / (-Real.log δ) := by
  have hX0 : X 0 =ᵐ[P] (fun _ => x) := by
    filter_upwards [hXe, ae_all_iff.mpr (fun i : Fin I.card =>
      (hB.1 (I.equivFin.symm i)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  apply tsaiDampedCutoff_stopped_collision_probability hB I β ell δ R hβ hell hδ hδ1 hR X hXa
    (Eventually.of_forall hXc) (hXa.isStronglyProgressive_of_continuous hXc) x hXe
    (dysonLogBoundedExit I.card δ R X T) (dysonLogBoundedExit_isStoppingTime F I.card δ R X hXa hXc T)
    T (dysonLogBoundedExit_le I.card δ R X T)
  filter_upwards [hX0] with ω hzero
  exact dysonLogExitMonitor_stopped_region I.card δ R X hXc ω (by rw [hzero]; exact hx) T

/-- The genuine first-exit collision bound applies to the actual original
cutoff paths with only a.e. continuity. The relative filtration is internal
and no usual-condition assumption is added to the statement. -/
theorem tsaiDampedCutoff_first_exit_collision_probability_of_ae_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 1 ≤ R)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) - jacobiSmoothLogVandermonde I.card δ x +
        ell * (I.card : ℝ) ^ 2 * (T : ℝ)) / (-Real.log δ) := by
  obtain ⟨V, hVa, hVc, hVX⟩ := exists_everywhere_continuous_relative_version hXa hXc
  have hVe : ∀ᵐ ω ∂P, ∀ T i, V T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (V r.toNNReal ω) i := by
    filter_upwards [hXe, hVX] with ω he hv
    intro T i
    simp_rw [hv]
    exact he T i
  have hb := tsaiDampedCutoff_first_exit_collision_probability hB.on_relativeFiltration I β ell δ R hβ hell hδ hδ1 hR
    V hVa hVc x hx hVe T
  have hset : {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} =ᵐ[P]
      {ω | ∃ i j, i ≠ j ∧
      |V (dysonLogBoundedExit I.card δ R V T ω).untopA ω i -
        V (dysonLogBoundedExit I.card δ R V T ω).untopA ω j| ≤ δ} := by
    filter_upwards [hVX] with ω hv
    rw [dysonLogBoundedExit_congr I.card δ R V X T ω hv]
    simp only [hv]
  have hm := congrArg ENNReal.toReal (measure_congr hset)
  change P.real _ = P.real _ at hm
  rwa [hm]

/-- Uniform initial separation replaces the cutoff-dependent initial
smooth barrier by a fixed constant in the collision probability estimate. -/
theorem tsaiDampedCutoff_first_exit_collision_probability_initial_gap
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ R κ : ℝ) (hβ : 1 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hδκ : δ ≤ κ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hx : ‖x‖ ≤ R ∧ ∀ i j, i ≠ j → κ ≤ |x i - x j|)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) (T : Time) :
    P.real {ω | ∃ i j, i ≠ j ∧
      |X (dysonLogBoundedExit I.card δ R X T ω).untopA ω i -
        X (dysonLogBoundedExit I.card δ R X T ω).untopA ω j| ≤ δ} ≤
      ((I.card : ℝ) ^ 2 * Real.log (2 * R) -
        (1 / 2 : ℝ) * (I.card : ℝ) * ((I.card - 1 : ℕ) : ℝ) * Real.log κ +
        ell * (I.card : ℝ) ^ 2 * (T : ℝ)) / (-Real.log δ) := by
  have hb := tsaiDampedCutoff_first_exit_collision_probability_of_ae_continuous hB I β ell δ R hβ hell hδ hδ1 hR
    X hXa hXc x ⟨hx.1, fun i j hij => hδκ.trans (hx.2 i j hij)⟩ hXe T
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (neg_pos.mpr (Real.log_neg hδ hδ1)).le
  apply add_le_add_left
  exact sub_le_sub_left (jacobiSmoothLogVandermonde_initial_lower I.card δ κ hδ hκ hδκ x hx.2) _

end

end InfiniteDyson

end
