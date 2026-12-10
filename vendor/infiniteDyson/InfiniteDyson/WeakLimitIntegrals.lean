module

public import InfiniteDyson.DeterminantalWeakSubsequence
public import InfiniteDyson.FactorialCompactTests
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction





@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace InfiniteDyson
noncomputable section

set_option backward.isDefEq.respectTransparency.types false

def realClamp (M x : ℝ) : ℝ := max (-M) (min M x)

theorem continuous_realClamp (M : ℝ) : Continuous (realClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem norm_realClamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : ‖realClamp M x‖ ≤ M := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem norm_sub_realClamp_le_sq_div {M : ℝ} (hM : 0 < M) (x : ℝ) :
    ‖x - realClamp M x‖ ≤ x ^ 2 / M := by
  rw [Real.norm_eq_abs]
  by_cases hl : x ≤ -M
  · have hx : x ≤ 0 := hl.trans (by linarith)
    have hm : min M x = x := min_eq_right (by linarith)
    rw [realClamp, hm, max_eq_left hl, sub_neg_eq_add, abs_of_nonpos (by linarith)]
    apply (le_div_iff₀ hM).mpr
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hx (show x + M ≤ 0 by linarith), sq_nonneg M]
  · by_cases hu : M ≤ x
    · rw [realClamp, min_eq_left hu, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      apply (le_div_iff₀ hM).mpr
      nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - M by linarith), sq_nonneg M]
    · rw [realClamp, min_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
      positivity

def clampedContinuousTest {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => realClamp M (f x))
    ((continuous_realClamp M).comp hf) M (fun x => norm_realClamp_le hM (f x))

theorem integrable_of_second_moment_bound
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ≥0)
    (hC : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ C) :
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C := by
  have hs : Integrable (fun x => f x ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2)
      (Eventually.of_forall fun x => sq_nonneg (f x))).mp
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hC)
  refine ⟨((memLp_two_iff_integrable_sq hf).mpr hs).integrable (by norm_num), hs, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x)) (hf.pow 2)]
  exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top hC

theorem integral_clamp_error_le
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Continuous f)
    (hfi : Integrable f μ) (hfsq : Integrable (fun x => f x ^ 2) μ)
    {M : ℝ} (hM : 0 < M) :
    ‖(∫ x, f x ∂μ) - ∫ x, realClamp M (f x) ∂μ‖ ≤ (∫ x, f x ^ 2 ∂μ) / M := by
  have hcl : Integrable (fun x => realClamp M (f x)) μ :=
    (clampedContinuousTest f hf M hM.le).integrable (μ := μ)
  rw [← integral_sub hfi hcl]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, f x ^ 2 / M ∂μ :=
      integral_mono (hfi.sub hcl).norm (hfsq.div_const M) (fun x => norm_sub_realClamp_le_sq_div hM (f x))
    _ = _ := integral_div M (fun x => f x ^ 2)

/-- Both integrability and actual expectation convergence of an unbounded
continuous real test, using only the uniform second-moment cap. -/
theorem WeakLimit.integral_tendsto_of_uniform_second_moment
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) {f : E → ℝ} (hf : Continuous f)
    (C : ℝ≥0) (hC : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ n) ≤ C) :
    (∀ n, Integrable f (μ n)) ∧ Integrable f ν ∧
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let : IsProbabilityMeasure ν := hν
  let (n : ℕ) : IsProbabilityMeasure (μ n) := hμ n
  have hνC := hw.lintegral_le_of_uniform_bound hμ hν (hf.pow 2) (fun x => sq_nonneg (f x)) hC
  have hi (n) := integrable_of_second_moment_bound hf.measurable.aestronglyMeasurable C (hC n)
  have hνi := integrable_of_second_moment_bound hf.measurable.aestronglyMeasurable C hνC
  refine ⟨fun n => (hi n).1, hνi.1, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * (C : ℝ) / ε)
  let M : ℝ := n + 1
  have hM : 0 < M := by positivity
  have hCM : (C : ℝ) / M < ε / 3 := by
    apply (div_lt_iff₀ hM).mpr
    have hn' := (div_lt_iff₀ hε).mp hn
    dsimp only [M]
    nlinarith
  have hcl := Metric.tendsto_nhds.mp (hw (clampedContinuousTest f hf M hM.le)) (ε / 3) (by positivity)
  filter_upwards [hcl] with k hk
  have hleft : ‖(∫ x, f x ∂μ k) - ∫ x, realClamp M (f x) ∂μ k‖ ≤ (C : ℝ) / M :=
    (integral_clamp_error_le hf (hi k).1 (hi k).2.1 hM).trans
      (div_le_div_of_nonneg_right (hi k).2.2 hM.le)
  have hright : ‖(∫ x, f x ∂ν) - ∫ x, realClamp M (f x) ∂ν‖ ≤ (C : ℝ) / M :=
    (integral_clamp_error_le hf hνi.1 hνi.2.1 hM).trans
      (div_le_div_of_nonneg_right hνi.2.2 hM.le)
  have htri := dist_triangle4
    (∫ x, f x ∂μ k) (∫ x, realClamp M (f x) ∂μ k)
    (∫ x, realClamp M (f x) ∂ν) (∫ x, f x ∂ν)
  change dist (∫ x, realClamp M (f x) ∂μ k) (∫ x, realClamp M (f x) ∂ν) < ε / 3 at hk
  simp only [dist_eq_norm] at htri hk ⊢
  rw [norm_sub_rev] at hright
  nlinarith

theorem WeakLimit.integral_tendsto_of_uniform_second_moment_ennreal
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) {f : E → ℝ} (hf : Continuous f)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hb : ∀ n, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ n) ≤ B) :
    (∀ n, Integrable f (μ n)) ∧ Integrable f ν ∧
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply hw.integral_tendsto_of_uniform_second_moment hμ hν hf B.toNNReal
  simpa only [ENNReal.coe_toNNReal hB.ne] using hb

/-- Any continuous configuration observable with polynomial local-count growth
has convergent expectations under a uniform moment of twice that degree. -/
theorem WeakLimit.integral_tendsto_of_windowCount_polynomial_bound
    {J : Finset ℝ} {μ : ℕ → Measure (J → Configuration)} {ν : Measure (J → Configuration)}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) {f : (J → Configuration) → ℝ} (hf : Continuous f)
    (W : J → Set ℝ) (C : ℝ) (_hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ x, |f x| ≤ C * (finiteWindowCount W x : ℝ) ^ d)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hb : ∀ n, (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ (2 * d) ∂μ n) ≤ B) :
    (∀ n, Integrable f (μ n)) ∧ Integrable f ν ∧
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply hw.integral_tendsto_of_uniform_second_moment_ennreal hμ hν hf
    (ENNReal.ofReal (C ^ 2) * B) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  intro n
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (C ^ 2) * (finiteWindowCount W x : ℝ≥0∞) ^ (2 * d) ∂μ n := by
      apply lintegral_mono
      intro x
      have hs := pow_le_pow_left₀ (abs_nonneg (f x)) (hbound x) 2
      rw [sq_abs, mul_pow, ← pow_mul] at hs
      have hp := ENNReal.ofReal_le_ofReal hs
      simpa only [ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, Nat.mul_comm d 2] using hp
    _ = ENNReal.ofReal (C ^ 2) *
        (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ (2 * d) ∂μ n) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (hb n)

/-- The initial segment may be discarded, exactly as in changing finite-time
determinantal domains. The original sequence of expectations still converges. -/
theorem WeakLimit.integral_tendsto_of_eventual_second_moment
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) {f : E → ℝ} (hf : Continuous f)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hb : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ n) ≤ B) :
    (∀ᶠ n in atTop, Integrable f (μ n)) ∧ Integrable f ν ∧
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hμ.and hb)
  have hwt : WeakLimit atTop (fun n => μ (n + N₀)) ν :=
    fun g => (hw g).comp (tendsto_add_atTop_nat N₀)
  have h := hwt.integral_tendsto_of_uniform_second_moment_ennreal
    (fun n => (hN₀ (n + N₀) (by omega)).1) hν hf B hB
    (fun n => (hN₀ (n + N₀) (by omega)).2)
  refine ⟨?_, h.2.1, (tendsto_add_atTop_iff_nat N₀).mp h.2.2⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  simpa only [Nat.sub_add_cancel hn] using h.1 (n - N₀)

/-- The determinantal kernel hypotheses supply the moment premise for every
continuous observable with a fixed polynomial local-count bound. -/
theorem determinantal_weakLimit_integral_tendsto_of_windowCount_polynomial_bound
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun n => marginals J (P n)) ν)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t))
    {f : (J → Configuration) → ℝ} (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ x, |f x| ≤ C * (finiteWindowCount W x : ℝ) ^ d) :
    (∀ᶠ n in atTop, Integrable f (marginals J (P n))) ∧ Integrable f ν ∧
      Tendsto (fun n => ∫ x, f x ∂marginals J (P n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  have hDt (N) : Determinantal (↑J : Set ℝ) (P (N + N₀)) (KN (N + N₀)) :=
    hN₀ _ (by omega)
  have hconvt (s t : J) : TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN (N + N₀) s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop := by
    intro U hU q
    obtain ⟨V, hV, hN⟩ := hconv s t U hU q
    exact ⟨V, hV, (tendsto_add_atTop_nat N₀).eventually hN⟩
  obtain ⟨B, hB, hb⟩ := exists_uniform_marginal_windowCount_moment_bounds J
    (fun N => P (N + N₀)) (fun N => KN (N + N₀)) K hDt W hW hWb hK hconvt
  have hwt : WeakLimit atTop (fun n => marginals J (P (n + N₀))) ν :=
    fun g => (hw g).comp (tendsto_add_atTop_nat N₀)
  have h := hwt.integral_tendsto_of_windowCount_polynomial_bound
    (fun n => @isProbabilityMeasure_marginals J (P (n + N₀)) (hDt n).1)
    hν hf W C hC d hbound (B (2 * d)) (hB _) (fun n => hb n _)
  refine ⟨?_, h.2.1, (tendsto_add_atTop_iff_nat N₀).mp h.2.2⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  simpa only [Nat.sub_add_cancel hn] using h.1 (n - N₀)

/-- Actual weak convergence of the unbounded compact factorial product
expectations. The uniform moment premise is derived from the kernels. -/
theorem determinantal_weakLimit_factorialCompactTest_integral_tendsto
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun n => marginals J (P n)) ν)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (C : ℝ) (hC : 0 ≤ C)
    (hsupport : ∀ i t y, y ∉ W t → f i t y = 0)
    (hbound : ∀ i t y, y ∈ W t → |f i t y| ≤ C) :
    (∀ᶠ N in atTop, Integrable (factorialCompactTest f) (marginals J (P N))) ∧
      Integrable (factorialCompactTest f) ν ∧
      Tendsto (fun N => ∫ x, factorialCompactTest f x ∂marginals J (P N))
        atTop (𝓝 (∫ x, factorialCompactTest f x ∂ν)) :=
  determinantal_weakLimit_integral_tendsto_of_windowCount_polynomial_bound
    J P KN K hD hK hconv hν hw W hW hWb (continuous_factorialCompactTest f)
    (C ^ n) (pow_nonneg hC n) n
    (abs_factorialCompactTest_le_windowCount_pow f W hW hWb C hC hsupport hbound)

/-- Local kernel convergence passes through every compact tensor correlation
integral. Uniform domination is derived from the checked Hadamard bound. -/
theorem tendsto_tupleCompactProduct_correlation_integral
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ))
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (C : ℝ) (_hC : 0 ≤ C)
    (hsupport : ∀ i t y, y ∉ W t → f i t y = 0)
    (hbound : ∀ i t y, y ∈ W t → |f i t y| ≤ C) :
    Tendsto (fun N => ∫⁻ u, tupleCompactProduct f u *
      ENNReal.ofReal (correlationDet (KN N) J n u).re ∂spaceTimeReference J n)
      atTop (𝓝 (∫⁻ u, tupleCompactProduct f u *
        ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n)) := by
  obtain ⟨D, hD0, hDN⟩ := exists_uniform_window_kernel_bound J P KN K hD W hWb hK hconv
  let Q : ℝ≥0∞ := ENNReal.ofReal C ^ n * ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2) * D ^ n)
  have hQ : Q < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top
  apply tendsto_lintegral_of_dominated_convergence
    ((windowTuples W n).indicator (fun _ => Q))
  · intro N
    exact (measurable_tupleCompactProduct f).mul
      ((Complex.continuous_re.measurable.comp
        (measurable_correlationDet (fun s hs t ht => ((hD N).2.1 s hs t ht).1) Subset.rfl n)).ennreal_ofReal)
  · intro N
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ windowTuples W n
    · rw [indicator_of_mem hu]
      apply mul_le_mul'
      · unfold tupleCompactProduct
        calc
          _ ≤ ∏ _i : Fin n, ENNReal.ofReal C := by
            apply Finset.prod_le_prod
            intro i _
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hbound i _ _ (hu i)))
          _ = _ := by simp
      · exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans
          (correlationDet_norm_le_hadamard (KN N) J n u D hD0
            (fun i j => hDN N (u i).1 (u j).1 (u i).2 (hu i) (u j).2 (hu j))))
    · rw [indicator_of_notMem hu]
      have hz : tupleCompactProduct f u = 0 := by
        have hu' : ∃ i, (u i).2 ∉ W (u i).1 := by simpa only [windowTuples, mem_ofPred_eq, not_forall] using hu
        obtain ⟨i, hi⟩ := hu'
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [hsupport i _ _ hi, ENNReal.ofReal_zero]
      simp only [hz, zero_mul, le_refl]
  · rw [lintegral_indicator (measurableSet_windowTuples W hW n), lintegral_const,
      Measure.restrict_apply_univ, spaceTimeReference_windowTuples W hW n]
    exact (ENNReal.mul_lt_top hQ (ENNReal.pow_lt_top
      (ENNReal.sum_lt_top.mpr fun t _ => (hWb t).measure_lt_top))).ne
  · apply Eventually.of_forall
    intro u
    have hm : Tendsto
        (fun N => Matrix.of (fun i j : Fin n => KN N (u i).1 (u i).2 (u j).1 (u j).2))
        atTop (𝓝 (Matrix.of (fun i j : Fin n => K (u i).1 (u i).2 (u j).1 (u j).2))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact (hconv (u i).1 (u j).1).tendstoLocallyUniformlyOn.tendsto_at
        (show ((u i).2, (u j).2) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _)
    have hd := (continuous_id.matrix_det.tendsto _).comp hm
    have hre := Complex.continuous_re.tendsto _ |>.comp hd
    apply ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto _ |>.comp hre)
    right
    exact (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne

theorem factorialCompactTest_nonneg {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) (hf : ∀ i t y, 0 ≤ f i t y)
    (x : J → Configuration) : 0 ≤ factorialCompactTest f x := by
  unfold factorialCompactTest labelledFactorialSum
  exact tsum_nonneg fun e => Finset.prod_nonneg fun i _ => hf i _ _

theorem determinantal_weakLimit_expected_factorialCompactTest_of_forall
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun N => marginals J (P N)) ν)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ)) (hf : ∀ i t y, 0 ≤ f i t y)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (C : ℝ) (hC : 0 ≤ C)
    (hsupport : ∀ i t y, y ∉ W t → f i t y = 0)
    (hbound : ∀ i t y, y ∈ W t → |f i t y| ≤ C) :
    (∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂ν) =
      ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet K J n u).re
        ∂spaceTimeReference J n := by
  have hpass := determinantal_weakLimit_factorialCompactTest_integral_tendsto
    J P KN K (Eventually.of_forall hD) hK hconv hν hw f W hW hWb C hC hsupport hbound
  have hnonneg := factorialCompactTest_nonneg f hf
  have hmean (N) : (∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂marginals J (P N)) =
      ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet (KN N) J n u).re
        ∂spaceTimeReference J n := by
    rw [marginals, lintegral_map (continuous_factorialCompactTest f |>.measurable.ennreal_ofReal)
      (Finset.measurable_restrict J)]
    exact (hD N).expected_factorialCompactTest J Subset.rfl f hf
  have ht := ENNReal.continuous_ofReal.tendsto _ |>.comp hpass.2.2
  rw [ofReal_integral_eq_lintegral_ofReal hpass.2.1 (Eventually.of_forall hnonneg)] at ht
  have he : ∀ᶠ N in atTop,
      ENNReal.ofReal (∫ x, factorialCompactTest f x ∂marginals J (P N)) =
        ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet (KN N) J n u).re
          ∂spaceTimeReference J n := hpass.1.mono fun N hN =>
    (ofReal_integral_eq_lintegral_ofReal hN (Eventually.of_forall hnonneg)).trans (hmean N)
  exact tendsto_nhds_unique (ht.congr' he)
    (tendsto_tupleCompactProduct_correlation_integral J P KN K hD hK hconv f W hW hWb C hC hsupport hbound)

/-- The exact limiting tensor factorial expectation, under the same eventual
finite-time-domain assumptions as Proposition 2.10. -/
theorem determinantal_weakLimit_expected_factorialCompactTest
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun N => marginals J (P N)) ν)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ)) (hf : ∀ i t y, 0 ≤ f i t y)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (C : ℝ) (hC : 0 ≤ C)
    (hsupport : ∀ i t y, y ∉ W t → f i t y = 0)
    (hbound : ∀ i t y, y ∈ W t → |f i t y| ≤ C) :
    (∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂ν) =
      ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet K J n u).re
        ∂spaceTimeReference J n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  have hconvt (s t : J) : TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN (N + N₀) s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop := by
    intro U hU q
    obtain ⟨V, hV, hN⟩ := hconv s t U hU q
    exact ⟨V, hV, (tendsto_add_atTop_nat N₀).eventually hN⟩
  exact determinantal_weakLimit_expected_factorialCompactTest_of_forall
    J (fun N => P (N + N₀)) (fun N => KN (N + N₀)) K (fun N => hN₀ _ (by omega))
    hK hconvt hν (fun g => (hw g).comp (tendsto_add_atTop_nat N₀)) f hf W hW hWb C hC hsupport hbound

theorem exists_factorialCompactTest_window_bound {J : Finset ℝ} {n : ℕ}
    (f : Fin n → J → C_c(ℝ, ℝ)) :
    ∃ W : J → Set ℝ, (∀ t, IsCompact (W t)) ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ i t y, y ∉ W t → f i t y = 0) ∧
      (∀ i t y, y ∈ W t → |f i t y| ≤ C) := by
  classical
  let W := fun t : J => ⋃ i : Fin n, tsupport (f i t)
  let C : ℝ := ∑ i : Fin n, ∑ t : J, ‖(f i t).toBoundedContinuousFunction‖
  refine ⟨W, fun t => isCompact_iUnion fun i => (f i t).hasCompactSupport, C,
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_, ?_⟩
  · intro i t y hy
    by_contra h
    exact hy (mem_iUnion.mpr ⟨i, subset_closure h⟩)
  · intro i t y _
    have h1 : ‖(f i t).toBoundedContinuousFunction‖ ≤
        ∑ t' : J, ‖(f i t').toBoundedContinuousFunction‖ :=
      Finset.single_le_sum (f := fun t' : J => ‖(f i t').toBoundedContinuousFunction‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
    have h2 : (∑ t' : J, ‖(f i t').toBoundedContinuousFunction‖) ≤ C :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ t' : J, ‖(f i' t').toBoundedContinuousFunction‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact ((f i t).toBoundedContinuousFunction.norm_coe_le_norm y).trans (h1.trans h2)

/-- Every nonnegative compact tensor test has the exact limiting factorial
expectation, with no separate support, boundedness, or moment premise. -/
theorem determinantal_weakLimit_factorialCompactTest_expectation
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun N => marginals J (P N)) ν)
    {n : ℕ} (f : Fin n → J → C_c(ℝ, ℝ)) (hf : ∀ i t y, 0 ≤ f i t y) :
    (∫⁻ x, ENNReal.ofReal (factorialCompactTest f x) ∂ν) =
      ∫⁻ u, tupleCompactProduct f u * ENNReal.ofReal (correlationDet K J n u).re
        ∂spaceTimeReference J n := by
  obtain ⟨W, hW, C, hC, hsupport, hbound⟩ := exists_factorialCompactTest_window_bound f
  exact determinantal_weakLimit_expected_factorialCompactTest J P KN K hD hK hconv hν hw f hf W
    (fun t => (hW t).measurableSet) (fun t => (hW t).isBounded) C hC hsupport hbound

theorem tendsto_correlationDet_of_locallyUniform_kernel
    (J : Finset ℝ) (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    (n : ℕ) (u : Fin n → J × ℝ) :
    Tendsto (fun N => correlationDet (KN N) J n u) atTop (𝓝 (correlationDet K J n u)) := by
  have hm : Tendsto
      (fun N => Matrix.of (fun i j : Fin n => KN N (u i).1 (u i).2 (u j).1 (u j).2))
      atTop (𝓝 (Matrix.of (fun i j : Fin n => K (u i).1 (u i).2 (u j).1 (u j).2))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact (hconv (u i).1 (u j).1).tendstoLocallyUniformlyOn.tendsto_at
      (show ((u i).2, (u j).2) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _)
  exact (continuous_id.matrix_det.tendsto _).comp hm

/-- Reality and nonnegativity of every limiting correlation density follow
from the actual finite determinantal laws, on the original reference measure. -/
theorem ae_correlationDet_nonnegative_of_kernel_limit
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ᶠ N in atTop, Determinantal (↑J : Set ℝ) (P N) (KN N))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop) (n : ℕ) :
    ∀ᵐ u ∂spaceTimeReference J n, (correlationDet K J n u).im = 0 ∧
      0 ≤ (correlationDet K J n u).re := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  have hpos (N : ℕ) := ((hN₀ (N + N₀) (by omega)).2.2 J Subset.rfl n).1
  filter_upwards [ae_all_iff.mpr hpos] with u hu
  have ht := (tendsto_correlationDet_of_locallyUniform_kernel J KN K hconv n u).comp
    (tendsto_add_atTop_nat N₀)
  have hi := Complex.continuous_im.tendsto _ |>.comp ht
  have hr := Complex.continuous_re.tendsto _ |>.comp ht
  have hz : (fun N => (correlationDet (KN (N + N₀)) J n u).im) = fun _ : ℕ => (0 : ℝ) :=
    funext fun N => (hu N).1
  change Tendsto (fun N => (correlationDet (KN (N + N₀)) J n u).im) atTop _ at hi
  rw [hz] at hi
  exact ⟨tendsto_nhds_unique hi tendsto_const_nhds,
    ge_of_tendsto hr (Eventually.of_forall fun N => (hu N).2)⟩

end
end InfiniteDyson
