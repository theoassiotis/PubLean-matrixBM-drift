module

public import InfiniteDyson.DeterminantalMoments
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Generating expansions and local exponential bounds from the actual
mixed-time factorial moments in Proposition 2.5 and Remark 2.7. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators

namespace InfiniteDyson

noncomputable section

theorem hadamard_coefficient_le_exp_pow (n : ℕ) :
    (n : ℝ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
  have hp : (n : ℝ) ^ ((n : ℝ) / 2) ≤ (n : ℝ) ^ n := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by have := Nat.cast_nonneg (α := ℝ) n; push_cast; linarith)
  calc
    _ ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ Real.exp (n : ℝ) := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    _ = (Real.exp 1) ^ n := by simpa only [mul_one] using Real.exp_nat_mul 1 n

theorem ennreal_hadamard_coefficient_le_exp_pow (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2)) / (n.factorial : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp 1) ^ n := by
  have h := ENNReal.ofReal_le_ofReal (hadamard_coefficient_le_exp_pow n)
  simpa only [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < n.factorial),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Real.exp_pos 1).le] using h

def hadamardGeneratingMajorant (a : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2)) * a ^ n / (n.factorial : ℝ≥0∞)

theorem hadamardGeneratingMajorant_le_geometric (a : ℝ≥0∞) (n : ℕ) :
    hadamardGeneratingMajorant a n ≤ (ENNReal.ofReal (Real.exp 1) * a) ^ n := by
  calc
    _ = (ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2)) / (n.factorial : ℝ≥0∞)) * a ^ n := by
      simp only [hadamardGeneratingMajorant, div_eq_mul_inv]
      ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp 1) ^ n * a ^ n :=
      mul_le_mul' (ennreal_hadamard_coefficient_le_exp_pow n) le_rfl
    _ = _ := (mul_pow _ _ n).symm

theorem tsum_hadamardGeneratingMajorant_le (a : ℝ≥0∞) :
    (∑' n, hadamardGeneratingMajorant a n) ≤ (1 - ENNReal.ofReal (Real.exp 1) * a)⁻¹ := by
  exact (ENNReal.tsum_le_tsum (hadamardGeneratingMajorant_le_geometric a)).trans_eq
    (ENNReal.tsum_geometric _)

/-- The Hadamard majorant is summable in a concrete neighborhood of the origin. -/
theorem tsum_hadamardGeneratingMajorant_lt_top (a : ℝ≥0∞)
    (ha : ENNReal.ofReal (Real.exp 1) * a < 1) :
    (∑' n, hadamardGeneratingMajorant a n) < ⊤ := by
  apply (tsum_hadamardGeneratingMajorant_le a).trans_lt
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr ha)

/-- A real, nonnegative, absolutely summable Hadamard majorant for generating coefficients. -/
theorem summable_hadamard_generating_majorant (a : ℝ) (ha : 0 ≤ a)
    (hsmall : Real.exp 1 * a < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ ((n : ℝ) / 2) * a ^ n / (n.factorial : ℝ)) := by
  apply (summable_geometric_of_lt_one (mul_nonneg (Real.exp_pos 1).le ha) hsmall).of_nonneg_of_le
    (fun n => by positivity)
  intro n
  calc
    _ = ((n : ℝ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ)) * a ^ n := by ring
    _ ≤ (Real.exp 1) ^ n * a ^ n :=
      mul_le_mul_of_nonneg_right (hadamard_coefficient_le_exp_pow n) (pow_nonneg ha n)
    _ = (Real.exp 1 * a) ^ n := (mul_pow _ _ n).symm

private theorem ennreal_descFactorial_div_factorial (k n : ℕ) :
    (k.descFactorial n : ℝ≥0∞) / (n.factorial : ℝ≥0∞) = (k.choose n : ℝ≥0∞) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right (by exact_mod_cast Nat.factorial_ne_zero n)
    (ENNReal.natCast_ne_top _)

/-- The binomial expansion uses ordered factorial counts divided by `n!`. -/
theorem one_add_pow_eq_tsum_descFactorial (r : ℝ≥0∞) (k : ℕ) :
    (1 + r) ^ k = ∑' n : ℕ, r ^ n / (n.factorial : ℝ≥0∞) * (k.descFactorial n : ℝ≥0∞) := by
  symm
  calc
    _ = ∑ n ∈ Finset.range (k + 1), r ^ n / (n.factorial : ℝ≥0∞) *
        (k.descFactorial n : ℝ≥0∞) := by
      apply tsum_eq_sum
      intro n hn
      have hkn : k < n := by
        have hh : k + 1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
        omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, mul_zero]
    _ = ∑ n ∈ Finset.range (k + 1), r ^ n * (k.choose n : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [div_eq_mul_inv, mul_assoc, mul_comm ((n.factorial : ℝ≥0∞)⁻¹),
        ← div_eq_mul_inv, ennreal_descFactorial_div_factorial]
    _ = (1 + r) ^ k := by simpa [mul_comm, add_comm] using (add_pow r 1 k).symm

/-- Exact positive generating expansion for any measurable natural-valued count. -/
theorem lintegral_one_add_pow_count_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℕ) (hN : Measurable N) (r : ℝ≥0∞) :
    (∫⁻ x, (1 + r) ^ N x ∂P) =
      ∑' n : ℕ, r ^ n / (n.factorial : ℝ≥0∞) * (∫⁻ x, (N x).descFactorial n ∂P) := by
  have hm (n : ℕ) : Measurable (fun x => ((N x).descFactorial n : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k.descFactorial n : ℝ≥0∞))).comp hN
  simp_rw [one_add_pow_eq_tsum_descFactorial]
  rw [lintegral_tsum (f := fun n x => r ^ n / (n.factorial : ℝ≥0∞) *
    ((N x).descFactorial n : ℝ≥0∞)) (fun n => (measurable_const.mul (hm n)).aemeasurable)]
  exact tsum_congr fun n => lintegral_const_mul _ (hm n)

/-- Exact generating expansion in the actual mixed-time correlation integrals. -/
theorem Determinantal.window_generating_expansion {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) (r : ℝ≥0∞) :
    (∫⁻ x, (1 + r) ^ spaceTimeWindowCount W x ∂P) =
      ∑' n : ℕ, r ^ n / (n.factorial : ℝ≥0∞) *
        (∫⁻ u in windowTuples W n, ENNReal.ofReal (correlationDet K J n u).re ∂spaceTimeReference J n) := by
  rw [lintegral_one_add_pow_count_eq_tsum P _ (measurable_spaceTimeWindowCount W hW)]
  simp_rw [h.expected_window_descFactorial J hJ W hW hWb]

/-- The generating series is bounded by an explicit geometric Hadamard majorant. -/
theorem Determinantal.window_generating_le {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (r : ℝ≥0∞) :
    (∫⁻ x, (1 + r) ^ spaceTimeWindowCount W x ∂P) ≤
      (1 - ENNReal.ofReal (Real.exp 1) * (r * (ENNReal.ofReal C * ∑ t : J, volume (W t))))⁻¹ := by
  rw [lintegral_one_add_pow_count_eq_tsum P _ (measurable_spaceTimeWindowCount W hW)]
  apply le_trans (ENNReal.tsum_le_tsum (fun n => ?_)) (tsum_hadamardGeneratingMajorant_le _)
  calc
    _ ≤ (r ^ n / (n.factorial : ℝ≥0∞)) *
        (ENNReal.ofReal ((n : ℝ) ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal C * ∑ t : J, volume (W t)) ^ n) :=
      mul_le_mul' le_rfl (h.expected_window_descFactorial_le J hJ W hW hWb C hC hK n)
    _ = hadamardGeneratingMajorant (r * (ENNReal.ofReal C * ∑ t : J, volume (W t))) n := by
      simp only [hadamardGeneratingMajorant, div_eq_mul_inv, mul_pow,
        mul_assoc, mul_left_comm, mul_comm]

theorem Determinantal.window_generating_lt_top {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t))
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ s t : J, ∀ y ∈ W s, ∀ z ∈ W t, ‖K s y t z‖ ≤ C) (r : ℝ≥0∞)
    (hr : ENNReal.ofReal (Real.exp 1) * (r * (ENNReal.ofReal C * ∑ t : J, volume (W t))) < 1) :
    (∫⁻ x, (1 + r) ^ spaceTimeWindowCount W x ∂P) < ⊤ :=
  (h.window_generating_le J hJ W hW hWb C hC hK r).trans_lt
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr))

/-- Positive-radius exponential moments follow from local kernel boundedness;
the radius is produced internally, rather than assumed as an analytic premise. -/
theorem Determinantal.exists_positive_window_generating_radius {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t)) :
    ∃ r : ℝ≥0, 0 < r ∧ (∫⁻ x, (1 + (r : ℝ≥0∞)) ^ spaceTimeWindowCount W x ∂P) < ⊤ := by
  obtain ⟨C, hC, hK⟩ := h.exists_window_kernel_bound J hJ W hWb
  let a := ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal C * ∑ t : J, volume (W t))
  have ha : a ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun t _ => (hWb t).measure_lt_top))).ne
  obtain ⟨r, hrpos, hr⟩ := ENNReal.exists_nnreal_pos_mul_lt ha (b := 1) one_ne_zero
  refine ⟨r, hrpos, h.window_generating_lt_top J hJ W hW hWb C hC hK r ?_⟩
  simpa only [a, mul_left_comm, mul_assoc] using hr

/-- An actual integrable real exponential of the mixed-time window count. -/
theorem Determinantal.exists_integrable_exp_windowCount {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ) (hJ : ↑J ⊆ S)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t)) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun x => Real.exp (t * (spaceTimeWindowCount W x : ℝ))) P := by
  obtain ⟨r, hr, hgen⟩ := h.exists_positive_window_generating_radius J hJ W hW hWb
  let t := Real.log (1 + (r : ℝ))
  have hr' : (0 : ℝ) < r := hr
  refine ⟨t, Real.log_pos (by linarith), ?_⟩
  have hm : Measurable (fun x => Real.exp (t * (spaceTimeWindowCount W x : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_spaceTimeWindowCount W hW)))
  have he (x : ℝ → Configuration) :
      ENNReal.ofReal (Real.exp (t * (spaceTimeWindowCount W x : ℝ))) =
        (1 + (r : ℝ≥0∞)) ^ spaceTimeWindowCount W x := by
    change ENNReal.ofReal (Real.exp (Real.log (1 + (r : ℝ)) * (spaceTimeWindowCount W x : ℝ))) = _
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp [ENNReal.ofReal_add]
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp
  simpa only [he] using hgen.ne

private theorem ennreal_exp_nat_eq_generating (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    ENNReal.ofReal (Real.exp (s * (k : ℝ))) =
      (1 + ENNReal.ofReal (Real.exp s - 1)) ^ k := by
  rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos s).le]
  congr 1
  have he : 1 ≤ Real.exp s := Real.one_le_exp_iff.mpr hs
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr he)]
  congr 1
  ring

private theorem natCount_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℕ) (hN : Measurable N) {t : ℝ}
    (hExp : Integrable (fun ω => Real.exp (t * (N ω : ℝ))) P) :
    Iio t ⊆ interior (integrableExpSet (fun ω => (N ω : ℝ)) P) := by
  apply interior_maximal ?_ isOpen_Iio
  intro s hs
  change Integrable (fun ω => Real.exp (s * (N ω : ℝ))) P
  have hm : Measurable (fun ω => Real.exp (s * (N ω : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hN))
  apply hExp.mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg _))

/-- Positive generating functions determine a natural-valued count law once
each count has one positive exponential moment. The analytic argument continues
the complex MGF to the imaginary axis and uses characteristic-function separation. -/
theorem natCount_law_eq_of_positive_generating_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (N : Ω → ℕ) (M : Ω' → ℕ) (hN : Measurable N) (hM : Measurable M)
    (hExpN : ∃ t : ℝ, 0 < t ∧ Integrable (fun ω => Real.exp (t * (N ω : ℝ))) P)
    (hExpM : ∃ t : ℝ, 0 < t ∧ Integrable (fun ω => Real.exp (t * (M ω : ℝ))) Q)
    (hgen : ∀ r : ℝ≥0∞, (∫⁻ ω, (1 + r) ^ N ω ∂P) = ∫⁻ ω, (1 + r) ^ M ω ∂Q) :
    P.map N = Q.map M := by
  obtain ⟨tN, htN, hEN⟩ := hExpN
  obtain ⟨tM, htM, hEM⟩ := hExpM
  let X := fun ω => (N ω : ℝ)
  let Y := fun ω => (M ω : ℝ)
  have hX : Measurable X := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hN
  have hY : Measurable Y := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hM
  let t₀ := min tN tM
  have ht₀ : 0 < t₀ := lt_min htN htM
  let U : Set ℂ := {z | z.re < t₀}
  have hAN : AnalyticOnNhd ℂ (complexMGF X P) U := analyticOnNhd_complexMGF.mono fun z hz =>
    natCount_interior_integrableExpSet P N hN hEN (lt_of_lt_of_le hz (min_le_left _ _))
  have hAM : AnalyticOnNhd ℂ (complexMGF Y Q) U := analyticOnNhd_complexMGF.mono fun z hz =>
    natCount_interior_integrableExpSet Q M hM hEM (lt_of_lt_of_le hz (min_le_right _ _))
  have hreal (s : ℝ) (hs : 0 ≤ s) : complexMGF X P (s : ℂ) = complexMGF Y Q (s : ℂ) := by
    have hlin : (∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω)) ∂Q := by
      simpa only [X, Y, ennreal_exp_nat_eq_generating s hs] using
        hgen (ENNReal.ofReal (Real.exp s - 1))
    have hInt : (∫ ω, Real.exp (s * X ω) ∂P) = ∫ ω, Real.exp (s * Y ω) ∂Q := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => Real.exp (s * X ω))
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Real.continuous_exp.measurable.comp (measurable_const.mul hX)).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (f := fun ω => Real.exp (s * Y ω))
          (ae_of_all _ fun _ => (Real.exp_pos _).le)
          (Real.continuous_exp.measurable.comp (measurable_const.mul hY)).aestronglyMeasurable]
      exact congrArg ENNReal.toReal hlin
    rw [complexMGF_ofReal, complexMGF_ofReal]
    exact congrArg (fun a : ℝ => (a : ℂ)) hInt
  have hU : IsPreconnected U :=
    ((convex_Iio t₀).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hzero : (0 : ℂ) ∈ U := by simpa only [U, mem_ofPred_eq, Complex.zero_re] using ht₀
  have hclosure : (0 : ℂ) ∈ closure
      ({z | complexMGF X P z = complexMGF Y Q z} \ {(0 : ℂ)}) := by
    have hz : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    apply mem_closure_of_tendsto hz
    refine Eventually.of_forall fun n => ⟨hreal _ (by positivity), ?_⟩
    simpa only [mem_singleton_iff] using
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
  have hEq := hAN.eqOn_of_preconnected_of_mem_closure hAM hU hzero hclosure
  have hRealLaw : P.map X = Q.map Y := by
    apply Measure.ext_of_charFun
    funext u
    rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
    exact hEq (by simpa [U] using ht₀)
  have hEmb : MeasurableEmbedding (fun k : ℕ => (k : ℝ)) :=
    (measurable_of_countable _).measurableEmbedding Nat.cast_injective
  apply hEmb.map_injective
  rw [Measure.map_map hEmb.measurable hN, Measure.map_map hEmb.measurable hM]
  exact hRealLaw



theorem Determinantal.windowCount_law_eq {S : Set ℝ} {P Q : ConfigurationLaw}
    {K : CorrelationKernel} (hP : Determinantal S P K) (hQ : Determinantal S Q K)
    (J : Finset ℝ) (hJ : ↑J ⊆ S) (W : J → Set ℝ)
    (hW : ∀ t, MeasurableSet (W t)) (hWb : ∀ t, Bornology.IsBounded (W t)) :
    P.map (spaceTimeWindowCount W) = Q.map (spaceTimeWindowCount W) := by
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hQ.1
  apply natCount_law_eq_of_positive_generating_eq P Q _ _
    (measurable_spaceTimeWindowCount W hW) (measurable_spaceTimeWindowCount W hW)
    (hP.exists_integrable_exp_windowCount J hJ W hW hWb)
    (hQ.exists_integrable_exp_windowCount J hJ W hW hWb)
  intro r
  rw [hP.window_generating_expansion J hJ W hW hWb r,
    hQ.window_generating_expansion J hJ W hW hWb r]

/-- In particular, the ordinary count in every bounded Borel spatial window
at one observation time has the same law for any two laws with the same kernel. -/
theorem Determinantal.single_window_count_law_eq {S : Set ℝ} {P Q : ConfigurationLaw}
    {K : CorrelationKernel} (hP : Determinantal S P K) (hQ : Determinantal S Q K)
    {t : ℝ} (ht : t ∈ S) {A : Set ℝ} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) :
    P.map (fun x => (x t).count A) = Q.map (fun x => (x t).count A) := by
  have he : spaceTimeWindowCount (J := {t}) (fun _ => A) = (fun x => (x t).count A) := by
    funext x
    change (∑ s : ({t} : Finset ℝ), (x s).count A) = (x t).count A
    simp
  have h := hP.windowCount_law_eq hQ {t}
    (by simpa using ht) (fun _ => A) (fun _ => hA) (fun _ => hAb)
  rw [he] at h
  exact h

end
end InfiniteDyson
