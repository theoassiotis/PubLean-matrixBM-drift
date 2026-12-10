module

public import InfiniteDyson.DeterminantalMoments
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sequences

/-! Weak subsequences of the actual finite-time marginal laws. Local moment
passage uses continuous compactly supported configuration observables; no
factorial-correlation identification is assumed or asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators CompactlySupported

namespace InfiniteDyson
noncomputable section

set_option backward.isDefEq.respectTransparency.types false



theorem exists_weak_subsequence_of_tight
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → Measure E) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (ht : IsTightMeasureSet (range μ)) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ WeakLimit atTop (fun n => μ (φ n)) ν := by
  let μp : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, hμ n⟩
  have he : {ν : Measure E | ∃ η ∈ range μp, (η : Measure E) = ν} = range μ := by
    ext ν
    constructor
    · rintro ⟨η, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μp n, ⟨n, rfl⟩, rfl⟩
  have hc : IsCompact (closure (range μp)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa only [he] using ht)
  obtain ⟨ν, _, φ, hφ, hconv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨ν, ν.prop, φ, hφ, ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv

/-- The tail index, tail subsequence, and strictly increasing original indices
are retained explicitly when the determinantal domains contain `J` eventually. -/
theorem determinantal_marginals_exists_weak_subsequence
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (SN : ℕ → Set ℝ)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (SN N) (P N) (KN N))
    (hJ : ∀ᶠ N in atTop, (↑J : Set ℝ) ⊆ SN N)
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop) :
    ∃ N₀ : ℕ, ∃ ν : Measure (J → Configuration), IsProbabilityMeasure ν ∧
      ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
        (∀ n, ψ n = φ n + N₀) ∧ (∀ n, N₀ ≤ ψ n) ∧
        WeakLimit atTop (fun n => marginals J (P (ψ n))) ν := by
  obtain ⟨N₀, hprob, ht⟩ := determinantal_marginals_tight_of_eventual_time_domain
    J P SN KN K hD hJ hK hconv
  obtain ⟨ν, hν, φ, hφ, hw⟩ := exists_weak_subsequence_of_tight
    (fun n => marginals J (P (n + N₀))) (fun n => hprob _ (by omega)) ht
  exact ⟨N₀, ν, hν, φ, fun n => φ n + N₀, hφ,
    fun i j hij => Nat.add_lt_add_right (hφ hij) N₀,
    fun _ => rfl, fun _ => Nat.le_add_left _ _, hw⟩

/-- A uniform bound on a nonnegative continuous observable passes to an
actual weak limit, including unbounded observables. -/
theorem WeakLimit.lintegral_le_of_uniform_bound
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) {f : E → ℝ} (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    {B : ℝ≥0∞} (hB : ∀ n, (∫⁻ x, ENNReal.ofReal (f x) ∂μ n) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ B := by
  let μp : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, hμ n⟩
  let νp : ProbabilityMeasure E := ⟨ν, hν⟩
  have hconv : Tendsto μp atTop (𝓝 νp) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw
  have hp := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hfn (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG)
  apply hp.trans
  change atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂μ n) ≤ B
  calc
    _ ≤ atTop.liminf (fun _ : ℕ => B) := liminf_le_liminf (Eventually.of_forall hB)
    _ = B := liminf_const B

/-- A continuous, compact-window particle-count taper on the finite product. -/
def finiteWindowTest {J : Finset ℝ} (f : J → C_c(ℝ, ℝ)) (x : J → Configuration) : ℝ :=
  ∑ t : J, vagueTest (f t) (x t)

theorem continuous_finiteWindowTest {J : Finset ℝ} (f : J → C_c(ℝ, ℝ)) :
    Continuous (finiteWindowTest f) :=
  continuous_finsetSum _ fun t _ => (continuous_vagueTest (f t)).comp (continuous_apply t)

theorem finiteWindowTest_nonneg {J : Finset ℝ} (f : J → C_c(ℝ, ℝ))
    (hf : ∀ t y, 0 ≤ f t y) (x : J → Configuration) : 0 ≤ finiteWindowTest f x :=
  Finset.sum_nonneg fun t _ => integral_nonneg (hf t)

theorem vagueTest_le_count (f : C_c(ℝ, ℝ)) {W : Set ℝ}
    (hW : MeasurableSet W) (hWb : Bornology.IsBounded W)
    (hf : ∀ y, f y ≤ 1) (hfW : ∀ y ∉ W, f y = 0) (ξ : Configuration) :
    vagueTest f ξ ≤ (ξ.count W : ℝ) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hi : Integrable (W.indicator (fun _ : ℝ => (1 : ℝ))) ξ.mass :=
    (integrableOn_const hWb.measure_lt_top.ne).integrable_indicator hW
  have hbound := integral_mono (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    hi (fun y => ?_)
  · simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap,
      vagueTest, integral_indicator hW, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ, ξ.measure_eq_count hW hWb,
      ENNReal.toReal_natCast] using hbound
  · by_cases hy : y ∈ W
    · change f y ≤ W.indicator (fun _ : ℝ => (1 : ℝ)) y
      simpa only [indicator_of_mem hy] using hf y
    · change f y ≤ W.indicator (fun _ : ℝ => (1 : ℝ)) y
      simp only [hfW y hy, indicator_of_notMem hy, le_refl]

theorem finiteWindowTest_le_count {J : Finset ℝ} (f : J → C_c(ℝ, ℝ))
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t))
    (hf : ∀ t y, f t y ≤ 1) (hfW : ∀ t y, y ∉ W t → f t y = 0)
    (x : J → Configuration) : finiteWindowTest f x ≤ (finiteWindowCount W x : ℝ) := by
  unfold finiteWindowTest finiteWindowCount
  push_cast
  exact Finset.sum_le_sum fun t _ => vagueTest_le_count (f t) (hW t) (hWb t) (hf t) (hfW t) (x t)

/-- Uniform determinantal count bounds control every moment of a continuous
window taper under any weak subsequential limit. -/
theorem WeakLimit.finiteWindowTest_moment_le
    {J : Finset ℝ} {μ : ℕ → Measure (J → Configuration)} {ν : Measure (J → Configuration)}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop μ ν) (f : J → C_c(ℝ, ℝ))
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t))
    (hf0 : ∀ t y, 0 ≤ f t y) (hf1 : ∀ t y, f t y ≤ 1)
    (hfW : ∀ t y, y ∉ W t → f t y = 0) (k : ℕ) {B : ℝ≥0∞}
    (hB : ∀ n, (∫⁻ x, (finiteWindowCount W x : ℝ≥0∞) ^ k ∂μ n) ≤ B) :
    (∫⁻ x, ENNReal.ofReal ((finiteWindowTest f x) ^ k) ∂ν) ≤ B := by
  apply hw.lintegral_le_of_uniform_bound hμ hν (continuous_finiteWindowTest f |>.pow k)
    (fun x => pow_nonneg (finiteWindowTest_nonneg f hf0 x) k)
  intro n
  apply (lintegral_mono fun x => ?_).trans (hB n)
  have hx := finiteWindowTest_le_count f W hW hWb hf1 hfW x
  have hp := pow_le_pow_left₀ (finiteWindowTest_nonneg f hf0 x) hx k
  simpa only [Pi.pow_apply, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hp

/-- Every weak subsequential marginal limit inherits all compact-test local
moments, uniformly over nonnegative test families bounded by one in fixed
bounded windows. The bounds are derived from the determinantal kernels. -/
theorem determinantal_weakLimit_windowTest_moments
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (SN : ℕ → Set ℝ)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (SN N) (P N) (KN N))
    (hJ : ∀ᶠ N in atTop, (↑J : Set ℝ) ⊆ SN N)
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun n => marginals J (P (ψ n))) ν)
    (W : J → Set ℝ) (hW : ∀ t, MeasurableSet (W t))
    (hWb : ∀ t, Bornology.IsBounded (W t)) :
    ∃ B : ℕ → ℝ≥0∞, (∀ k, B k < ⊤) ∧
      ∀ f : J → C_c(ℝ, ℝ), (∀ t y, 0 ≤ f t y) → (∀ t y, f t y ≤ 1) →
        (∀ t y, y ∉ W t → f t y = 0) → ∀ k,
          (∫⁻ x, ENNReal.ofReal ((finiteWindowTest f x) ^ k) ∂ν) ≤ B k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hJ
  have hDt (N) : Determinantal (↑J : Set ℝ) (P (N + N₀)) (KN (N + N₀)) :=
    (hD _).restrict_times (hN₀ _ (by omega))
  have hconvt (s t : J) : TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN (N + N₀) s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop := by
    intro U hU q
    obtain ⟨V, hV, hN⟩ := hconv s t U hU q
    exact ⟨V, hV, (tendsto_add_atTop_nat N₀).eventually hN⟩
  obtain ⟨B, hB, hb⟩ := exists_uniform_marginal_windowCount_moment_bounds
    J (fun N => P (N + N₀)) (fun N => KN (N + N₀)) K hDt W hW hWb hK hconvt
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hψ.tendsto_atTop.eventually (eventually_ge_atTop N₀))
  have hwshift : WeakLimit atTop (fun n => marginals J (P (ψ (n + L)))) ν :=
    fun f => (hw f).comp (tendsto_add_atTop_nat L)
  refine ⟨B, hB, fun f hf0 hf1 hfW k => ?_⟩
  apply hwshift.finiteWindowTest_moment_le
    (fun n => @isProbabilityMeasure_marginals J (P (ψ (n + L))) (hD _).1)
    hν f W hW hWb hf0 hf1 hfW k
  intro n
  have hge : N₀ ≤ ψ (n + L) := hL _ (by omega)
  simpa only [Nat.sub_add_cancel hge] using hb (ψ (n + L) - N₀) k

theorem count_le_vagueTest (f : C_c(ℝ, ℝ)) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hf : ∀ y, 0 ≤ f y) (hfA : ∀ y ∈ A, 1 ≤ f y) (ξ : Configuration) :
    (ξ.count A : ℝ) ≤ vagueTest f ξ := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hi : Integrable (A.indicator (fun _ : ℝ => (1 : ℝ))) ξ.mass :=
    (integrableOn_const hAb.measure_lt_top.ne).integrable_indicator hA
  have hbound := integral_mono hi
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) (fun y => ?_)
  · simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap,
      vagueTest, integral_indicator hA, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply_univ, ξ.measure_eq_count hA hAb,
      ENNReal.toReal_natCast] using hbound
  · change A.indicator (fun _ : ℝ => (1 : ℝ)) y ≤ f y
    by_cases hy : y ∈ A
    · simpa only [indicator_of_mem hy] using hfA y hy
    · simpa only [indicator_of_notMem hy] using hf y

/-- A fixed continuous compactly supported taper equal to one on the compact
window, and zero outside its closed unit thickening. -/
def compactWindowTaper (A : Set ℝ) (hA : IsCompact A) : C_c(ℝ, ℝ) := by
  let f : ℝ → ℝ := fun y => (thickenedIndicator (by norm_num : (0 : ℝ) < 1) A y : ℝ)
  have hc : Continuous f :=
    NNReal.continuous_coe.comp (thickenedIndicator (by norm_num : (0 : ℝ) < 1) A).continuous
  have hz (y : ℝ) (hy : y ∉ Metric.cthickening 1 A) : f y = 0 := by
    have hy' : y ∉ Metric.thickening 1 A :=
      fun h => hy (Metric.thickening_subset_cthickening_of_le le_rfl A h)
    simp only [f, thickenedIndicator_zero (by norm_num : (0 : ℝ) < 1) A hy', NNReal.coe_zero]
  refine ⟨⟨f, hc⟩, HasCompactSupport.of_support_subset_isCompact (hA.cthickening (r := 1)) ?_⟩
  intro y hy
  by_contra h
  change f y ≠ 0 at hy
  exact hy (hz y h)

theorem compactWindowTaper_nonneg (A : Set ℝ) (hA : IsCompact A) (y : ℝ) :
    0 ≤ compactWindowTaper A hA y := NNReal.coe_nonneg _

theorem compactWindowTaper_le_one (A : Set ℝ) (hA : IsCompact A) (y : ℝ) :
    compactWindowTaper A hA y ≤ 1 := by
  exact_mod_cast thickenedIndicator_le_one (by norm_num : (0 : ℝ) < 1) A y

theorem compactWindowTaper_one (A : Set ℝ) (hA : IsCompact A) {y : ℝ} (hy : y ∈ A) :
    compactWindowTaper A hA y = 1 := by
  change ((thickenedIndicator (by norm_num : (0 : ℝ) < 1) A y : ℝ≥0) : ℝ) = 1
  rw [thickenedIndicator_one _ _ hy, NNReal.coe_one]

theorem compactWindowTaper_zero (A : Set ℝ) (hA : IsCompact A) {y : ℝ}
    (hy : y ∉ Metric.cthickening 1 A) : compactWindowTaper A hA y = 0 := by
  change ((thickenedIndicator (by norm_num : (0 : ℝ) < 1) A y : ℝ≥0) : ℝ) = 0
  have hy' : y ∉ Metric.thickening 1 A :=
    fun h => hy (Metric.thickening_subset_cthickening_of_le le_rfl A h)
  rw [thickenedIndicator_zero _ _ hy', NNReal.coe_zero]

/-- Every actual weak subsequential finite-marginal limit has all local
compact-window count moments. The proof uses continuous window tapers and the
already checked determinantal count bounds, without an identification law. -/
theorem determinantal_weakLimit_compactWindowCount_moments
    (J : Finset ℝ) (P : ℕ → ConfigurationLaw) (SN : ℕ → Set ℝ)
    (KN : ℕ → CorrelationKernel) (K : CorrelationKernel)
    (hD : ∀ N, Determinantal (SN N) (P N) (KN N))
    (hJ : ∀ᶠ N in atTop, (↑J : Set ℝ) ⊆ SN N)
    (hK : ∀ s t : J, Continuous (fun q : ℝ × ℝ => K s q.1 t q.2))
    (hconv : ∀ s t : J, TendstoLocallyUniformly
      (fun N (q : ℝ × ℝ) => KN N s q.1 t q.2)
      (fun q : ℝ × ℝ => K s q.1 t q.2) atTop)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    {ν : Measure (J → Configuration)} (hν : IsProbabilityMeasure ν)
    (hw : WeakLimit atTop (fun n => marginals J (P (ψ n))) ν)
    (A : J → Set ℝ) (hA : ∀ t, IsCompact (A t)) :
    ∃ B : ℕ → ℝ≥0∞, (∀ k, B k < ⊤) ∧ ∀ k,
      (∫⁻ x, (finiteWindowCount A x : ℝ≥0∞) ^ k ∂ν) ≤ B k := by
  let f := fun t => compactWindowTaper (A t) (hA t)
  obtain ⟨B, hB, hb⟩ := determinantal_weakLimit_windowTest_moments
    J P SN KN K hD hJ hK hconv ψ hψ hν hw (fun t => Metric.cthickening 1 (A t))
    (fun _ => Metric.isClosed_cthickening.measurableSet) (fun t => (hA t).cthickening.isBounded)
  refine ⟨B, hB, fun k => (lintegral_mono fun x => ?_).trans
    (hb f (fun t => compactWindowTaper_nonneg (A t) (hA t))
      (fun t => compactWindowTaper_le_one (A t) (hA t))
      (fun t _ hy => compactWindowTaper_zero (A t) (hA t) hy) k)⟩
  have hx : (finiteWindowCount A x : ℝ) ≤ finiteWindowTest f x := by
    unfold finiteWindowCount finiteWindowTest
    push_cast
    exact Finset.sum_le_sum fun t _ => count_le_vagueTest (f t)
      (hA t).measurableSet (hA t).isBounded
      (compactWindowTaper_nonneg (A t) (hA t))
      (fun y hy => (compactWindowTaper_one (A t) (hA t) hy).ge) (x t)
  have hp := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hx k)
  simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hp

end
end InfiniteDyson
