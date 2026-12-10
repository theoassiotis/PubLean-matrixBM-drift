module

public import InfiniteDyson.TruncatedLinearStatisticMoments
public import InfiniteDyson.WeakLimitIntegrals

/-! Passing the uniform even statistics estimate to the full cylinder laws. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal CompactlySupported Topology

namespace InfiniteDyson

private theorem norm_vagueTest_le_support_count (φ : C_c(ℝ, ℝ)) {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y, ‖φ y‖ ≤ M) (ξ : Configuration) :
    ‖vagueTest φ ξ‖ ≤ M * (ξ.count (tsupport (φ : ℝ → ℝ)) : ℝ) := by
  let K := tsupport (φ : ℝ → ℝ)
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  have hK : IsCompact K := φ.hasCompactSupport
  have hi : Integrable (φ : ℝ → ℝ) ξ.mass :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hKi : Integrable (K.indicator (fun _ : ℝ => M)) ξ.mass :=
    (integrableOn_const (hK.measure_lt_top (μ := ξ.mass)).ne).integrable_indicator hK.measurableSet
  calc
    _ ≤ ∫ x, ‖φ x‖ ∂ξ.mass := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.indicator (fun _ : ℝ => M) x ∂ξ.mass := by
      apply integral_mono hi.norm hKi
      intro x
      change ‖φ x‖ ≤ K.indicator (fun _ : ℝ => M) x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hφ x
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]
    _ = _ := by
      rw [integral_indicator hK.measurableSet, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, ξ.measure_eq_count hK.measurableSet hK.isBounded,
        ENNReal.toReal_natCast, mul_comm]

theorem Determinantal.memLp_vagueTest_eval {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    (φ : C_c(ℝ, ℝ)) {q : ℕ} (hq : q ≠ 0) :
    MemLp (fun x : ℝ → Configuration => vagueTest φ (x t)) (q : ℝ≥0∞) P := by
  let J : Finset ℝ := {t}
  let A := tsupport (φ : ℝ → ℝ)
  let W : J → Set ℝ := fun _ => A
  have hA : IsCompact A := φ.hasCompactSupport
  have hJ : ↑J ⊆ S := by simpa [J, Set.singleton_subset_iff] using ht
  have hC := h.all_windowCount_moments_finite J hJ W (fun _ => hA.measurableSet)
    (fun _ => hA.isBounded) q
  have hm := measurable_spaceTimeWindowCount W (fun _ => hA.measurableSet)
  have hcount : Integrable (fun x => (spaceTimeWindowCount W x : ℝ) ^ q) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => by positivity)).mp
    exact (by simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hC.ne)
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hφ y : ‖φ y‖ ≤ B := (hM y).trans (le_max_left _ _)
  let f (x : ℝ → Configuration) := vagueTest φ (x t)
  have hf : Measurable f := (continuous_vagueTest φ).measurable.comp (measurable_pi_apply t)
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by exact_mod_cast hq) (ENNReal.natCast_ne_top q)).mp
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  apply (hcount.const_mul (B ^ q)).mono' (hf.norm.pow_const q).aestronglyMeasurable
  filter_upwards with x
  have hbound : ‖f x‖ ≤ B * (spaceTimeWindowCount W x : ℝ) := by
    have hx : (x t).count A ≤ spaceTimeWindowCount W x := by
      exact Finset.single_le_sum (f := fun j : J => (x j).count (W j))
        (fun j _ => Nat.zero_le ((x j).count (W j)))
        (Finset.mem_univ (⟨t, by simp [J]⟩ : J))
    exact (norm_vagueTest_le_support_count φ hB hφ (x t)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hB)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound _

theorem Determinantal.integrable_finiteSourceStatistic_increment_pow
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel} (h : Determinantal S P K)
    (η : Configuration) (φ : C_c(ℝ, ℝ)) (s t : Time)
    (hs : s ≠ 0 → (s : ℝ) ∈ S) (ht : t ≠ 0 → (t : ℝ) ∈ S)
    {q : ℕ} (hq : q ≠ 0) :
    Integrable (fun x => |finiteSourceStatistic η φ t x - finiteSourceStatistic η φ s x| ^ q) P := by
  have : IsProbabilityMeasure P := h.1
  have hLp (u : Time) (hu : u ≠ 0 → (u : ℝ) ∈ S) :
      MemLp (finiteSourceStatistic η φ u) (q : ℝ≥0∞) P := by
    change MemLp (fun x => finiteSourceStatistic η φ u x) (q : ℝ≥0∞) P
    by_cases h0 : u = 0
    · simpa only [finiteSourceStatistic, ite_eq_left h0] using
        (memLp_const (p := (q : ℝ≥0∞)) (μ := P) (vagueTest φ η))
    · simpa only [finiteSourceStatistic, ite_eq_right h0] using h.memLp_vagueTest_eval (hu h0) φ hq
  have hh := ((hLp t ht).sub (hLp s hs)).integrable_norm_pow hq
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hh

theorem ExtendedInitial.vagueTest_spatialTruncate_eq_of_tsupport_subset {b L : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) (hL : b < L)
    (φ : C_c(ℝ, ℝ)) (hφ : tsupport (φ : ℝ → ℝ) ⊆ {x | |x| < L}) :
    vagueTest φ (w.spatialTruncate L).rootConfiguration = vagueTest φ w.rootConfiguration := by
  have hA : MeasurableSet {x : ℝ | |x| < L} := isOpen_lt continuous_abs continuous_const |>.measurableSet
  rw [vagueTest, vagueTest, ExtendedInitial.rootConfiguration_mass, ExtendedInitial.rootConfiguration_mass,
    w.rootMeasure_spatialTruncate hb hL, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ {x : ℝ | |x| < L}
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h))]

/-- Corollary 4.10 for the cylinder laws of the approximants, limit and all
finite spatial truncations. The time-zero statistic is the prescribed one.
The integrability follows from the actual determinantal local count moments. -/
theorem TheoremAConstruction.uniform_linearStatistic_evenMoment
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN)
    (T : Time) (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ w : ExtendedInitial b, (w = v ∨ ∃ n, w = u n) →
      ∀ s t : Time, s ≤ t → t ≤ T →
        (∫ x, |finiteSourceStatistic w.rootConfiguration φ t x -
          finiteSourceStatistic w.rootConfiguration φ s x| ^ (2*m) ∂Xi b w) ≤
            A * ((t - s : Time) : ℝ) ^ m ∧
        ∀ L : ℝ, b < L →
        (∫ x, |finiteSourceStatistic (w.spatialTruncate L).rootConfiguration φ t x -
          finiteSourceStatistic (w.spatialTruncate L).rootConfiguration φ s x| ^ (2*m)
          ∂Xi b (w.spatialTruncate L)) ≤ A * ((t - s : Time) : ℝ) ^ m := by
  obtain ⟨A, hA, hfinite⟩ := hXi.uniform_finiteTruncation_linearStatistic_evenMoment
    hb hemb h hroot hInfinite hsimpleN hsimple hsep T φ hφ hm
  refine ⟨A, hA, ?_⟩
  intro w hw s t hst ht
  refine ⟨?_, fun L hL => hfinite w hw L hL s t hst ht⟩
  by_cases ht0 : t = 0
  · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) zero_le
    have hm₀ : 2*m ≠ 0 := by omega
    simp [hs0, ht0, zero_pow hm₀, zero_pow hm.ne']
  have hzero : w.gamma2 = 0 := by
    rcases hw with rfl | ⟨n, rfl⟩
    · exact gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep
    · exact (hemb n).2.2
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  let L (n : ℕ) : ℝ := max b R + (n : ℝ) + 1
  have hL (n : ℕ) : b < L n := by
    dsimp [L]
    linarith [le_max_left b R, Nat.cast_nonneg (α := ℝ) n]
  have hSupp (n : ℕ) : tsupport (φ : ℝ → ℝ) ⊆ {x | |x| < L n} := by
    intro x hx
    have hx' := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'
    change |x| < L n
    dsimp [L]
    linarith [le_max_right b R, Nat.cast_nonneg (α := ℝ) n]
  have hLt : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro R'
    obtain ⟨n, hn⟩ := exists_nat_gt (R' - (max b R + 1))
    filter_upwards [eventually_ge_atTop n] with k hk
    dsimp [L]
    linarith [show (n : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  let wL (n : ℕ) := w.spatialTruncate (L n)
  have hTrunc : ExtendedInitial.Converges wL w := w.spatialTruncate_converges hzero hLt
  let J : Finset ℝ := ({(s : ℝ), (t : ℝ)} : Finset ℝ).filter (fun x => 0 < x)
  have hposR {u : Time} (hu : u ≠ 0) : 0 < (u : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hu)
  have hJ : ↑J ⊆ w.times := by
    intro x hx
    have hpos : 0 < x := (Finset.mem_filter.mp hx).2
    simp [ExtendedInitial.times, hzero, hpos]
  have htm : (t : ℝ) ∈ J := Finset.mem_filter.mpr
    ⟨by simp, hposR ht0⟩
  have hsm (hs : s ≠ 0) : (s : ℝ) ∈ J := Finset.mem_filter.mpr
    ⟨by simp, hposR hs⟩
  let F (y : J → Configuration) : ℝ :=
    |vagueTest φ (y ⟨t, htm⟩) -
      if hs : s = 0 then vagueTest φ w.rootConfiguration else vagueTest φ (y ⟨s, hsm hs⟩)| ^ (2*m)
  have hF : Continuous F := by
    by_cases hs : s = 0
    · simp only [F, dite_eq_left hs]
      exact (((continuous_vagueTest φ).comp (continuous_apply _)).sub continuous_const).abs.pow _
    · simp only [F, dite_eq_right hs]
      exact (((continuous_vagueTest φ).comp (continuous_apply _)).sub
        ((continuous_vagueTest φ).comp (continuous_apply _))).abs.pow _
  have hFn (y : J → Configuration) : 0 ≤ F y := by dsimp [F]; positivity
  let π (x : ℝ → Configuration) (j : J) : Configuration := x j
  have hπ : Measurable π := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  have hF_eq (x : ℝ → Configuration) :
      F (π x) = |finiteSourceStatistic w.rootConfiguration φ t x -
        finiteSourceStatistic w.rootConfiguration φ s x| ^ (2*m) := by
    by_cases hs : s = 0 <;> simp [F, π, finiteSourceStatistic, hs, ht0]
  have hFL_eq (n : ℕ) (x : ℝ → Configuration) :
      F (π x) = |finiteSourceStatistic (wL n).rootConfiguration φ t x -
        finiteSourceStatistic (wL n).rootConfiguration φ s x| ^ (2*m) := by
    have hStats := w.vagueTest_spatialTruncate_eq_of_tsupport_subset hb (hL n) φ (hSupp n)
    by_cases hs : s = 0 <;> simp [F, π, finiteSourceStatistic, hs, ht0, wL, hStats]
  let B := A * ((t - s : Time) : ℝ) ^ m
  have hB : 0 ≤ B := by positivity [B]
  have hz (n : ℕ) : (wL n).gamma2 = 0 := w.spatialTruncate_gamma2 _
  have hP (w' : ExtendedInitial b) : Determinantal w'.times (Xi b w') (extendedKernel w') :=
    (hXi b hb w').1
  have hQ0 (n : ℕ) : IsProbabilityMeasure (marginals J (Xi b (wL n))) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr (hP _).1
  have hQ : IsProbabilityMeasure (marginals J (Xi b w)) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr (hP _).1
  have hmarg := ((hXi b hb w).2.2.2 wL hTrunc).2 J hJ
  have hfi (n : ℕ) : Integrable (fun x => |finiteSourceStatistic (wL n).rootConfiguration φ t x -
      finiteSourceStatistic (wL n).rootConfiguration φ s x| ^ (2*m)) (Xi b (wL n)) :=
    (hP _).integrable_finiteSourceStatistic_increment_pow _ φ s t
      (fun hs => by simp [ExtendedInitial.times, hz n, hposR hs])
      (fun ht => by simp [ExtendedInitial.times, hz n, hposR ht]) (by omega)
  have hlim := hmarg.lintegral_le_of_uniform_bound hQ0 hQ hF hFn
    (B := ENNReal.ofReal B) (fun n => by
      change (∫⁻ y, ENNReal.ofReal (F y) ∂(Xi b (wL n)).map π) ≤ _
      rw [lintegral_map (hF.measurable.ennreal_ofReal) hπ]
      simp_rw [hFL_eq n]
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hfinite w hw (L n) (hL n) s t hst ht))
  change (∫⁻ y, ENNReal.ofReal (F y) ∂(Xi b w).map π) ≤ _ at hlim
  rw [lintegral_map hF.measurable.ennreal_ofReal hπ] at hlim
  simp_rw [hF_eq] at hlim
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)]
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hB)
  · exact (((hP w).integrable_finiteSourceStatistic_increment_pow _ φ s t
      (fun hs => by simp [ExtendedInitial.times, hzero, hposR hs])
      (fun ht => by simp [ExtendedInitial.times, hzero, hposR ht]) (by omega))).aestronglyMeasurable

end InfiniteDyson
