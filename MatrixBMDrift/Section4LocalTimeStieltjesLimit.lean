module

public import InterlacingDiffusions.Reflection.StieltjesMesh
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure







@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions.Reflection

namespace MatrixBMDrift

private theorem stieltjes_integral_increment (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {T a b : ℝ≥0} (hL : IntegrableOn L (Icc 0 T) k.measure)
    (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in Ioc a b, L t ∂k.measure) =
      (∫ t in Ioc 0 b, L t ∂k.measure) - (∫ t in Ioc 0 a, L t ∂k.measure) := by
  have h₁ : IntegrableOn L (Ioc 0 a) k.measure := hL.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans (hab.trans hb)⟩)
  have h₂ : IntegrableOn L (Ioc a b) k.measure := hL.mono_set (by
    intro t ht; exact ⟨zero_le, ht.2.trans hb⟩)
  have h := setIntegral_union (μ := k.measure) (f := L)
    (Ioc_disjoint_Ioc_of_le (show a ≤ a from le_rfl)) measurableSet_Ioc h₁ h₂
  rw [Ioc_union_Ioc_eq_Ioc (show 0 ≤ a from zero_le) hab] at h
  linarith

private theorem sum_uniform_stieltjes_integral (k : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {T : ℝ≥0} (hL : IntegrableOn L (Icc 0 T) k.measure)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.range n,
      ∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure) =
      ∫ t in Icc 0 T, L t ∂k.measure := by
  calc
    _ = ∑ i ∈ Finset.range n,
        ((∫ t in Ioc 0 (uniformTime T n (i + 1)), L t ∂k.measure) -
         (∫ t in Ioc 0 (uniformTime T n i), L t ∂k.measure)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact stieltjes_integral_increment k hL (monotone_uniformTime T n (Nat.le_succ i))
        (uniformTime_mem T (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).2
    _ = ∫ t in Icc 0 T, L t ∂k.measure := by
      rw [Finset.sum_range_sub (fun i => ∫ t in Ioc 0 (uniformTime T n i), L t ∂k.measure) n]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
      simp only [uniformTime, div_mul_cancel₀ T hn', Nat.cast_zero, mul_zero,
        Ioc_self, setIntegral_empty, sub_zero]
      exact (integral_Icc_eq_integral_Ioc' (stieltjes_measure_singleton_zero k)).symm

/-- A single sufficiently fine mesh approximates every continuous Stieltjes
integrator with a common bound on its total interval mass. -/
theorem uniformStieltjesSum_uniform_error {L : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hL : ContinuousOn L (Icc 0 T)) {V η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (k : StieltjesFunction ℝ≥0), k T-k 0 ≤ V →
      |uniformStieltjesSum k L T N - ∫ t in Icc 0 T, L t ∂k.measure| ≤ η*V := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hL
  obtain ⟨δ,hδ,hcontrol⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  have hsmall : ∀ᶠ n : ℕ in atTop, (T : ℝ) / n < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let n := max N 1
  have hn0 : n ≠ 0 := by dsimp [n]; omega
  refine ⟨n,hn0,fun k hk => ?_⟩
  have hLi : IntegrableOn L (Icc 0 T) k.measure := hL.integrableOn_Icc
  have hlocal (i : ℕ) (hi : i < n) :
      |L (uniformTime T n i) * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) -
        (∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure)| ≤
        η * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) := by
    let a := uniformTime T n i
    let b := uniformTime T n (i + 1)
    have hab : a ≤ b := monotone_uniformTime T n (Nat.le_succ i)
    have hbT : b ≤ T := (uniformTime_mem T (Nat.succ_le_of_lt hi)).2
    have hfinite : k.measure (Ioc a b) < ∞ := by
      rw [k.measure_Ioc]; exact ENNReal.ofReal_lt_top
    have hreal : k.measure.real (Ioc a b) = k b - k a := by
      rw [Measure.real, k.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (k.mono hab))]
    have hconst : IntegrableOn (fun _ : ℝ≥0 => L a) (Ioc a b) k.measure :=
      integrableOn_const hfinite.ne
    have hsub : IntegrableOn L (Ioc a b) k.measure := hLi.mono_set (by
      intro t ht; exact ⟨zero_le, ht.2.trans hbT⟩)
    have heq : L a * (k b - k a) - (∫ t in Ioc a b, L t ∂k.measure) =
        ∫ t in Ioc a b, (L a - L t) ∂k.measure := by
      rw [integral_sub hconst hsub, setIntegral_const, hreal, smul_eq_mul, mul_comm]
    change |L a * (k b - k a) - (∫ t in Ioc a b, L t ∂k.measure)| ≤ η * (k b - k a)
    rw [heq, ← Real.norm_eq_abs, ← hreal]
    apply norm_setIntegral_le_of_norm_le_const hfinite
    intro t ht
    have hdist : dist a t ≤ dist b a := by
      rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ht.1.le)),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
      have htb : (t : ℝ) ≤ b := by exact_mod_cast ht.2
      linarith
    have hmesh : dist a t < δ := lt_of_le_of_lt hdist (by
      change dist (uniformTime T n (i + 1)) (uniformTime T n i) < δ
      rw [uniformTime_dist]; exact hN n (le_max_left N 1))
    have hc := hcontrol a (uniformTime_mem T hi.le) t ⟨zero_le, ht.2.trans hbT⟩ hmesh
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hc.le
  have hsum := sum_uniform_stieltjes_integral k hLi hn0
  rw [uniformStieltjesSum, ← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        |L (uniformTime T n i) * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) -
          (∫ t in Ioc (uniformTime T n i) (uniformTime T n (i + 1)), L t ∂k.measure)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n,
        η * (k (uniformTime T n (i + 1)) - k (uniformTime T n i)) :=
      Finset.sum_le_sum fun i hi => hlocal i (Finset.mem_range.mp hi)
    _ = η * (k T-k 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => k (uniformTime T n i)) n]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0
      simp [uniformTime, div_mul_cancel₀ T hn']
    _ ≤ η*V := mul_le_mul_of_nonneg_left hk hη.le

/-- Pointwise convergence of cumulative functions implies convergence of their
actual Stieltjes integrals against every fixed continuous weight on a compact
prefix. Only the countable collection of uniform mesh evaluation times is used. -/
theorem stieltjesIntegral_tendsto_of_cumulative
    (k : ℕ → StieltjesFunction ℝ≥0) (K : StieltjesFunction ℝ≥0)
    {L : ℝ≥0 → ℝ} {T : ℝ≥0} (hL : ContinuousOn L (Icc 0 T))
    (hmesh : ∀ n i : ℕ, Tendsto (fun m => k m (uniformTime T n i)) atTop
      (𝓝 (K (uniformTime T n i))))
    (hT : Tendsto (fun m => k m T) atTop (𝓝 (K T))) :
    Tendsto (fun m => ∫ t in Icc 0 T, L t ∂(k m).measure) atTop
      (𝓝 (∫ t in Icc 0 T, L t ∂K.measure)) := by
  have hzero : Tendsto (fun m => k m 0) atTop (𝓝 (K 0)) := by simpa [uniformTime] using hmesh 0 0
  let V : ℝ := K T-K 0+1
  have hV : 0 < V := by
    have := K.mono (show 0 ≤ T from zero_le)
    dsimp [V]; linarith
  have hbound : ∀ᶠ m in atTop, k m T-k m 0 ≤ V := by
    exact ((hT.sub hzero).eventually (gt_mem_nhds (by dsimp [V]; linarith))).mono fun m hm => hm.le
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε/(4*V)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hV)
  obtain ⟨N,hN,herror⟩ := uniformStieltjesSum_uniform_error hL (V := V) hη
  have hsum : Tendsto (fun m => uniformStieltjesSum (k m) L T N) atTop
      (𝓝 (uniformStieltjesSum K L T N)) := by
    apply tendsto_finsetSum
    intro i hi
    exact tendsto_const_nhds.mul ((hmesh N (i+1)).sub (hmesh N i))
  have hnear := (Metric.tendsto_atTop.mp hsum) (ε/2) (half_pos hε)
  obtain ⟨M,hM⟩ := hnear
  obtain ⟨B,hB⟩ := eventually_atTop.mp hbound
  refine ⟨max M B,fun m hm => ?_⟩
  have hfirst := herror (k m) (hB m (le_trans (le_max_right _ _) hm))
  have hlast := herror K (by dsimp [V]; linarith)
  have hmiddle := hM m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq] at hmiddle ⊢
  have hηeq : η*V = ε/4 := by dsimp [η]; field_simp
  have htriangle := abs_add_le
    ((∫ t in Icc 0 T, L t ∂(k m).measure)-uniformStieltjesSum (k m) L T N)
    (uniformStieltjesSum (k m) L T N-(∫ t in Icc 0 T, L t ∂K.measure))
  have htriangle' := abs_add_le
    (uniformStieltjesSum (k m) L T N-uniformStieltjesSum K L T N)
    (uniformStieltjesSum K L T N-(∫ t in Icc 0 T, L t ∂K.measure))
  rw [abs_sub_comm] at hfirst
  rw [hηeq] at hfirst hlast
  have hid (a b c : ℝ) : (a-b)+(b-c)=a-c := by ring
  rw [hid] at htriangle htriangle'
  linarith

/-- A countable family converging in measure admits one common subsequence
converging almost everywhere in every coordinate. -/
theorem exists_subsequence_ae_countable_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : ℕ → ℕ → Ω → ℝ} {g : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure P (f i) atTop (g i)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      ∀ i, Tendsto (fun n => f i (ns n) ω) atTop (𝓝 (g i ω)) := by
  have hsmall (n : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Finset.range (n+1),
      P {ω | 1/(n+1:ℝ) ≤ dist (f i m ω) (g i ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi' := (tendstoInMeasure_iff_dist.mp (h i)) (1/(n+1:ℝ)) (by positivity)
    have hp : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n := by
      exact pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))
    exact (hi'.eventually (gt_mem_nhds hp)).mono
      fun m hm => hm.le
  obtain ⟨ns,hns,hbound⟩ := Filter.extraction_forall_of_eventually hsmall
  refine ⟨ns,hns,ae_all_iff.mpr fun i => ?_⟩
  let E (n : ℕ) : Set Ω := if i ≤ n then
    {ω | 1/(n+1:ℝ) ≤ dist (f i (ns n) ω) (g i ω)} else ∅
  have hE (n : ℕ) : P (E n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    dsimp [E]
    split_ifs with hin
    · exact hbound n i (Finset.mem_range.mpr (by omega))
    · simp
  have hsum : (∑' n, P (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hn : ∀ᶠ n : ℕ in atTop, 1/(n+1:ℝ) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  have he : ∀ᶠ n : ℕ in atTop, dist (f i (ns n) ω) (g i ω) < ε := by
    filter_upwards [hω,hn,eventually_ge_atTop i] with n hen hne hin
    have hd : dist (f i (ns n) ω) (g i ω) < 1/(n+1:ℝ) := by
      simpa only [E,ite_eq_left hin,mem_ofPred_eq,not_le] using hen
    exact hd.trans hne
  exact eventually_atTop.mp he

/-- The actual weighted Stieltjes integral is measurable whenever its
integrator and weight have measurable deterministic-time evaluations and
continuous sample paths. This follows from the genuine mesh sums. -/
theorem stieltjesIntegral_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : Ω → StieltjesFunction ℝ≥0) (L : Ω → ℝ≥0 → ℝ) (T : ℝ≥0)
    (hkm : ∀ t, AEStronglyMeasurable (fun ω => k ω t) P)
    (hLm : ∀ t, AEStronglyMeasurable (fun ω => L ω t) P)
    (hkc : ∀ᵐ ω ∂P, Continuous (k ω))
    (hLc : ∀ᵐ ω ∂P, ContinuousOn (L ω) (Icc 0 T)) :
    AEStronglyMeasurable (fun ω => ∫ t in Icc 0 T, L ω t ∂(k ω).measure) P := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω => uniformStieltjesSum (k ω) (L ω) T n) P := by
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      (hLm _).mul ((hkm _).sub (hkm _))
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [hkc,hLc] with ω hk hL
  exact tendsto_uniformStieltjesSum (k ω) hk hL

/-- Random continuous cutoffs may be integrated against the actual regulator
measures after cumulative curvature convergence in measure at the countably
many uniform mesh points. Measurability of the weighted integrals remains an
explicit intermediate premise. -/
theorem stieltjesIntegral_tendstoInMeasure_of_cumulative
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (k : ℕ → Ω → StieltjesFunction ℝ≥0) (K : Ω → StieltjesFunction ℝ≥0)
    (L : Ω → ℝ≥0 → ℝ) (T : ℝ≥0)
    (hL : ∀ᵐ ω ∂P, ContinuousOn (L ω) (Icc 0 T))
    (hmesh : ∀ n i : ℕ, TendstoInMeasure P
      (fun m ω => k m ω (uniformTime T n i)) atTop
      (fun ω => K ω (uniformTime T n i)))
    (hT : TendstoInMeasure P (fun m ω => k m ω T) atTop (fun ω => K ω T))
    (hm : ∀ m, AEStronglyMeasurable
      (fun ω => ∫ t in Icc 0 T, L ω t ∂(k m ω).measure) P) :
    TendstoInMeasure P (fun m ω => ∫ t in Icc 0 T, L ω t ∂(k m ω).measure)
      atTop (fun ω => ∫ t in Icc 0 T, L ω t ∂(K ω).measure) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hns
  let time (j : ℕ) : ℝ≥0 := if j=0 then T else
    uniformTime T (Nat.unpair (j-1)).1 (Nat.unpair (j-1)).2
  have hc (j : ℕ) : TendstoInMeasure P (fun m ω => k (ns m) ω (time j)) atTop
      (fun ω => K ω (time j)) := by
    dsimp [time]
    split_ifs
    · exact hT.comp hns.tendsto_atTop
    · exact (hmesh _ _).comp hns.tendsto_atTop
  obtain ⟨ms,hms,hcommon⟩ := exists_subsequence_ae_countable_of_tendstoInMeasure P hc
  refine ⟨ms,hms,?_⟩
  filter_upwards [hL,hcommon] with ω hcont hconv
  apply stieltjesIntegral_tendsto_of_cumulative
    (fun m => k (ns (ms m)) ω) (K ω) hcont
  · intro n i
    simpa [time,Nat.unpair_pair] using hconv (Nat.pair n i+1)
  · simpa [time] using hconv 0

end MatrixBMDrift
