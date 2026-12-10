module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaProcess

/-! Compact-uniform convergence of monotone cumulative occupation processes
along almost-sure subsequences of every subsequence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- For monotone cumulative functions, convergence on all uniform mesh points
to a continuous limit implies uniform convergence on the compact prefix. -/
theorem tendstoUniformlyOn_of_monotone_mesh
    (F : ℕ → Time → ℝ) (K : Time → ℝ) (T : Time)
    (hF : ∀ m, Monotone (F m)) (hK : Continuous K)
    (hmesh : ∀ n i : ℕ, Tendsto (fun m => F m (uniformItoTime T n i)) atTop
      (𝓝 (K (uniformItoTime T n i)))) :
    TendstoUniformlyOn F K atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : (0:ℝ) < ε/3 := by positivity
  obtain ⟨δ,hδ,hcontrol⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hK.continuousOn) (ε/3) hε3
  have hwidth : Tendsto (fun n : ℕ => (T:ℝ)/(n+1:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_div,mul_zero,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (T:ℝ))
  obtain ⟨n,hn⟩ := (hwidth.eventually (gt_mem_nhds hδ)).exists
  have hend : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Finset.range (n+2),
      dist (F m (uniformItoTime T n i)) (K (uniformItoTime T n i)) < ε/3 := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact (hmesh n i).eventually (Metric.ball_mem_nhds _ hε3)
  filter_upwards [hend] with m hm t ht
  by_cases ht0 : t=0
  · subst t
    have hh := hm 0 (Finset.mem_range.mpr (by omega : 0 < n+2))
    rw [dist_comm]
    simpa only [uniformItoTime_zero] using hh.trans (by linarith : ε/3 < ε)
  · obtain ⟨i,hi,hbounds⟩ := uniformItoTime_cover T n
      (show (t:ℝ) ∈ Ioc (0:ℝ) (T:ℝ) from
        ⟨by exact_mod_cast (lt_of_le_of_ne (show (0:Time) ≤ t from bot_le) (Ne.symm ht0)),
          by exact_mod_cast ht.2⟩)
    have hi' : i+1 ≤ n+1 := by have := Finset.mem_range.mp hi; omega
    have hl : uniformItoTime T n i ≤ t := by exact_mod_cast hbounds.1.le
    have hu : t ≤ uniformItoTime T n (i+1) := by exact_mod_cast hbounds.2
    have hleftmem : uniformItoTime T n i ∈ Icc 0 T :=
      ⟨bot_le,uniformItoTime_le T n i (by omega)⟩
    have hrightmem : uniformItoTime T n (i+1) ∈ Icc 0 T :=
      ⟨bot_le,uniformItoTime_le T n (i+1) hi'⟩
    have hleftdist : dist (uniformItoTime T n i) t < δ := by
      rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hl))]
      have hb := uniformItoTime_next T n i
      have hu' : (t:ℝ) ≤ uniformItoTime T n (i+1) := by exact_mod_cast hu
      linarith
    have hrightdist : dist (uniformItoTime T n (i+1)) t < δ := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu))]
      have hb := uniformItoTime_next T n i
      have hl' : (uniformItoTime T n i:ℝ) ≤ t := by exact_mod_cast hl
      linarith
    have hkL := abs_lt.mp (show |K (uniformItoTime T n i)-K t| < ε/3 from
      hcontrol _ hleftmem t ht hleftdist)
    have hkU := abs_lt.mp (show |K (uniformItoTime T n (i+1))-K t| < ε/3 from
      hcontrol _ hrightmem t ht hrightdist)
    have hfL := abs_lt.mp (show |F m (uniformItoTime T n i)-K (uniformItoTime T n i)| < ε/3 from
      hm i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))
    have hfU := abs_lt.mp (show |F m (uniformItoTime T n (i+1))-K (uniformItoTime T n (i+1))| < ε/3 from
      hm (i+1) (Finset.mem_range.mpr (by omega)))
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor
    · linarith [hF m hu]
    · linarith [hF m hl]

/-- Every subsequence has a further subsequence converging almost surely
uniformly over the whole compact time prefix. Only countably many fixed-time
in-measure limits are needed; no random stopping or pathwise limit is assumed. -/
theorem exists_uniform_subsequence_of_cumulative_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Time → Ω → ℝ) (K : Time → Ω → ℝ) (T : Time)
    (hF : ∀ᵐ ω ∂P, ∀ m, Monotone (fun t => F m t ω))
    (hK : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hconv : ∀ t, TendstoInMeasure P (fun m => F m t) atTop (K t))
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun m t => F (ns (ms m)) t ω) (fun t => K t ω) atTop (Icc 0 T) := by
  let times (k : ℕ) := uniformItoTime T (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨ms,hms,hm⟩ := exists_subsequence_ae_countable_of_tendstoInMeasure P
    (f := fun k m => F (ns m) (times k)) (g := fun k => K (times k))
    (fun k => (hconv (times k)).comp hns.tendsto_atTop)
  refine ⟨ms,hms,?_⟩
  filter_upwards [hF,hK,hm] with ω hf hk hm
  apply tendstoUniformlyOn_of_monotone_mesh _ _ T (fun m => hf _) hk
  intro n i
  simpa only [times,Nat.unpair_pair] using hm (Nat.pair n i)

end MatrixBMDrift
