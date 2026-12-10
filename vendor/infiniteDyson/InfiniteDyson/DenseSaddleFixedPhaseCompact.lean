module

public import InfiniteDyson.DenseSaddleFixedPhaseProduct

/-! Uniform compact lower bounds for the normalized paired polynomials,
with the genuine finite root-free condition explicit. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace InfiniteDyson
noncomputable section

/-- Paired polynomials converge uniformly on every compact set. -/
theorem denseSaddlePairedPolynomial_tendstoUniformlyOn
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N => denseSaddlePairedPolynomial a N)
      (fun z => ∏' j, (1-z^2/(a (j+1):ℂ)^2)) atTop K := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  have hb (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ max R 1 :=
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hz : ‖z‖ ≤ R).trans
      (le_max_left _ _)
  have hn (j : ℕ) (z : ℂ) : ‖-z^2/(a (j+1):ℂ)^2‖ =
      ‖z‖^2*((a (j+1))⁻¹)^2 := by
    rw [norm_div,norm_neg,Complex.norm_pow,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs]
    simp [div_eq_mul_inv,inv_pow,sq_abs]
  have hcts (j : ℕ) :
      ContinuousOn (fun z : ℂ => -z ^ 2 / (a (j + 1) : ℂ) ^ 2) K :=
    (((continuous_id : Continuous (fun z : ℂ => z)).pow 2).neg.div_const
      ((a (j + 1) : ℂ) ^ 2)).continuousOn
  have hu := (hs.mul_left ((max R 1)^2)).hasProdUniformlyOn_nat_one_add
    (f := fun j (z : ℂ) => -z^2/(a (j+1):ℂ)^2) hK
    (Eventually.of_forall fun j z hz => by
      rw [hn]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg z) (hb z hz) 2) (sq_nonneg _))
    hcts
  change TendstoUniformlyOn (fun N z => ∏ j ∈ Finset.range N,
    (1-z^2/(a (j+1):ℂ)^2)) _ atTop K
  simpa only [sub_eq_add_neg,neg_div] using hu.tendstoUniformlyOn_finsetRange

/-- Uniform convergence of nonvanishing continuous functions on a compact
set bounds every finite member uniformly away from zero. -/
theorem exists_uniform_pos_le_norm_of_uniform_limit
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hc : ∀ n, ContinuousOn (F n) K) (hu : TendstoUniformlyOn F f atTop K)
    (hFn : ∀ n z, z ∈ K → F n z ≠ 0) (hf : ∀ z ∈ K, f z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ n z, z ∈ K → d ≤ ‖F n z‖ := by
  have hfc := hu.continuousOn (Frequently.of_forall hc)
  obtain ⟨d,hd,hdf⟩ := hK.exists_forall_le' hfc.norm (fun z hz => norm_pos_iff.mpr (hf z hz))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) (d/2) (by positivity))
  have hprefix : ∀ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n < M, ∀ z ∈ K, c ≤ ‖F n z‖ := by
    intro M
    induction M with
    | zero => exact ⟨1,zero_lt_one,fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ M ih =>
      obtain ⟨c,hcpos,hcbd⟩ := ih
      obtain ⟨e,he,heb⟩ := hK.exists_forall_le' (hc M).norm
        (fun z hz => norm_pos_iff.mpr (hFn M z hz))
      refine ⟨min c e, lt_min hcpos he, fun n hn z hz => ?_⟩
      by_cases hnM : n < M
      · exact (min_le_left _ _).trans (hcbd n hnM z hz)
      · have heq : n = M := by omega
        subst n
        exact (min_le_right _ _).trans (heb z hz)
  obtain ⟨c,hcpos,hcbd⟩ := hprefix N
  refine ⟨min c (d/2), lt_min hcpos (by positivity), fun n z hz => ?_⟩
  by_cases hn : n < N
  · exact (min_le_left _ _).trans (hcbd n hn z hz)
  · have hh := hN n (Nat.le_of_not_gt hn) z hz
    have hdist : ‖f z-F n z‖ < d/2 := by simpa only [dist_eq_norm] using hh
    exact (min_le_right _ _).trans (by linarith [norm_sub_norm_le (f z) (F n z), hdf z hz])

/-- A root-free fixed compact carrier has one lower product bound valid
for every truncation index, including the finite prefix. -/
theorem exists_denseSaddlePairedPolynomial_compact_lower
    {a : ℕ → ℝ} (hs : Summable (fun j : ℕ => (a (j+1))⁻¹^2))
    {K : Set ℂ} (hK : IsCompact K)
    (hroot : ∀ z ∈ K, ∀ j : ℕ, 1-z^2/(a (j+1):ℂ)^2 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ N z, z ∈ K → d ≤ ‖denseSaddlePairedPolynomial a N z‖ := by
  apply exists_uniform_pos_le_norm_of_uniform_limit hK
    (fun N => (by unfold denseSaddlePairedPolynomial; fun_prop))
    (denseSaddlePairedPolynomial_tendstoUniformlyOn hs hK)
  · intro N z hz
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hroot z hz j
  · intro z hz
    have hn : Summable (fun j : ℕ => ‖-z^2/(a (j+1):ℂ)^2‖) := by
      convert hs.mul_left (‖z‖^2) using 1
      ext j
      rw [norm_div,norm_neg,Complex.norm_pow,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs]
      simp [div_eq_mul_inv,inv_pow,sq_abs]
    simpa only [sub_eq_add_neg,neg_div] using
      tprod_one_add_ne_zero_of_summable
        (fun j => by simpa only [sub_eq_add_neg,neg_div] using hroot z hz j) hn

end
end InfiniteDyson
