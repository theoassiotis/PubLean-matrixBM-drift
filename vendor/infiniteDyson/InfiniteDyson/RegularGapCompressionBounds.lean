module

public import InfiniteDyson.EnvelopeGapDriftLimit

/-! Compact path bounds for the reciprocal-product majorant in Assiotis–Li,
arXiv:2609.26386v1, (8.18). Both tails are controlled by the supplied
regular lower path, and the finitely many exceptional terms are continuous. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Exact real reciprocal-product representation, including zero diagonal terms. -/
theorem adjacentReciprocalProduct_eq_norm (x : ℤ → ℝ) (i k : ℤ) :
    adjacentReciprocalProduct x i k =
      ‖resolvent (x k) (x (i+1) : ℂ) * resolvent (x k) (x i : ℂ)‖ := by
  simp only [adjacentReciprocalProduct, norm_mul, resolvent, norm_inv,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_sub_comm (x k) (x (i+1)), abs_sub_comm (x k) (x i)]
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Noncollision makes every fixed reciprocal-product path continuous;
the two diagonal paths are identically zero. -/
theorem continuous_adjacentReciprocalProduct {x : Time → ℤ → ℝ}
    (hc : ∀ j, Continuous (fun t => x t j)) (hx : ∀ t, StrictMono (x t)) (i k : ℤ) :
    Continuous (fun t => adjacentReciprocalProduct (x t) i k) := by
  by_cases hki : k = i
  · subst k; simpa [adjacentReciprocalProduct] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  by_cases hki1 : k = i+1
  · subst k; simpa [adjacentReciprocalProduct] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  apply continuous_const.div (((hc (i+1)).sub (hc k)).abs.mul ((hc i).sub (hc k)).abs)
  intro t
  exact mul_ne_zero
    (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki1 ((hx t).injective h).symm)))
    (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki ((hx t).injective h).symm)))

/-- The complete reciprocal-product majorant is continuous on every compact
interval of a regular lower path. The proof uses the checked two-tail
summable resolvent majorant and actual continuity of finite sums. -/
theorem RegularGapPath.continuousOn_tsum_adjacentReciprocalProduct
    {x : Time → ℤ → ℝ} {κ ρ p : ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (i : ℤ) (T : Time) :
    ContinuousOn (fun t => ∑' k : ℤ, adjacentReciprocalProduct (x t) i k) (Icc 0 T) := by
  have hc (j : ℤ) := h.continuous_particle hanchor j
  let A := compactPrefixAbs (fun t => x t 0-x t (i+1)) T
  let B := compactPrefixAbs (fun t => x t 0-x t i) T
  obtain ⟨D, M, hDM⟩ := h.2.2 T
  have hA (t : Time) (ht : t ∈ Icc 0 T) : ‖(x t 0 : ℂ)-(x t (i+1) : ℂ)‖ ≤ A := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, A, B, Pi.sub_apply] using!
      le_compactPrefixAbs ((hc 0).sub (hc (i+1))) ht.2
  have hB (t : Time) (ht : t ∈ Icc 0 T) : ‖(x t 0 : ℂ)-(x t i : ℂ)‖ ≤ B := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, A, B, Pi.sub_apply] using!
      le_compactPrefixAbs ((hc 0).sub (hc i)) ht.2
  obtain ⟨u, hu, hb⟩ := resolvent_product_powers_summable_majorant hκ hρ
    (fun t _ j => h.1 t j) (fun t ht => hDM t ht.2) hA hB 1 1 (by norm_num)
  have hb' : ∀ᶠ k : ℤ in cofinite, ∀ t ∈ Icc 0 T,
      ‖adjacentReciprocalProduct (x t) i k‖ ≤ u k := by
    filter_upwards [hb] with k hk t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (adjacentReciprocalProduct_nonneg _ _ _),
      adjacentReciprocalProduct_eq_norm]
    simpa only [pow_one] using hk t ht
  have hsum := tendstoUniformlyOn_tsum_of_cofinite_eventually hu hb'
  apply hsum.continuousOn
  apply (Eventually.of_forall _).frequently
  intro I
  exact (continuous_finsetSum I (fun k _ => continuous_adjacentReciprocalProduct hc
    (fun t => (h.regularGaps_at t).strictMono) i k)).continuousOn

/-- A regular lower path supplies a finite, nonnegative bound for the
whole reciprocal-product series, uniformly over a compact interval. -/
theorem RegularGapPath.exists_compact_reciprocalProduct_cap
    {x : Time → ℤ → ℝ} {κ ρ p : ℝ} (h : RegularGapPath κ ρ p x)
    (hanchor : Continuous (fun t => x t 0)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (i : ℤ) (T : Time) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≤ T, (∑' k : ℤ, adjacentReciprocalProduct (x t) i k) ≤ A := by
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    (h.continuousOn_tsum_adjacentReciprocalProduct hanchor hκ hρ i T)
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro t ht
  exact (hA ⟨t, ⟨zero_le, ht⟩, rfl⟩).trans (le_max_left _ _)

/-- The full finite drift has the source's integrable-majorant shape,
with both the repulsion and compression terms bounded by the lower row. -/
theorem norm_finiteGapDrift_le_regular_majorant
    {l u i : ℤ} {x y : ℤ → ℝ} {M κ ρ p : ℝ}
    (hx : StrictMonoOn x (Icc l u)) (hy : RegularGaps κ ρ p (realGaps y))
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hi : i ∈ Finset.Icc l u) (hi1 : i+1 ∈ Finset.Icc l u)
    (hg : ∀ j ∈ Finset.Ico l u, realGaps y j ≤ realGaps x j)
    (hM : realGaps x i ≤ M) :
    ‖finiteGapDrift (Finset.Icc l u) x i‖ ≤
      2 / realGaps y i + M * ∑' k : ℤ, adjacentReciprocalProduct y i k := by
  have hxp : 0 < realGaps x i := sub_pos.mpr (hx (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hi1) (by omega))
  have hM0 : 0 ≤ M := hxp.le.trans hM
  have hgap := hg i (by simp only [Finset.mem_Icc] at hi hi1; simp only [Finset.mem_Ico]; omega)
  have hs := (hy.summable_adjacentReciprocalProduct hκ hρ i).mul_left M
  have hcs : (∑ k ∈ Finset.Icc l u, gapCompressionTerm x i k) ≤
      M * ∑' k : ℤ, adjacentReciprocalProduct y i k := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc l u, M * adjacentReciprocalProduct y i k :=
        Finset.sum_le_sum (fun k hk => gapCompressionTerm_le_regular_majorant hx hy.strictMono hi hi1 hk hg hM)
      _ ≤ ∑' k : ℤ, M * adjacentReciprocalProduct y i k :=
        hs.sum_le_tsum _ (fun k _ => mul_nonneg hM0 (adjacentReciprocalProduct_nonneg _ _ _))
      _ = _ := tsum_mul_left
  rw [finiteGapDrift_eq_two_div_sub_compression_sum _ _ _
    (by simpa only [Finset.coe_Icc] using hx) hi hi1, Real.norm_eq_abs]
  calc
    _ ≤ |2 / realGaps x i| + |∑ k ∈ Finset.Icc l u, gapCompressionTerm x i k| := abs_sub _ _
    _ = 2 / realGaps x i + ∑ k ∈ Finset.Icc l u, gapCompressionTerm x i k := by
      rw [abs_of_nonneg (div_nonneg (by norm_num) hxp.le),
        abs_of_nonneg (Finset.sum_nonneg (fun k _ => gapCompressionTerm_nonneg hxp.le))]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by norm_num) (hy.1 i) hgap) hcs

end
end InfiniteDyson
