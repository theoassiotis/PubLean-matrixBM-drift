module

public import InfiniteDyson.UpperEnvelopeLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The absolutely convergent adjacent-drift edge in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15, (8.18). The limiting drift is
represented by its absolutely convergent compression series, without
postulating separate principal values for a merely lower-density limit. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section



def adjacentReciprocalProduct (x : ℤ → ℝ) (i k : ℤ) : ℝ :=
  1 / (|x (i+1)-x k| * |x i-x k|)

/-- The absolutely convergent source gap drift, as opposed to either
separate principal-value particle drift. -/
def absoluteAdjacentGapDrift (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  2 / realGaps x i - ∑' k : ℤ, gapCompressionTerm x i k

@[simp] theorem gapCompressionTerm_self (x : ℤ → ℝ) (i : ℤ) :
    gapCompressionTerm x i i = 0 := by simp [gapCompressionTerm]

@[simp] theorem gapCompressionTerm_succ (x : ℤ → ℝ) (i : ℤ) :
    gapCompressionTerm x i (i+1) = 0 := by simp [gapCompressionTerm]

theorem adjacentReciprocalProduct_nonneg (x : ℤ → ℝ) (i k : ℤ) :
    0 ≤ adjacentReciprocalProduct x i k := by unfold adjacentReciprocalProduct; positivity

/-- The regular lower configuration supplies an actual summable majorant,
including both infinite tails. -/
theorem RegularGaps.summable_adjacentReciprocalProduct
    {κ ρ p : ℝ} {x : ℤ → ℝ} (hx : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (i : ℤ) :
    Summable (adjacentReciprocalProduct x i) := by
  have hh := hx.summable_norm_resolvent_product hκ hρ (x (i+1) : ℂ) (x i : ℂ)
  convert hh using 1
  funext k
  simp only [adjacentReciprocalProduct, norm_mul, resolvent, norm_inv,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_sub_comm (x k) (x (i+1)), abs_sub_comm (x k) (x i)]
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Telescoping lower gap comparison gives the source compression bound
on an arbitrary finite particle interval, with its actual endpoints. -/
theorem gapCompressionTerm_le_regular_majorant
    {l u i k : ℤ} {x y : ℤ → ℝ} {M : ℝ}
    (hx : StrictMonoOn x (Icc l u)) (hy : StrictMono y)
    (hi : i ∈ Finset.Icc l u) (hi1 : i+1 ∈ Finset.Icc l u) (hk : k ∈ Finset.Icc l u)
    (hg : ∀ j ∈ Finset.Ico l u, realGaps y j ≤ realGaps x j)
    (hM : realGaps x i ≤ M) :
    gapCompressionTerm x i k ≤ M * adjacentReciprocalProduct y i k := by
  by_cases hki : k = i
  · subst k; simp [adjacentReciprocalProduct]
  by_cases hki1 : k = i+1
  · subst k; simp [adjacentReciprocalProduct]
  have hxp : 0 < realGaps x i := sub_pos.mpr (hx (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hi1) (by omega))
  have hM0 : 0 ≤ M := hxp.le.trans hM
  have hd₁ := abs_particle_sub_le_of_realGaps_le (hy.strictMonoOn (Icc l u)) hx hi1 hk hg
  have hd₀ := abs_particle_sub_le_of_realGaps_le (hy.strictMonoOn (Icc l u)) hx hi hk hg
  have hden : 0 < |y (i+1)-y k| * |y i-y k| := mul_pos
    (abs_pos.mpr (sub_ne_zero.mpr (fun h => hki1 (hy.injective h).symm)))
    (abs_pos.mpr (sub_ne_zero.mpr (fun h => hki (hy.injective h).symm)))
  have hd := mul_le_mul hd₁ hd₀ (abs_nonneg _) (abs_nonneg _)
  change realGaps x i / _ ≤ M * (1 / _)
  calc
    realGaps x i / _ ≤ M / (|x (i+1)-x k| * |x i-x k|) :=
      div_le_div_of_nonneg_right hM (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ M / (|y (i+1)-y k| * |y i-y k|) := div_le_div_of_nonneg_left hM0 hden hd
    _ = _ := by ring

/-- The exact finite drift identity with both zero diagonal terms retained,
so it can be passed to a sum over the fixed countable lattice. -/
theorem finiteGapDrift_eq_two_div_sub_compression_sum
    (J : Finset ℤ) (x : ℤ → ℝ) (i : ℤ)
    (hx : StrictMonoOn x (↑J : Set ℤ)) (hi : i ∈ J) (hi1 : i+1 ∈ J) :
    finiteGapDrift J x i = 2 / realGaps x i - ∑ k ∈ J, gapCompressionTerm x i k := by
  rw [finiteGapDrift_eq_two_div_sub_sum J x i hx hi hi1]
  congr 1
  change (∑ k ∈ (J.erase i).erase (i+1), gapCompressionTerm x i k) = _
  apply Finset.sum_subset (by intro k hk; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  intro k hk hnot
  have hh : k = i ∨ k = i+1 := by
    simp only [Finset.mem_erase] at hnot
    tauto
  rcases hh with rfl | rfl <;> simp

/-- Pointwise gap convergence gives every particle difference by finite
telescoping. No anchor convergence or choice of common translation is needed. -/
theorem particle_differences_tendsto_of_realGaps
    {X : ℕ → ℤ → ℝ} {x : ℤ → ℝ}
    (hgap : ∀ i, Tendsto (fun N => realGaps (X N) i) atTop (𝓝 (realGaps x i))) (i k : ℤ) :
    Tendsto (fun N => X N i-X N k) atTop (𝓝 (x i-x k)) := by
  have hh := (gapPrimitive_tendsto hgap i).sub (gapPrimitive_tendsto hgap k)
  simpa only [gapPrimitive_realGaps, sub_sub_sub_cancel_right] using hh

/-- The finite compression sums converge by the checked summable-majorant
argument. Active supports may be nonnested; eventual membership is enough. -/
theorem finite_compression_sums_tendsto
    {J : ℕ → Finset ℤ} {X : ℕ → ℤ → ℝ} {x : ℤ → ℝ} {bound : ℤ → ℝ} (i : ℤ)
    (hlabels : ∀ k, ∀ᶠ N in atTop, k ∈ J N)
    (hx : StrictMono x)
    (hgap : ∀ j, Tendsto (fun N => realGaps (X N) j) atTop (𝓝 (realGaps x j)))
    (hbound : Summable bound)
    (hdom : ∀ᶠ N in atTop, ∀ k, ‖if k ∈ J N then gapCompressionTerm (X N) i k else 0‖ ≤ bound k) :
    Tendsto (fun N => ∑ k ∈ J N, gapCompressionTerm (X N) i k)
      atTop (𝓝 (∑' k, gapCompressionTerm x i k)) := by
  classical
  have hpoint (k : ℤ) : Tendsto (fun N => if k ∈ J N then gapCompressionTerm (X N) i k else 0)
      atTop (𝓝 (gapCompressionTerm x i k)) := by
    by_cases hki : k = i
    · subst k; simp
    by_cases hki1 : k = i+1
    · subst k; simp
    have hd₁ := (particle_differences_tendsto_of_realGaps hgap (i+1) k).abs
    have hd₀ := (particle_differences_tendsto_of_realGaps hgap i k).abs
    have hd : |x (i+1)-x k| * |x i-x k| ≠ 0 := mul_ne_zero
      (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki1 (hx.injective h).symm)))
      (abs_ne_zero.mpr (sub_ne_zero.mpr (fun h => hki (hx.injective h).symm)))
    have hh := (hgap i).div (hd₁.mul hd₀) hd
    apply hh.congr'
    filter_upwards [hlabels k] with N hN
    simp only [ite_eq_left hN, gapCompressionTerm, Pi.div_apply]
  have hh := tendsto_tsum_of_dominated_convergence hbound hpoint hdom
  convert hh using 1
  funext N
  simpa only [Set.indicator, Finset.mem_coe] using
    (sum_eq_tsum_indicator (fun k => gapCompressionTerm (X N) i k) (J N))

/-- The removable finite drift edge of Proposition 8.15: actual finite
adjacent drifts converge to the absolutely convergent infinite compression
drift. The summable majorant is proved from a supplied regular lower row,
its gap comparison, and the finite distinguished-gap cap. -/
theorem finite_gap_drifts_tendsto_of_regular_lower
    {l u : ℕ → ℤ} {X : ℕ → ℤ → ℝ} {x y : ℤ → ℝ} {κ ρ p M : ℝ} (i : ℤ)
    (hlabels : ∀ k, ∀ᶠ N in atTop, k ∈ Finset.Icc (l N) (u N))
    (hx : StrictMono x) (hy : RegularGaps κ ρ p (realGaps y))
    (hκ : 0 < κ) (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hgap : ∀ j, Tendsto (fun N => realGaps (X N) j) atTop (𝓝 (realGaps x j)))
    (horder : ∀ᶠ N in atTop, StrictMonoOn (X N) (Icc (l N) (u N)))
    (hcompare : ∀ᶠ N in atTop, ∀ j ∈ Finset.Ico (l N) (u N), realGaps y j ≤ realGaps (X N) j)
    (hcap : ∀ᶠ N in atTop, realGaps (X N) i ≤ M) :
    Tendsto (fun N => finiteGapDrift (Finset.Icc (l N) (u N)) (X N) i)
      atTop (𝓝 (absoluteAdjacentGapDrift x i)) := by
  classical
  let bound := fun k => M * adjacentReciprocalProduct y i k
  have hs : Summable bound := (hy.summable_adjacentReciprocalProduct hκ hρ i).mul_left M
  have hdom : ∀ᶠ N in atTop, ∀ k,
      ‖if k ∈ Finset.Icc (l N) (u N) then gapCompressionTerm (X N) i k else 0‖ ≤ bound k := by
    filter_upwards [horder, hcompare, hcap, hlabels i, hlabels (i+1)] with N ho hc hM hi hi1
    intro k
    by_cases hk : k ∈ Finset.Icc (l N) (u N)
    · rw [ite_eq_left hk, Real.norm_eq_abs,
        abs_of_nonneg (gapCompressionTerm_nonneg
          (sub_pos.mpr (ho (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hi1) (by omega))).le)]
      exact gapCompressionTerm_le_regular_majorant ho hy.strictMono hi hi1 hk hc hM
    · rw [ite_eq_right hk, norm_zero]
      exact mul_nonneg hM0 (adjacentReciprocalProduct_nonneg y i k)
  have hc := finite_compression_sums_tendsto i hlabels hx hgap hs hdom
  have hpos : realGaps x i ≠ 0 := ne_of_gt (sub_pos.mpr (hx (by omega)))
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div (hgap i) hpos).sub hc
  apply hh.congr'
  filter_upwards [horder, hlabels i, hlabels (i+1)] with N ho hi hi1
  exact (finiteGapDrift_eq_two_div_sub_compression_sum _ _ _
    (by simpa only [Finset.coe_Icc] using ho) hi hi1).symm

end
end InfiniteDyson
