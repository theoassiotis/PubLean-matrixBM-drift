module

public import InfiniteDyson.TsaiDensityPropagationDrift
public import Mathlib.Analysis.PSeries

/-! The coordinatewise density beyond the outer truncation in Tsai's
Proposition 6.2, arXiv:1405.6692v3, (6.20)–(6.25). The distant remainder
is estimated by a square-summable tail after the logarithmic estimate
on a dense prefix. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

private theorem sum_inverseSquare_range_tail_le (μ n : ℕ) (hμ : 0 < μ) (hn : μ ≤ n) :
    (∑ j ∈ Finset.Ico μ n, (((j : ℝ) + 1)^2)⁻¹) ≤ (μ : ℝ)⁻¹ := by
  have he : (∑ j ∈ Finset.Ico μ n, (((j : ℝ) + 1)^2)⁻¹) =
      ∑ j ∈ Finset.Ioc μ n, ((j : ℝ)^2)⁻¹ := by
    apply Finset.sum_bij (fun j _ => j+1)
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
      omega
    · intro j _ k _ h
      omega
    · intro j hj
      simp only [Finset.mem_Ioc] at hj
      refine ⟨j-1, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro j _
      simp only [Nat.cast_add, Nat.cast_one]
  rw [he]
  exact (sum_Ioc_inv_sq_le_sub hμ.ne' hn).trans (sub_le_self _ (by positivity))

/-- One exterior side is bounded by a logarithm from its dense prefix and
a reciprocal-square tail on the less dense part. The estimate is uniform
in the finite cutoff n. -/
theorem sum_gapCompression_dense_prefix_le
    {Z a c : ℝ} (hZ : 0 ≤ Z) (ha : 0 < a) (hc : 0 < c)
    (A : ℕ → ℝ) (μ n : ℕ) (hμ : 0 < μ)
    (hbulk : ∀ j < μ, a*((j : ℝ)+1) ≤ A j)
    (hglobal : ∀ j : ℕ, c*((j : ℝ)+1) ≤ A j) :
    (∑ j ∈ Finset.range n, Z / (A j*(Z + A j))) ≤
      a⁻¹*(1+Real.log (1+Z/a)) + (Z/c^2)*(μ : ℝ)⁻¹ := by
  have hd (j : ℕ) : 0 < A j := (mul_pos hc (by positivity)).trans_le (hglobal j)
  have hhead (m : ℕ) (hm : m ≤ μ) :
      (∑ j ∈ Finset.range m, Z / (A j*(Z + A j))) ≤ a⁻¹*(1+Real.log (1+Z/a)) := by
    refine le_trans (Finset.sum_le_sum (fun j hj => ?_)) (sum_scaled_gapCompression_model_le_log hZ ha m)
    have hjμ : j < μ := (Finset.mem_range.mp hj).trans_le hm
    have hda : 0 < a*((j : ℝ)+1) := by positivity
    apply div_le_div_of_nonneg_left hZ (mul_pos hda (by positivity))
    exact mul_le_mul (hbulk j hjμ) (add_le_add le_rfl (hbulk j hjμ)) (by positivity) (hd j).le
  by_cases hn : μ ≤ n
  · rw [← Finset.sum_range_add_sum_Ico _ hn]
    have htail :
        (∑ j ∈ Finset.Ico μ n, Z / (A j*(Z + A j))) ≤ (Z/c^2)*(μ : ℝ)⁻¹ := by
      calc
        _ ≤ ∑ j ∈ Finset.Ico μ n, (Z/c^2)*(((j : ℝ)+1)^2)⁻¹ := by
          apply Finset.sum_le_sum
          intro j _
          have hbase : 0 < c*((j : ℝ)+1) := by positivity
          calc
            _ ≤ Z / ((c*((j : ℝ)+1))^2) := by
              apply div_le_div_of_nonneg_left hZ (by positivity)
              rw [pow_two]
              exact mul_le_mul (hglobal j) (by linarith [hglobal j]) hbase.le (hd j).le
            _ = _ := by rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv (Z/c^2)]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inverseSquare_range_tail_le μ n hμ hn) (by positivity)
    exact add_le_add (hhead μ le_rfl) htail
  · exact (hhead n (by omega)).trans (le_add_of_nonneg_right (by positivity))

/-- The global slope for a spliced dense prefix and a positive tail is
their minimum. The dense prefix can be used for every fixed distance cutoff. -/
theorem exteriorDistance_of_spliced_density {a c : ℝ}
    {d μ : ℤ} (hd : 0 ≤ d) (hμ : 0 ≤ μ) {A : ℝ}
    (hsp : a * ((min d μ : ℤ) : ℝ) + c * ((max 0 (d - μ) : ℤ) : ℝ) ≤ A) :
    min a c * (d : ℝ) ≤ A := by
  have hde : ((min d μ : ℤ) : ℝ) + ((max 0 (d-μ) : ℤ) : ℝ) = (d : ℝ) := by
    exact_mod_cast (show min d μ + max 0 (d-μ) = d by
      by_cases h : d ≤ μ
      · rw [min_eq_left h, max_eq_left (by omega), add_zero]
      · rw [min_eq_right (by omega), max_eq_right (by omega)]; omega)
  calc
    _ = min a c * ((min d μ : ℤ) : ℝ) + min a c * ((max 0 (d-μ) : ℤ) : ℝ) := by
      rw [← mul_add, hde]
    _ ≤ a * ((min d μ : ℤ) : ℝ) + c * ((max 0 (d-μ) : ℤ) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right inf_le_left (by exact_mod_cast le_min hd hμ))
        (mul_le_mul_of_nonneg_right inf_le_right (by exact_mod_cast le_max_left 0 (d-μ)))
    _ ≤ _ := hsp

/-- Both exterior sums inherit the split-prefix estimate. The required
tail slope can depend on the padded system but the dense prefix slope
need not. -/
theorem summedGapLower_le_dense_prefix {L U r s : ℤ} {x : ℤ → ℝ} {a c : ℝ}
    (hL : L ≤ r) (hrs : r < s) (hU : s ≤ U) (hx : StrictMono x)
    (ha : 0 < a) (hc : 0 < c) (μ : ℕ) (hμ : 0 < μ)
    (hleft : ∀ i < r, c * ((r-i : ℤ) : ℝ) ≤ x r-x i)
    (hright : ∀ i > s, c * ((i-s : ℤ) : ℝ) ≤ x i-x s)
    (hleftBulk : ∀ i < r, r-i ≤ (μ : ℤ) → a * ((r-i : ℤ) : ℝ) ≤ x r-x i)
    (hrightBulk : ∀ i > s, i-s ≤ (μ : ℤ) → a * ((i-s : ℤ) : ℝ) ≤ x i-x s) :
    summedGapLower (Finset.Icc L U) x r s ≤
      a⁻¹*(1+Real.log (1+(x s-x r)/a)) + ((x s-x r)/c^2)*(μ : ℝ)⁻¹ := by
  let Z := x s-x r
  have hZ : 0 ≤ Z := (sub_pos.mpr (hx hrs)).le
  let leftDistance := fun k : ℤ => x r - x (r-k)
  let rightDistance := fun k : ℤ => x (s+k) - x s
  let bound := a⁻¹*(1+Real.log (1+Z/a)) + (Z/c^2)*(μ : ℝ)⁻¹
  rw [summedGapLower_Icc_eq_sides hL hrs hU (hx.strictMonoOn _)]
  have hleftSum : (∑ i ∈ Finset.Ico L r, (x s-x r) / ((x r-x i)*(x s-x i))) ≤ bound := by
    have he : (∑ i ∈ Finset.Ico L r, (x s-x r) / ((x r-x i)*(x s-x i))) =
        ∑ i ∈ Finset.Ico L r, Z / (leftDistance (r-i)*(Z+leftDistance (r-i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [leftDistance, sub_sub_cancel, Z]
      ring_nf
    rw [he, sum_Ico_left_distances (fun k => Z / (leftDistance k*(Z+leftDistance k))) hL]
    apply sum_gapCompression_dense_prefix_le hZ ha hc _ μ _ hμ
    · intro j hj
      have hh := hleftBulk (r-((j+1 : ℕ) : ℤ)) (by omega) (by omega)
      simpa only [leftDistance, sub_sub_cancel, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Nat.cast_add, Nat.cast_one] using hh
    · intro j
      have hh := hleft (r-((j+1 : ℕ) : ℤ)) (by omega)
      simpa only [leftDistance, sub_sub_cancel, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Nat.cast_add, Nat.cast_one] using hh
  have hrightSum : (∑ i ∈ Finset.Ioc s U, (x s-x r) / ((x i-x r)*(x i-x s))) ≤ bound := by
    have he : (∑ i ∈ Finset.Ioc s U, (x s-x r) / ((x i-x r)*(x i-x s))) =
        ∑ i ∈ Finset.Ioc s U, Z / (rightDistance (i-s)*(Z+rightDistance (i-s))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [rightDistance, Z]
      rw [show s+(i-s) = i by omega]
      ring_nf
    rw [he, sum_Ioc_right_distances (fun k => Z / (rightDistance k*(Z+rightDistance k))) hU]
    apply sum_gapCompression_dense_prefix_le hZ ha hc _ μ _ hμ
    · intro j hj
      have hh := hrightBulk (s+((j+1 : ℕ) : ℤ)) (by omega) (by omega)
      simpa only [rightDistance, add_sub_cancel_left, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Nat.cast_add, Nat.cast_one] using hh
    · intro j
      have hh := hright (s+((j+1 : ℕ) : ℤ)) (by omega)
      simpa only [rightDistance, add_sub_cancel_left, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Nat.cast_add, Nat.cast_one] using hh
  change _ ≤ bound
  linarith

end InfiniteDyson
