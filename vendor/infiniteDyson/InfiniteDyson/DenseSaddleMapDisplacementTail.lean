module

public import InfiniteDyson.DenseSaddleMapDisplacementCounts

/-! Reciprocal-square control of the paired far contribution in (5.21). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical

namespace InfiniteDyson

private noncomputable def densePositiveRoots (a : ℕ → ℝ) (N : ℕ) : Measure ℝ :=
  ∑ j ∈ Finset.range N, Measure.dirac (a (j + 1))

private theorem densePositiveRoots_le_source {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool}
    (hξ : ξ.mass = symmetricRootMeasure origin a) (N : ℕ) : densePositiveRoots a N ≤ ξ.mass := by
  apply le_trans ?_ (hξ ▸ densePairRoots_le_symmetricRootMeasure a origin N)
  apply Measure.le_iff.mpr
  intro A hA
  rw [densePositiveRoots, densePairRoots, Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro j hj
  rw [Measure.add_apply]
  exact le_self_add

/-- The (UC) bound implies a uniform reciprocal-square tail for the
positive roots of every finite pair truncation. -/
theorem exists_densePositive_inverseSquare_tail_bound {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N u, 1 ≤ u →
      (∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)), (a (j + 1))⁻¹ ^ 2) ≤
        D * u ^ (q - 2) := by
  let D₀ := ((3 * C * (2 : ℝ) ^ q) / (1 - (2 : ℝ) ^ (q - 2)))
  have hpow : (2 : ℝ) ^ (q - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq₂)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  refine ⟨D₀ * (2 : ℝ) ^ (q - 2), by positivity, ?_⟩
  intro N u hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hRadial : ∀ r : ℝ, 1 ≤ r → (ξ.mass (Icc (-r) r)).toReal ≤ 3 * C * r ^ q := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hb := hUpper 0 r (by norm_num) hr0
    simp only [zero_sub, add_zero, zero_add, Real.one_rpow, mul_one] at hb
    have h₁ : 1 ≤ r ^ q := Real.one_le_rpow hr (zero_lt_one.trans hq).le
    have h₂ : r ≤ r ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr hq.le
    nlinarith
  have hSq := squareTail_le_of_radial_count_growth ξ hq₂ (by positivity : 0 < 3 * C)
    hRadial (b := 2 * u) (by linarith)
  let w (x : ℝ) := {x : ℝ | 2 * u < |x|}.indicator (fun x => ENNReal.ofReal (x⁻¹ ^ 2)) x
  have hmono := lintegral_mono' (densePositiveRoots_le_source hξ N) (le_refl w)
  rw [densePositiveRoots, lintegral_finsetSum_measure] at hmono
  simp only [lintegral_dirac] at hmono
  have he : (∑ j ∈ Finset.range N, w (a (j + 1))) =
      ENNReal.ofReal (∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
        (a (j + 1))⁻¹ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [w]
    have hp := ha.1 (j + 1) (Nat.succ_pos j)
    simp only [Set.indicator_apply, mem_ofPred_eq, abs_of_pos hp]
  rw [he] at hmono
  dsimp only [w] at hmono
  rw [lintegral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)] at hmono
  simp only [inv_pow] at hmono
  change ENNReal.ofReal (∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
    ((a (j + 1)) ^ 2)⁻¹) ≤ squareTail ξ (2 * u) at hmono
  have hh := hmono.trans hSq
  have hnonneg : 0 ≤ D₀ * (2 * u) ^ (q - 2) := by positivity
  have hreal : (∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
      ((a (j + 1)) ^ 2)⁻¹) ≤ D₀ * (2 * u) ^ (q - 2) :=
    (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hh
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu0.le] at hreal
  simpa only [inv_pow, mul_assoc] using hreal

/-- Source (5.21): the entire paired far sum is `O(u^(q-1))`, uniformly
in the finite truncation. The upper height condition is explicit. -/
theorem exists_denseSaddle_far_sum_bound {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2) (hC : 0 < C)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N u v, 1 ≤ u → 0 < v → v ≤ u →
      |∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
        ((u - a (j + 1)) / ((u - a (j + 1)) ^ 2 + v ^ 2) +
          (u + a (j + 1)) / ((u + a (j + 1)) ^ 2 + v ^ 2))| ≤ D * u ^ (q - 1) := by
  obtain ⟨D, hD, hTail⟩ := exists_densePositive_inverseSquare_tail_bound ha hξ hq hq₂ hC hUpper
  refine ⟨8 * D, by positivity, ?_⟩
  intro N u v hu hv hvu
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  calc
    _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
        |(u - a (j + 1)) / ((u - a (j + 1)) ^ 2 + v ^ 2) +
          (u + a (j + 1)) / ((u + a (j + 1)) ^ 2 + v ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
        8 * u * (a (j + 1))⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [div_eq_mul_inv, inv_pow] using
        abs_denseSaddleRealPair_le hu0 hv hvu (Finset.mem_filter.mp hj).2
    _ = 8 * u * ∑ j ∈ (Finset.range N).filter (fun j => 2 * u < a (j + 1)),
        (a (j + 1))⁻¹ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * u * (D * u ^ (q - 2)) := mul_le_mul_of_nonneg_left (hTail N u hu) (by positivity)
    _ = 8 * D * u ^ (q - 1) := by
      have he : u * u ^ (q - 2) = u ^ (q - 1) := by
        calc
          _ = u ^ (1 : ℝ) * u ^ (q - 2) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hu0]; congr 1; ring
      calc
        _ = 8 * D * (u * u ^ (q - 2)) := by ring
        _ = _ := by rw [he]

end InfiniteDyson
