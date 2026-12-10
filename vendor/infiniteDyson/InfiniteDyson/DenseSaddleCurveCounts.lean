module

public import InfiniteDyson.DenseSaddleCurvePairedMap
public import InfiniteDyson.DenseSaddleVerticalPhasePairs

/-! Counting lower bounds give both uniform derivative estimates in
Assiotis–Li v1 Lemma 5.7, (5.17)–(5.18). -/

@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology Classical
namespace InfiniteDyson

variable {ι : Type*}

/-- Every root within one height contributes at least `1/(4v⁴)`
to the exact squared-denominator sum. -/
theorem finiteDenseSaddleA_lower_count (S : Finset ι) (a : ι → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (((S.filter (fun j => |u - a j| ≤ v)).card : ℝ) / (4 * v ^ 2)) ≤
      v ^ 2 * finiteDenseSaddleA S a u v := by
  let E := S.filter (fun j => |u - a j| ≤ v)
  have hSum : (E.card : ℝ) * ((2 * v ^ 2)⁻¹) ^ 2 ≤ finiteDenseSaddleA S a u v := by
    calc
      _ = ∑ _j ∈ E, ((2 * v ^ 2)⁻¹) ^ 2 := by simp
      _ ≤ ∑ j ∈ E, (finiteDenseSaddleDenom a u v j)⁻¹ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hjv := (Finset.mem_filter.mp hj).2
        have hDj : finiteDenseSaddleDenom a u v j ≤ 2 * v ^ 2 := by
          have hh := pow_le_pow_left₀ (abs_nonneg (u - a j)) hjv 2
          simp only [sq_abs] at hh
          unfold finiteDenseSaddleDenom
          linarith
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
          ((inv_le_inv₀ (by positivity) (finiteDenseSaddleDenom_pos a u hv j)).mpr hDj) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
  calc
    _ = v ^ 2 * ((E.card : ℝ) * ((2 * v ^ 2)⁻¹) ^ 2) := by
      dsimp only [E]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (sq_nonneg v)

/-- The source lower count yields the lower curvature factor (5.18). -/
theorem denseSaddleCurveA_lower_of_count (a : ℕ → ℝ) (N : ℕ) (u : ℝ)
    {v κ : ℝ} (hv : 0 < v)
    (hCount : 4 * κ * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal) :
    κ ≤ v ^ 2 * denseSaddleCurveA a N u v := by
  have hh := finiteDenseSaddleA_lower_count (finiteDenseSaddlePairIndices N)
    (finiteDenseSaddlePairNodes a) u hv
  rw [card_finiteDenseSaddlePairIndices_near_eq] at hh
  apply le_trans _ hh
  exact (le_div_iff₀ (by positivity : 0 < 4 * v ^ 2)).mpr (by nlinarith [hCount])

/-- The two uniform derivative controls in (5.17), conditional only on
the source's explicit window count. Existence and differentiability
of the actual chosen height have already been proved. -/
theorem denseSaddleCurve_derivative_bounds_of_count (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t u κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hv : 0 < denseSaddleHeight a N t u)
    (hCount : 4 * κ * denseSaddleHeight a N t u ^ 2 ≤
      (densePairRoots a N (Icc (u - denseSaddleHeight a N t u) (u + denseSaddleHeight a N t u))).toReal) :
    2 * t * κ ≤ deriv (denseSaddleCurveMap a N t) u ∧
      deriv (denseSaddleCurveMap a N t) u ≤ 2 ∧
      |deriv (denseSaddleHeight a N t) u| ≤ Real.sqrt (1 / (t * κ)) := by
  have hLower := denseSaddleCurveA_lower_of_count a N u hv hCount
  have hA := finiteDenseSaddleA_pos (finiteDenseSaddlePairIndices_nonempty hN)
    (finiteDenseSaddlePairNodes a) u hv
  refine ⟨?_, (denseSaddleCurveMap_deriv_bounds a hN ht hv).2, ?_⟩
  · rw [(hasDerivAt_denseSaddleCurveMap a hN ht hv).deriv]
    have hb : 0 ≤ denseSaddleCurveB a N u (denseSaddleHeight a N t u) ^ 2 /
        denseSaddleCurveA a N u (denseSaddleHeight a N t u) := div_nonneg (sq_nonneg _) hA.le
    nlinarith
  · rw [(hasDerivAt_denseSaddleHeight a hN ht hv).deriv]
    have hs := finiteDenseSaddle_height_slope_sq_le (finiteDenseSaddlePairIndices_nonempty hN)
      (finiteDenseSaddlePairNodes a) ht hv hκ (by
        rw [finiteDenseSaddleSum_pairs_eq]
        exact denseSaddleHeight_spec a N t u hv) hLower
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    exact hs

end InfiniteDyson
