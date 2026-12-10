module

public import InfiniteDyson.DenseSaddleVerticalPhase
public import InfiniteDyson.DenseSaddleCurvePairs

/-! Exact finite paired-root and normalized-product adapters for
Assiotis–Li v1, Lemma 5.10. The polynomial is literally
`Q_N(z)=∏_{j=1}^N (1-z²/a_j²)`, with no central-root factor. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- Literal finite paired polynomial `Q_N` from §5.2. -/
def denseSaddlePairedPolynomial (a : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N, (1 - z ^ 2 / (a (j + 1) : ℂ) ^ 2)

/-- The branch-independent source real phase. At a real source the
logarithm is totalized; theorems below impose the genuine nonzero domain. -/
def denseSaddleVerticalPhase (a : ℕ → ℝ) (N : ℕ) (t u x s : ℝ) : ℝ :=
  ((u - x) ^ 2 - s ^ 2) / (2 * t) +
    Real.log ‖denseSaddlePairedPolynomial a N ((u : ℂ) + Complex.I * (s : ℂ))‖

theorem densePairRoots_eq_pair_sum (a : ℕ → ℝ) (N : ℕ) :
    densePairRoots a N = ∑ p ∈ finiteDenseSaddlePairIndices N,
      Measure.dirac (finiteDenseSaddlePairNodes a p) := by
  unfold densePairRoots finiteDenseSaddlePairIndices
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  simp [finiteDenseSaddlePairNodes]

/-- The finite filter cardinal is the literal local paired-root mass;
there is no conversion from an infinite count or assumed density. -/
theorem card_finiteDenseSaddlePairIndices_near_eq
    (a : ℕ → ℝ) (N : ℕ) (u v : ℝ) :
    (((finiteDenseSaddlePairIndices N).filter
      (fun p => |u - finiteDenseSaddlePairNodes a p| ≤ v)).card : ℝ) =
      (densePairRoots a N (Icc (u - v) (u + v))).toReal := by
  classical
  rw [densePairRoots_eq_pair_sum, Measure.finsetSum_apply,
    ENNReal.toReal_sum (by intro p hp; simp only [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply]; split_ifs <;> simp)]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  have he : |u - finiteDenseSaddlePairNodes a p| ≤ v ↔
      finiteDenseSaddlePairNodes a p ∈ Icc (u - v) (u + v) := by
    rw [abs_le]
    constructor <;> intro hh <;> exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply]
  by_cases hd : |u - finiteDenseSaddlePairNodes a p| ≤ v
  · rw [ite_eq_left hd, ite_eq_left (he.mp hd)]
    norm_num
  · rw [ite_eq_right hd, ite_eq_right (fun hmem => hd (he.mpr hmem))]
    norm_num

private theorem norm_vertical_root (u s b : ℝ) :
    ‖((u : ℂ) + Complex.I * (s : ℂ)) - (b : ℂ)‖ = Real.sqrt ((u - b) ^ 2 + s ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem log_norm_pair_factor {a u s : ℝ} (ha : a ≠ 0)
    (hm : 0 < (u - a) ^ 2 + s ^ 2) (hp : 0 < (u + a) ^ 2 + s ^ 2) :
    Real.log ‖1 - ((u : ℂ) + Complex.I * (s : ℂ)) ^ 2 / (a : ℂ) ^ 2‖ =
      Real.log ((u - a) ^ 2 + s ^ 2) / 2 + Real.log ((u + a) ^ 2 + s ^ 2) / 2 -
        2 * Real.log |a| := by
  let z := (u : ℂ) + Complex.I * (s : ℂ)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have he : 1 - z ^ 2 / (a : ℂ) ^ 2 = -((z - (a : ℂ)) * (z - (-a : ℝ))) / (a : ℂ) ^ 2 := by
    push_cast
    field_simp
    ring
  change Real.log ‖1 - z ^ 2 / (a : ℂ) ^ 2‖ = _
  rw [he, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_vertical_root, norm_vertical_root, sub_neg_eq_add]
  rw [Real.log_div (mul_ne_zero (Real.sqrt_pos.mpr hm).ne' (Real.sqrt_pos.mpr hp).ne')
    (pow_ne_zero 2 (abs_ne_zero.mpr ha)),
    Real.log_mul (Real.sqrt_pos.mpr hm).ne' (Real.sqrt_pos.mpr hp).ne',
    Real.log_sqrt hm.le, Real.log_sqrt hp.le, Real.log_pow]
  norm_num

/-- Exact normalized-product identification with the shared finite root
phase, including the constant omitted from phase differences. -/
theorem denseSaddleVerticalPhase_eq_finite
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0) (t u x s : ℝ)
    (hD : ∀ p ∈ finiteDenseSaddlePairIndices N,
      0 < finiteDenseSaddleDenom (finiteDenseSaddlePairNodes a) u s p) :
    denseSaddleVerticalPhase a N t u x s =
      finiteDenseVerticalLogPhase (finiteDenseSaddlePairIndices N)
        (finiteDenseSaddlePairNodes a) t u x s -
          2 * ∑ j ∈ Finset.range N, Real.log |a (j + 1)| := by
  have hpm (j : ℕ) (hj : j < N) :
      0 < (u - a (j + 1)) ^ 2 + s ^ 2 ∧ 0 < (u + a (j + 1)) ^ 2 + s ^ 2 := by
    constructor
    · simpa [finiteDenseSaddleDenom, finiteDenseSaddlePairNodes] using
        hD (j, true) (by simp [finiteDenseSaddlePairIndices, hj])
    · simpa [finiteDenseSaddleDenom, finiteDenseSaddlePairNodes] using
        hD (j, false) (by simp [finiteDenseSaddlePairIndices, hj])
  have hnorm (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖1 - ((u : ℂ) + Complex.I * (s : ℂ)) ^ 2 / (a (j + 1) : ℂ) ^ 2‖ ≠ 0 := by
    have hp := hpm j (Finset.mem_range.mp hj)
    have hz (b : ℝ) (hb : 0 < (u - b) ^ 2 + s ^ 2) :
        (u : ℂ) + Complex.I * (s : ℂ) - (b : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_vertical_root]
      exact (Real.sqrt_pos.mpr hb).ne'
    apply norm_ne_zero_iff.mpr
    have haC : (a (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha j (Finset.mem_range.mp hj))
    have hm := hz (a (j + 1)) hp.1
    have hp' := hz (-a (j + 1)) (by simpa using hp.2)
    intro he
    apply mul_ne_zero hm hp'
    field_simp at he
    push_cast
    linear_combination -he
  unfold denseSaddleVerticalPhase denseSaddlePairedPolynomial finiteDenseVerticalLogPhase
  rw [norm_prod, Real.log_prod hnorm]
  simp_rw [Finset.sum_congr rfl (fun j hj => log_norm_pair_factor (ha j (Finset.mem_range.mp hj))
    (hpm j (Finset.mem_range.mp hj)).1 (hpm j (Finset.mem_range.mp hj)).2)]
  simp only [finiteDenseSaddlePairIndices, Finset.sum_product, Fintype.sum_bool,
    finiteDenseSaddlePairNodes, finiteDenseSaddleDenom, Bool.false_eq_true, ↓reduceIte,
    sub_neg_eq_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Lemma 5.10 for the literal normalized polynomial and finite paired
measure. The only domain condition is positivity of the actual squared
root distances; in particular the statement does not assert anything
about the totalized logarithm at a real source. -/
theorem denseSaddleVerticalPhase_quadratic_gap
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c s : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 ≤ c)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    (hD : ∀ p ∈ finiteDenseSaddlePairIndices N,
      0 < finiteDenseSaddleDenom (finiteDenseSaddlePairNodes a) u s p) :
    denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v ≤
      -(c / 24) * (|s| - v) ^ 2 := by
  classical
  have hcrit : finiteDenseSaddleSum (finiteDenseSaddlePairIndices N)
      (finiteDenseSaddlePairNodes a) u v = 1 / t := by
    rw [finiteDenseSaddleSum_pairs_eq]
    exact (eq_div_iff ht.ne').mpr (by nlinarith [hcritical])
  have hcnt : c * v ^ 2 ≤ (((finiteDenseSaddlePairIndices N).filter
      (fun p => |u - finiteDenseSaddlePairNodes a p| ≤ v)).card : ℝ) := by
    rwa [card_finiteDenseSaddlePairIndices_near_eq]
  have hgap := finiteDenseVerticalLogPhase_quadratic_gap (finiteDenseSaddlePairIndices N)
    (finiteDenseSaddlePairNodes a) t u x hv hc hcrit hcnt hD
  rw [denseSaddleVerticalPhase_eq_finite ha t u x s hD,
    denseSaddleVerticalPhase_eq_finite ha t u x v
      (fun p _ => finiteDenseSaddleDenom_pos _ _ hv p)]
  nlinarith

/-- The source inequality is valid at every nonzero vertical height. -/
theorem denseSaddleVerticalPhase_quadratic_gap_off_zero
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c s : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 ≤ c)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    (hs : s ≠ 0) :
    denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v ≤
      -(c / 24) * (|s| - v) ^ 2 := by
  apply denseSaddleVerticalPhase_quadratic_gap ha ht hv hc hcritical hcount
  intro p _
  unfold finiteDenseSaddleDenom
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)

/-- If the vertical abscissa is not a paired root, the logarithm at zero
is genuinely defined, and the inequality holds at every real height. -/
theorem denseSaddleVerticalPhase_quadratic_gap_of_non_source
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 ≤ c)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    (hu : ∀ p ∈ finiteDenseSaddlePairIndices N, u ≠ finiteDenseSaddlePairNodes a p)
    (s : ℝ) :
    denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v ≤
      -(c / 24) * (|s| - v) ^ 2 := by
  apply denseSaddleVerticalPhase_quadratic_gap ha ht hv hc hcritical hcount
  intro p hp
  unfold finiteDenseSaddleDenom
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (hu p hp))) (sq_nonneg s)

/-- The one possible undefined source value at zero is a Lebesgue-null
point, so the literal real phase estimate holds almost everywhere. -/
theorem ae_denseSaddleVerticalPhase_quadratic_gap
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 ≤ c)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal) :
    ∀ᵐ s : ℝ, denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v ≤
      -(c / 24) * (|s| - v) ^ 2 := by
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs
  exact denseSaddleVerticalPhase_quadratic_gap_off_zero ha ht hv hc hcritical hcount hs

/-- Equation (5.24) for the literal normalized polynomial phase, at
every point at which its logarithm is genuinely defined. -/
theorem hasDerivAt_denseSaddleVerticalPhase
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0) (t u x s : ℝ)
    (hD : ∀ p ∈ finiteDenseSaddlePairIndices N,
      0 < finiteDenseSaddleDenom (finiteDenseSaddlePairNodes a) u s p) :
    HasDerivAt (denseSaddleVerticalPhase a N t u x)
      (s * (denseSaddleResolvent a N 2 u |s| - 1 / t)) s := by
  have he : ∀ᶠ r : ℝ in 𝓝 s, ∀ p ∈ finiteDenseSaddlePairIndices N,
      0 < finiteDenseSaddleDenom (finiteDenseSaddlePairNodes a) u r p := by
    apply (eventually_all_finset (finiteDenseSaddlePairIndices N)).mpr
    intro p hp
    have hcont : Continuous (fun r : ℝ => finiteDenseSaddleDenom (finiteDenseSaddlePairNodes a) u r p) := by
      unfold finiteDenseSaddleDenom
      fun_prop
    exact hcont.continuousAt.eventually (Ioi_mem_nhds (hD p hp))
  have hd := (hasDerivAt_finiteDenseVerticalLogPhase (finiteDenseSaddlePairIndices N)
    (finiteDenseSaddlePairNodes a) t u x s hD).sub_const
      (2 * ∑ j ∈ Finset.range N, Real.log |a (j + 1)|)
  have hsum : finiteDenseSaddleSum (finiteDenseSaddlePairIndices N)
      (finiteDenseSaddlePairNodes a) u s = denseSaddleResolvent a N 2 u |s| := by
    rw [← finiteDenseSaddleSum_pairs_eq]
    simp only [finiteDenseSaddleSum, finiteDenseSaddleDenom, sq_abs]
  rw [hsum] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with r hr
  exact denseSaddleVerticalPhase_eq_finite ha t u x r hr

/-- In particular the literal derivative formula is always valid away
from the possible source point at height zero. -/
theorem hasDerivAt_denseSaddleVerticalPhase_off_zero
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    (t u x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (denseSaddleVerticalPhase a N t u x)
      (s * (denseSaddleResolvent a N 2 u |s| - 1 / t)) s := by
  apply hasDerivAt_denseSaddleVerticalPhase ha t u x s
  intro p _
  unfold finiteDenseSaddleDenom
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs)

/-- The normalized finite paired polynomial commutes with conjugation. -/
theorem denseSaddlePairedPolynomial_conj (a : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    denseSaddlePairedPolynomial a N (starRingEnd ℂ z) =
      starRingEnd ℂ (denseSaddlePairedPolynomial a N z) := by
  simp [denseSaddlePairedPolynomial, map_prod]

/-- Evenness of the literal real phase, including its total value at zero. -/
theorem denseSaddleVerticalPhase_even (a : ℕ → ℝ) (N : ℕ) (t u x s : ℝ) :
    denseSaddleVerticalPhase a N t u x (-s) = denseSaddleVerticalPhase a N t u x s := by
  have he : (u : ℂ) + Complex.I * ((-s : ℝ) : ℂ) =
      starRingEnd ℂ ((u : ℂ) + Complex.I * (s : ℂ)) := by simp
  unfold denseSaddleVerticalPhase
  rw [he, denseSaddlePairedPolynomial_conj, Complex.norm_conj]
  simp

/-- Equation (5.28) for the exact source polynomial phase. Both endpoints
are strictly positive, so no source-logarithm exception is needed. -/
theorem denseSaddleVerticalPhase_tail_gap
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t u x v c s : ℝ} (ht : 0 < t) (hv : 0 < v) (hs : 2 * v ≤ s)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal) :
    denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x (2 * v) ≤
      -(c / 8) * (s ^ 2 - 4 * v ^ 2) := by
  classical
  have hcrit : finiteDenseSaddleSum (finiteDenseSaddlePairIndices N)
      (finiteDenseSaddlePairNodes a) u v = 1 / t := by
    rw [finiteDenseSaddleSum_pairs_eq]
    exact (eq_div_iff ht.ne').mpr (by nlinarith [hcritical])
  have hcnt : c * v ^ 2 ≤ (((finiteDenseSaddlePairIndices N).filter
      (fun p => |u - finiteDenseSaddlePairNodes a p| ≤ v)).card : ℝ) := by
    rwa [card_finiteDenseSaddlePairIndices_near_eq]
  have hgap := finiteDenseVerticalLogPhase_tail_gap (finiteDenseSaddlePairIndices N)
    (finiteDenseSaddlePairNodes a) t u x hv hs hcrit hcnt
  have hsp : 0 < s := by linarith
  rw [denseSaddleVerticalPhase_eq_finite ha t u x s
      (fun p _ => finiteDenseSaddleDenom_pos _ _ hsp p),
    denseSaddleVerticalPhase_eq_finite ha t u x (2 * v)
      (fun p _ => finiteDenseSaddleDenom_pos _ _ (by positivity) p)]
  linarith

end InfiniteDyson
