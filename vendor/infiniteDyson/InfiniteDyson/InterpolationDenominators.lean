module

public import InfiniteDyson.InterpolationBounds

/-! Denominator estimates toward Proposition 4.4, equations (4.8)–(4.10),
Assiotis–Li, arXiv:2609.26386v1. The infinite-product passage below is proved
from normally convergent canonical products and a summable separation series. -/

@[expose] public section

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology ENNReal

namespace InfiniteDyson

noncomputable section

/-- Exact deletion of one genus-one factor, including terminating products. -/
theorem genusOneProduct_erase_factor {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (k : ℕ) (z : ℂ) :
    genusOneProduct a z = genusFactor (z * (a k : ℂ)) *
      genusOneProduct (fun i => a (eraseNatIndex k i)) z := by
  have he : Summable (fun i => a (eraseNatIndex k i) ^ 2) :=
    ha.comp_injective (strictMono_eraseNatIndex k).injective
  rw [genusOneProduct_eq_head_mul_tail ha (k + 1), genusOneProduct_eq_head_mul_tail he k,
    Finset.prod_range_succ]
  have hhead : (∏ i ∈ range k, genusFactor (z * (a (eraseNatIndex k i) : ℂ))) =
      ∏ i ∈ range k, genusFactor (z * (a i : ℂ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [eraseNatIndex, ite_eq_left (mem_range.mp hi)]
  have htail : (fun i => a (eraseNatIndex k (i + k))) = (fun i => a (i + (k + 1))) := by
    funext i
    congr 1
    rw [eraseNatIndex, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left k i))]
    omega
  rw [hhead, htail]
  ring

/-- The exceptional opposite-root factor in the proof after (4.9) is exactly `e/2`. -/
theorem inverse_norm_genusFactor_neg_one : ‖genusFactor (-1)‖⁻¹ = Real.exp 1 / 2 := by
  unfold genusFactor
  rw [norm_mul, Complex.norm_exp]
  norm_num
  rw [Real.exp_neg]
  simp only [inv_inv, div_eq_mul_inv]
  ring

/-- Scalar version of (4.10) in reciprocal coordinates, allowing zero coordinates. -/
theorem inverse_genusFactor_coordinate_norm_le (x a : ℝ)
    (hden : 1 - x ^ 2 * a ^ 2 ≠ 0) :
    ‖genusFactor ((x : ℂ) * (a : ℂ))‖⁻¹ ≤
      Real.exp (x ^ 2 * (a ^ 2 * |1 - x ^ 2 * a ^ 2|⁻¹)) *
        ‖genusFactor (-(x : ℂ) * (a : ℂ))‖ := by
  have hreal : (x * a) ^ 2 ≠ (1 : ℝ) := by
    intro hh
    apply hden
    rw [← mul_pow, hh]
    ring
  have hcomplex : ((x * a : ℝ) : ℂ) ^ 2 ≠ (1 : ℂ) ^ 2 := by
    norm_num only [one_pow]
    exact_mod_cast hreal
  have hh := inverse_genusFactor_ratio_norm_le ((x * a : ℝ) : ℂ) 1 (by norm_num) hcomplex
  have hn : ‖((x * a : ℝ) : ℂ) ^ 2 / (1 - ((x * a : ℝ) : ℂ) ^ 2)‖ =
      x ^ 2 * (a ^ 2 * |1 - x ^ 2 * a ^ 2|⁻¹) := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have he : (1 : ℂ) - ((x * a : ℝ) : ℂ) ^ 2 = ((1 - (x * a) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_pow]
    ring
  simp only [div_one, one_pow] at hh
  rw [hn] at hh
  simpa only [Complex.ofReal_mul, neg_mul] using hh

/-- The finite product estimate before the passage to the complete outer product. -/
theorem inverse_genusOneProduct_prefix_bound (a : ℕ → ℝ) (x : ℝ)
    (hden : ∀ i, 1 - x ^ 2 * a i ^ 2 ≠ 0) (n : ℕ) :
    ‖∏ i ∈ range n, genusFactor ((x : ℂ) * (a i : ℂ))‖⁻¹ ≤
      Real.exp (x ^ 2 * ∑ i ∈ range n, (a i) ^ 2 * |1 - x ^ 2 * (a i) ^ 2|⁻¹) *
        ‖∏ i ∈ range n, genusFactor (-(x : ℂ) * (a i : ℂ))‖ := by
  rw [norm_prod, ← Finset.prod_inv_distrib, norm_prod]
  calc
    _ ≤ ∏ i ∈ range n,
        (Real.exp (x ^ 2 * ((a i) ^ 2 * |1 - x ^ 2 * (a i) ^ 2|⁻¹)) *
          ‖genusFactor (-(x : ℂ) * (a i : ℂ))‖) := by
      apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
      intro i _
      exact inverse_genusFactor_coordinate_norm_le x (a i) (hden i)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

/-- The outer inverse-product estimate passes to infinite products with the exact
separation exponent. Its hypotheses expose the nonexceptional-root and summability
inputs needed before applying this to the original interpolation denominators. -/
theorem inverse_genusOneProduct_bound {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (x : ℝ)
    (hden : ∀ i, 1 - x ^ 2 * a i ^ 2 ≠ 0)
    (hsep : Summable (fun i => (a i) ^ 2 * |1 - x ^ 2 * (a i) ^ 2|⁻¹)) :
    ‖genusOneProduct a (x : ℂ)‖⁻¹ ≤
      Real.exp (x ^ 2 * ∑' i, (a i) ^ 2 * |1 - x ^ 2 * (a i) ^ 2|⁻¹) *
        ‖genusOneProduct a (-(x : ℂ))‖ := by
  have hp := (genusOneProduct_tendstoLocallyUniformlyOn ha).tendsto_at (Set.mem_univ (x : ℂ))
  have hn := (genusOneProduct_tendstoLocallyUniformlyOn ha).tendsto_at (Set.mem_univ (-(x : ℂ)))
  have hne : genusOneProduct a (x : ℂ) ≠ 0 := by
    rw [ne_eq, genusOneProduct_eq_zero_iff ha]
    rintro ⟨i, hi⟩
    have hr : x * a i = (1 : ℝ) := by exact_mod_cast hi
    apply hden i
    rw [← mul_pow, hr]
    ring
  have hleft := hp.norm.inv₀ (norm_ne_zero_iff.mpr hne)
  have hright := (hsep.hasSum.tendsto_sum_nat.const_mul (x ^ 2)).rexp.mul hn.norm
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (inverse_genusOneProduct_prefix_bound a x hden))

/-- Reciprocal-coordinate form of the square-separation summand. -/
def reciprocalSeparationCoefficient (x a : ℝ) : ℝ := a ^ 2 * |1 - x ^ 2 * a ^ 2|⁻¹

theorem reciprocalSeparationCoefficient_nonneg (x a : ℝ) : 0 ≤ reciprocalSeparationCoefficient x a := by
  unfold reciprocalSeparationCoefficient
  positivity

/-- Exact equality between the original root-variable separation weight and its
reciprocal-coordinate expression, away from the two explicitly excluded roots. -/
theorem squareSeparationWeight_reciprocal {x a sign : ℝ} (ha : 0 < a) (hsign : |sign| = 1)
    (hden : 1 - x ^ 2 * a ^ 2 ≠ 0) :
    squareSeparationWeight x (sign * a⁻¹) = ENNReal.ofReal (reciprocalSeparationCoefficient x a) := by
  have hs : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have he : (sign * a⁻¹) ^ 2 - x ^ 2 = (a ^ 2)⁻¹ * (1 - x ^ 2 * a ^ 2) := by
    rw [mul_pow, hs, one_mul, inv_pow]
    field_simp
  have hdiff : (sign * a⁻¹) ^ 2 - x ^ 2 ≠ 0 := by
    rw [he]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ ha.ne')) hden
  have hex : sign * a⁻¹ ≠ x ∧ sign * a⁻¹ ≠ -x := by
    constructor <;> intro hh <;> simp [hh] at hdiff
  unfold squareSeparationWeight
  rw [indicator_of_mem (show sign * a⁻¹ ∈ {y : ℝ | y ≠ x ∧ y ≠ -x} from hex)]
  congr 1
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a)), mul_inv_rev, inv_inv]
  unfold reciprocalSeparationCoefficient
  ring

/-- The original joint separation integral is exactly the nonexceptional reciprocal series. -/
theorem ReciprocalTail.lintegral_squareSeparationWeight {b : ℝ} (a : ReciprocalTail b)
    (x : ℝ) {sign : ℝ} (hsign : |sign| = 1)
    (hden : ∀ i, 1 - x ^ 2 * a.value i ^ 2 ≠ 0) :
    (∫⁻ y, squareSeparationWeight x y ∂a.countingMeasure sign) =
      ∑' i, ENNReal.ofReal (reciprocalSeparationCoefficient x (a.value i)) := by
  unfold countingMeasure
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro i
  by_cases hi : 0 < a.value i
  · rw [ite_eq_left hi, lintegral_dirac]
    exact squareSeparationWeight_reciprocal hi hsign (hden i)
  · have hz : a.value i = 0 := le_antisymm (le_of_not_gt hi) (a.nonneg i)
    simp [hz, reciprocalSeparationCoefficient]

/-- The source square-separation bound itself supplies the summability and total
bound required in the infinite-product passage; neither is an extra hypothesis. -/
theorem ReciprocalTail.separationSeries_summable_le {b : ℝ} (a : ReciprocalTail b)
    (ξ : Configuration) (x : ℝ) {sign B : ℝ} (hsign : |sign| = 1)
    (hmeasure : a.countingMeasure sign ≤ ξ.mass) (hB : 0 ≤ B)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal B)
    (hden : ∀ i, 1 - x ^ 2 * a.value i ^ 2 ≠ 0) :
    Summable (fun i => reciprocalSeparationCoefficient x (a.value i)) ∧
      (∑' i, reciprocalSeparationCoefficient x (a.value i)) ≤ B := by
  have hsum : (∑' i, ENNReal.ofReal (reciprocalSeparationCoefficient x (a.value i))) ≤
      ENNReal.ofReal B := by
    rw [← a.lintegral_squareSeparationWeight x hsign hden]
    exact (lintegral_mono' hmeasure (fun _ => le_rfl)).trans
      (by simpa only [squareSeparation_eq_lintegral_weight] using hsep)
  have hfinite : (∑' i, ENNReal.ofReal (reciprocalSeparationCoefficient x (a.value i))) ≠ ∞ :=
    ne_of_lt (hsum.trans_lt ENNReal.ofReal_lt_top)
  have hs : Summable (fun i => reciprocalSeparationCoefficient x (a.value i)) := by
    have hh := ENNReal.summable_toReal hfinite
    simpa only [ENNReal.toReal_ofReal (reciprocalSeparationCoefficient_nonneg x (a.value _))] using hh
  refine ⟨hs, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => reciprocalSeparationCoefficient_nonneg x (a.value i)) hs]
  exact hsum



theorem ReciprocalTail.inverse_product_le_of_squareSeparation {b : ℝ} (a : ReciprocalTail b)
    (ξ : Configuration) (x : ℝ) {sign B : ℝ} (hsign : |sign| = 1)
    (hmeasure : a.countingMeasure sign ≤ ξ.mass) (hB : 0 ≤ B)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal B)
    (hden : ∀ i, 1 - x ^ 2 * a.value i ^ 2 ≠ 0) :
    ‖genusOneProduct a.value ((sign * x : ℝ) : ℂ)‖⁻¹ ≤
      Real.exp (x ^ 2 * B) * ‖genusOneProduct a.value (-((sign * x : ℝ) : ℂ))‖ := by
  obtain ⟨hs, hsum⟩ := a.separationSeries_summable_le ξ x hsign hmeasure hB hsep hden
  have hs2 : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hsquare : (sign * x) ^ 2 = x ^ 2 := by rw [mul_pow, hs2, one_mul]
  have hden' : ∀ i, 1 - (sign * x) ^ 2 * a.value i ^ 2 ≠ 0 := by simpa only [hsquare] using hden
  have hs' : Summable (fun i => a.value i ^ 2 * |1 - (sign * x) ^ 2 * a.value i ^ 2|⁻¹) := by
    simpa only [hsquare, reciprocalSeparationCoefficient] using hs
  have hh := inverse_genusOneProduct_bound a.squareSummable (sign * x) hden' hs'
  rw [hsquare] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg x)

/-- Absence of the two excluded atoms is exactly the nonexceptionality condition
for a reciprocal-coordinate product. -/
theorem ReciprocalTail.nonexceptional_of_no_atoms {b : ℝ} (a : ReciprocalTail b)
    (ξ : Configuration) (x : ℝ) {sign : ℝ} (hsign : |sign| = 1)
    (hmeasure : a.countingMeasure sign ≤ ξ.mass)
    (hx : ξ.mass {x} = 0) (hnx : ξ.mass {-x} = 0) :
    ∀ i, 1 - x ^ 2 * a.value i ^ 2 ≠ 0 := by
  intro i hh
  have hapos : 0 < a.value i := by
    by_contra hnot
    have hz : a.value i = 0 := le_antisymm (le_of_not_gt hnot) (a.nonneg i)
    simp [hz] at hh
  have hs : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hsq : (sign * (a.value i)⁻¹) ^ 2 = x ^ 2 := by
    rw [mul_pow, hs, one_mul, inv_pow]
    field_simp
    nlinarith
  have hdirac : Measure.dirac (sign * (a.value i)⁻¹) ≤ ξ.mass := by
    apply le_trans _ hmeasure
    simpa only [ReciprocalTail.countingMeasure, ite_eq_left hapos] using
      (Measure.le_sum (fun k => if 0 < a.value k then
        Measure.dirac (sign * (a.value k)⁻¹) else 0) i)
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with he | he
  · have hh := hdirac {x}
    rw [he, hx] at hh
    simp at hh
  · have hh := hdirac {-x}
    rw [he, hnx] at hh
    simp at hh

/-- The two signed reciprocal series together are bounded by the one original
square-separation integral, rather than twice that integral. -/
theorem ExtendedInitial.tailSeparationSeries_summable_le {b : ℝ} (w : ExtendedInitial b)
    (ξ : Configuration) (x B : ℝ) (hmeasure : w.rootMeasure ≤ ξ.mass) (hB : 0 ≤ B)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal B)
    (hp : ∀ i, 1 - x ^ 2 * w.posTail.value i ^ 2 ≠ 0)
    (hn : ∀ i, 1 - x ^ 2 * w.negTail.value i ^ 2 ≠ 0) :
    Summable (fun i => reciprocalSeparationCoefficient x (w.posTail.value i)) ∧
    Summable (fun i => reciprocalSeparationCoefficient x (w.negTail.value i)) ∧
    (∑' i, reciprocalSeparationCoefficient x (w.posTail.value i)) +
      (∑' i, reciprocalSeparationCoefficient x (w.negTail.value i)) ≤ B := by
  have ht := (tailCountingMeasure_le_rootMeasure w).trans hmeasure
  have hpmeasure : w.posTail.countingMeasure 1 ≤ ξ.mass :=
    (le_add_of_nonneg_right bot_le).trans ht
  have hnmeasure : w.negTail.countingMeasure (-1) ≤ ξ.mass :=
    (le_add_of_nonneg_left bot_le).trans ht
  obtain ⟨hsp, _⟩ := w.posTail.separationSeries_summable_le ξ x (by norm_num) hpmeasure hB hsep hp
  obtain ⟨hsn, _⟩ := w.negTail.separationSeries_summable_le ξ x (by norm_num) hnmeasure hB hsep hn
  refine ⟨hsp, hsn, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_add (tsum_nonneg (fun _ => reciprocalSeparationCoefficient_nonneg _ _))
      (tsum_nonneg (fun _ => reciprocalSeparationCoefficient_nonneg _ _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => reciprocalSeparationCoefficient_nonneg _ _) hsp,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => reciprocalSeparationCoefficient_nonneg _ _) hsn,
    ← w.posTail.lintegral_squareSeparationWeight x (sign := 1) (by norm_num) hp,
    ← w.negTail.lintegral_squareSeparationWeight x (sign := -1) (by norm_num) hn,
    ← lintegral_add_measure]
  exact (lintegral_mono' ht (fun _ => le_rfl)).trans
    (by simpa only [squareSeparation_eq_lintegral_weight] using hsep)

/-- The nonexceptional complete outer denominator in (4.10), with the exact
single square-separation exponent and reflected genus-one products. -/
theorem ExtendedInitial.inverse_outerProduct_le_of_squareSeparation {b : ℝ}
    (w : ExtendedInitial b) (ξ : Configuration) (x B : ℝ)
    (hmeasure : w.rootMeasure ≤ ξ.mass) (hB : 0 ≤ B)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal B)
    (hp : ∀ i, 1 - x ^ 2 * w.posTail.value i ^ 2 ≠ 0)
    (hn : ∀ i, 1 - x ^ 2 * w.negTail.value i ^ 2 ≠ 0) :
    ‖genusOneProduct w.posTail.value (x : ℂ) *
      genusOneProduct w.negTail.value (-(x : ℂ))‖⁻¹ ≤
    Real.exp (x ^ 2 * B) *
      ‖genusOneProduct w.posTail.value (-(x : ℂ)) *
        genusOneProduct w.negTail.value (x : ℂ)‖ := by
  obtain ⟨hsp, hsn, hsum⟩ := w.tailSeparationSeries_summable_le ξ x B hmeasure hB hsep hp hn
  have hpn := inverse_genusOneProduct_bound w.posTail.squareSummable x hp hsp
  have hnn := inverse_genusOneProduct_bound w.negTail.squareSummable (-x)
    (by simpa only [neg_sq] using hn) (by simpa only [neg_sq, reciprocalSeparationCoefficient] using hsn)
  simp only [neg_sq, Complex.ofReal_neg, neg_neg] at hnn
  rw [norm_mul, mul_inv_rev]
  calc
    _ ≤ (Real.exp (x ^ 2 * ∑' i, reciprocalSeparationCoefficient x (w.negTail.value i)) *
          ‖genusOneProduct w.negTail.value (x : ℂ)‖) *
        (Real.exp (x ^ 2 * ∑' i, reciprocalSeparationCoefficient x (w.posTail.value i)) *
          ‖genusOneProduct w.posTail.value (-(x : ℂ))‖) :=
      mul_le_mul hnn hpn (by positivity) (by positivity)
    _ = Real.exp (x ^ 2 * ((∑' i, reciprocalSeparationCoefficient x (w.posTail.value i)) +
          (∑' i, reciprocalSeparationCoefficient x (w.negTail.value i)))) *
        ‖genusOneProduct w.posTail.value (-(x : ℂ)) * genusOneProduct w.negTail.value (x : ℂ)‖ := by
      rw [norm_mul, mul_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (sq_nonneg x))) (norm_nonneg _)

/-- Empty finite root list used to isolate the outer denominator. -/
def InnerRoots.empty {b : ℝ} (hb : 0 < b) : InnerRoots b where
  value _ := 0
  nonneg _ := le_rfl
  ordered _ _ _ := le_rfl
  belowCutoff := hb
  finitelyMany := by simp
  zeroCount := 0

@[simp] theorem InnerRoots.empty_indices {b : ℝ} (hb : 0 < b) :
    (InnerRoots.empty hb).indices = ∅ := by
  ext i
  simp [InnerRoots.indices, InnerRoots.empty]

@[simp] theorem InnerRoots.empty_degree {b : ℝ} (hb : 0 < b) :
    (InnerRoots.empty hb).degree = 0 := by
  rw [InnerRoots.degree, InnerRoots.empty_indices]
  rfl

@[simp] theorem InnerRoots.empty_zeroCount {b : ℝ} (hb : 0 < b) :
    (InnerRoots.empty hb).zeroCount = 0 := rfl

/-- The reflected, zero-defect outer product in (4.10), including its linear
exponential. Its reciprocal coordinates are exactly the swapped original tails. -/
def ExtendedInitial.reflectedOuter {b : ℝ} (w : ExtendedInitial b) (hb : 0 < b) : ExtendedInitial b where
  posTail := w.negTail
  negTail := w.posTail
  posInner := InnerRoots.empty hb
  negInner := InnerRoots.empty hb
  zeroConvention := rfl
  gamma1 := -w.gamma1
  delta := (∑' i, w.negTail.value i ^ 2) + (∑' i, w.posTail.value i ^ 2)
  squareBound := le_rfl

@[simp] theorem ExtendedInitial.reflectedOuter_gamma2 {b : ℝ} (w : ExtendedInitial b) (hb : 0 < b) :
    (w.reflectedOuter hb).gamma2 = 0 := by
  simp [ExtendedInitial.gamma2, ExtendedInitial.tailSquares, ExtendedInitial.reflectedOuter]

@[simp] theorem ExtendedInitial.reflectedOuter_tailSquaresFrom {b : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) (m : ℕ) :
    (w.reflectedOuter hb).tailSquaresFrom m = w.tailSquaresFrom m := by
  simp only [ExtendedInitial.tailSquaresFrom, ExtendedInitial.reflectedOuter, add_comm]

/-- Exact reflected outer product, rather than a replacement majorant. -/
theorem ExtendedInitial.canonical_reflectedOuter {b : ℝ} (w : ExtendedInitial b)
    (hb : 0 < b) (z : ℂ) :
    (w.reflectedOuter hb).canonical z = Complex.exp ((w.gamma1 : ℂ) * z) *
      genusOneProduct w.posTail.value (-z) * genusOneProduct w.negTail.value z := by
  unfold ExtendedInitial.canonical
  rw [w.reflectedOuter_gamma2 hb]
  simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero, ExtendedInitial.reflectedOuter,
    neg_neg, Complex.ofReal_neg, InnerRoots.empty_indices, InnerRoots.empty_zeroCount,
    zero_add, pow_zero, mul_one, genusOneProduct]
  ring

/-- The reflected outer products of every coordinate minorant satisfy a common
subquadratic bound. This is the last factor on the right of (4.10). -/
theorem uniform_reflected_outer_minorant_le_exp {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : ExtendedInitial b,
      CanonicalCoordinateMinorant w (u n) → ∀ z : ℂ,
      ‖(w.reflectedOuter hb).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨G, _, D, hhead⟩ := bounded_head_parameters_of_converges h
  let V : Set (ExtendedInitial b) := {r | ∃ n w,
    CanonicalCoordinateMinorant w (u n) ∧ r = w.reflectedOuter hb}
  have ht : ∀ ε > 0, ∃ m : ℕ, ∀ r ∈ V, r.tailSquaresFrom m ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := uniform_tailSquaresFrom_of_gamma2_zero h hzero hvzero hε
    refine ⟨M, ?_⟩
    rintro r ⟨n, w, hw, rfl⟩
    rw [w.reflectedOuter_tailSquaresFrom hb M]
    exact (hw.tailSquaresFrom_le M).trans (hM M le_rfl n)
  obtain ⟨C, hC, hbound⟩ := uniform_norm_canonical_le_exp_of_uniform_tails hb V G 0
    (by rintro r ⟨n, w, hw, rfl⟩; exact w.reflectedOuter_gamma2 hb)
    (by
      rintro r ⟨n, w, hw, rfl⟩
      change |-w.gamma1| ≤ G
      rw [abs_neg, hw.gamma1_eq]
      exact (hhead n).1)
    (by rintro r ⟨n, w, hw, rfl⟩; simp [ExtendedInitial.reflectedOuter]) ht hη
  exact ⟨C, hC, fun n w hw => hbound _ ⟨n, w, hw, rfl⟩⟩

/-- The decaying separation profile in the paper contributes an arbitrarily
small quadratic exponent; its bounded part is absorbed into the constant. -/
theorem exp_separationProfile_le_subquadratic (e : ℝ → ℝ)
    (he : AntitoneOn e (Set.Ici 0)) (he_nonneg : ∀ R ≥ 0, 0 ≤ e R)
    (he_zero : Tendsto e atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      Real.exp (x ^ 2 * e |x|) ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (he_zero.eventually_le_const hη)
  let S := max R 0
  have hS : 0 ≤ S := le_max_right _ _
  refine ⟨Real.exp (S ^ 2 * e 0), Real.exp_pos _, fun x => ?_⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hx : S ≤ |x|
  · have hsmall := hR |x| ((le_max_left R 0).trans hx)
    have hconst : 0 ≤ S ^ 2 * e 0 := mul_nonneg (sq_nonneg _) (he_nonneg 0 le_rfl)
    nlinarith [mul_le_mul_of_nonneg_left hsmall (sq_nonneg x)]
  · have hxS : |x| ≤ S := (lt_of_not_ge hx).le
    have he0 : e |x| ≤ e 0 := he (by simp) (abs_nonneg x) (abs_nonneg x)
    have hxsq : x ^ 2 ≤ S ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hproduct : x ^ 2 * e |x| ≤ S ^ 2 * e 0 :=
      mul_le_mul hxsq he0 (he_nonneg |x| (abs_nonneg x)) (sq_nonneg _)
    nlinarith [mul_nonneg hη.le (sq_nonneg x)]

/-- The outer factor of the interpolation denominator. -/
def ExtendedInitial.outerCanonical {b : ℝ} (w : ExtendedInitial b) (z : ℂ) : ℂ :=
  Complex.exp (-(w.gamma1 : ℂ) * z) * genusOneProduct w.posTail.value z *
    genusOneProduct w.negTail.value (-z)

/-- Equation (4.10), including the original linear exponential. -/
theorem ExtendedInitial.inverse_outerCanonical_le_of_squareSeparation {b : ℝ}
    (w : ExtendedInitial b) (hb : 0 < b) (ξ : Configuration) (x B : ℝ)
    (hmeasure : w.rootMeasure ≤ ξ.mass) (hB : 0 ≤ B)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal B)
    (hp : ∀ i, 1 - x ^ 2 * w.posTail.value i ^ 2 ≠ 0)
    (hn : ∀ i, 1 - x ^ 2 * w.negTail.value i ^ 2 ≠ 0) :
    ‖w.outerCanonical (x : ℂ)‖⁻¹ ≤
      Real.exp (x ^ 2 * B) * ‖(w.reflectedOuter hb).canonical (x : ℂ)‖ := by
  have houter := w.inverse_outerProduct_le_of_squareSeparation ξ x B hmeasure hB hsep hp hn
  have hlin : ‖Complex.exp (-(w.gamma1 : ℂ) * (x : ℂ))‖⁻¹ =
      ‖Complex.exp ((w.gamma1 : ℂ) * (x : ℂ))‖ := by
    simp [Complex.norm_exp, Real.exp_neg]
  rw [ExtendedInitial.outerCanonical, mul_assoc, norm_mul, mul_inv_rev, hlin,
    w.canonical_reflectedOuter hb (x : ℂ), norm_mul, norm_mul]
  simp only [norm_mul] at houter
  apply (mul_le_mul_of_nonneg_right houter (norm_nonneg _)).trans_eq
  rw [norm_mul]
  ring

/-- Uniform subquadratic inverse bound for the nonexceptional outer denominator.
The source square-separation assumption supplies its exponent; the reflected
outer numerator is controlled by (4.5), as in the proof of (4.10). -/
theorem uniform_nonexceptional_outer_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : ExtendedInitial b,
      CanonicalCoordinateMinorant w (u n) → w.rootMeasure ≤ (ξN n).mass →
      ∀ x : ℝ, (ξN n).HasAtom x →
      (∀ i, 1 - x ^ 2 * w.posTail.value i ^ 2 ≠ 0) →
      (∀ i, 1 - x ^ 2 * w.negTail.value i ^ 2 ≠ 0) →
      ‖w.outerCanonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨e, he, hnonneg, hlimit, hsep⟩ := hsep
  obtain ⟨Ce, hCe, heBound⟩ := exp_separationProfile_le_subquadratic e he hnonneg hlimit (half_pos hη)
  obtain ⟨Co, hCo, hoBound⟩ := uniform_reflected_outer_minorant_le_exp hb h hzero hvzero (half_pos hη)
  refine ⟨Ce * Co, mul_pos hCe hCo, ?_⟩
  intro n w hw hmeasure x hx hp hn
  calc
    _ ≤ Real.exp (x ^ 2 * e |x|) * ‖(w.reflectedOuter hb).canonical (x : ℂ)‖ :=
      w.inverse_outerCanonical_le_of_squareSeparation hb (ξN n) x (e |x|) hmeasure
        (hnonneg |x| (abs_nonneg x)) (hsep n x hx) hp hn
    _ ≤ (Ce * Real.exp (η / 2 * x ^ 2)) * (Co * Real.exp (η / 2 * x ^ 2)) := by
      apply mul_le_mul (heBound x) _ (norm_nonneg _) (by positivity)
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hoBound n w hw (x : ℂ)
    _ = _ := by
      rw [show η * x ^ 2 = η / 2 * x ^ 2 + η / 2 * x ^ 2 by ring, Real.exp_add]
      ring

/-- The selected root deletion removes exactly one labelled atom. -/
theorem rootDeletedData_rootMeasure_add {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) :
    (rootDeletedData w x hx).rootMeasure + Measure.dirac x = w.rootMeasure := by
  have hd := Classical.choose_spec (exists_validRootDeletion_of_atom w x hx)
  have he := (Classical.choose (exists_validRootDeletion_of_atom w x hx)).rootMeasure_add w hd.1
  simpa only [hd.2, rootDeletedData] using he

theorem rootDeletedData_rootMeasure_le {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) : (rootDeletedData w x hx).rootMeasure ≤ w.rootMeasure := by
  rw [(rootDeletedData_isEmbedding w x hx).1]
  exact Measure.sub_le

/-- Simplicity discharges the removed-root exception without a multiplicity assumption. -/
theorem rootDeletedData_no_atom {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    (rootDeletedData w x hx).rootMeasure {x} = 0 := by
  have he := congrArg (fun μ : Measure ℝ => μ {x}) (rootDeletedData_rootMeasure_add w x hx)
  have hle : (rootDeletedData w x hx).rootMeasure {x} + 1 ≤ (0 : ℝ≥0∞) + 1 := by
    calc
      _ = w.rootMeasure {x} := by simpa using he
      _ ≤ 1 := hsimple x
      _ = _ := by simp
  exact le_antisymm ((ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hle) bot_le

/-- Delete the reference root and, when present, its opposite. The latter is the
single exceptional genus-one factor isolated after equation (4.9). -/
def symmetricRootDeletedData {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) : ExtendedInitial b :=
  let r := rootDeletedData w x hx
  if hnx : 0 < r.rootMeasure {-x} then rootDeletedData r (-x) hnx else r

theorem symmetricRootDeletedData_minorant {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) : CanonicalCoordinateMinorant (symmetricRootDeletedData w x hx) w := by
  unfold symmetricRootDeletedData
  dsimp only
  split_ifs with hnx
  · exact (rootDeletedData_minorant _ _ hnx).trans (rootDeletedData_minorant w x hx)
  · exact rootDeletedData_minorant w x hx

theorem symmetricRootDeletedData_rootMeasure_le {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) : (symmetricRootDeletedData w x hx).rootMeasure ≤ w.rootMeasure := by
  unfold symmetricRootDeletedData
  dsimp only
  split_ifs with hnx
  · exact (rootDeletedData_rootMeasure_le _ _ hnx).trans (rootDeletedData_rootMeasure_le w x hx)
  · exact rootDeletedData_rootMeasure_le w x hx

theorem symmetricRootDeletedData_no_atoms {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    (symmetricRootDeletedData w x hx).rootMeasure {x} = 0 ∧
      (symmetricRootDeletedData w x hx).rootMeasure {-x} = 0 := by
  have hrx := rootDeletedData_no_atom w x hx hsimple
  have hrsimple : ∀ y, (rootDeletedData w x hx).rootMeasure {y} ≤ 1 :=
    fun y => (rootDeletedData_rootMeasure_le w x hx {y}).trans (hsimple y)
  unfold symmetricRootDeletedData
  dsimp only
  split_ifs with hnx
  · constructor
    · exact le_antisymm ((rootDeletedData_rootMeasure_le _ _ hnx {x}).trans_eq hrx) bot_le
    · exact rootDeletedData_no_atom _ _ hnx hrsimple
  · exact ⟨hrx, le_antisymm (le_of_not_gt hnx) bot_le⟩

/-- Nonexceptionality of both reciprocal tails follows from simplicity after the
paper's explicit removal of the reference root and its possible opposite. -/
theorem symmetricRootDeletedData_nonexceptional {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    (∀ i, 1 - x ^ 2 * (symmetricRootDeletedData w x hx).posTail.value i ^ 2 ≠ 0) ∧
    (∀ i, 1 - x ^ 2 * (symmetricRootDeletedData w x hx).negTail.value i ^ 2 ≠ 0) := by
  let r := symmetricRootDeletedData w x hx
  obtain ⟨hrx, hrnx⟩ := symmetricRootDeletedData_no_atoms w x hx hsimple
  have ht := tailCountingMeasure_le_rootMeasure r
  constructor
  · exact r.posTail.nonexceptional_of_no_atoms r.rootConfiguration x (by norm_num)
      ((le_add_of_nonneg_right bot_le).trans ht) hrx hrnx
  · exact r.negTail.nonexceptional_of_no_atoms r.rootConfiguration x (by norm_num)
      ((le_add_of_nonneg_left bot_le).trans ht) hrx hrnx

/-- The regular part of the source outer denominator has the required uniform
subquadratic inverse bound under the original separation and simplicity inputs.
The isolated opposite-root factor is exactly `e/2` (proved above). -/
theorem uniform_symmetric_deleted_outer_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}),
      ‖(symmetricRootDeletedData (u n) x hx).outerCanonical (x : ℂ)‖⁻¹ ≤
        C * Real.exp (η * x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_nonexceptional_outer_denominator_bound hb h hzero hvzero hsep hη
  refine ⟨C, hC, fun n x hx => ?_⟩
  have hs : ∀ y, (u n).rootMeasure {y} ≤ 1 := by rw [hroot]; exact hsimple n
  obtain ⟨hp, hn⟩ := symmetricRootDeletedData_nonexceptional (u n) x hx hs
  exact hbound n _ (symmetricRootDeletedData_minorant (u n) x hx)
    ((symmetricRootDeletedData_rootMeasure_le (u n) x hx).trans_eq (hroot n)) x
    (by change 0 < (ξN n).mass {x}; rwa [← hroot n]) hp hn

/-- The contribution of a labelled deletion to the outer product. Inner-root
and zero deletions contribute one, while tail deletions remove one genus factor. -/
def RootDeletion.outerFactor {b : ℝ} (d : RootDeletion) (w : ExtendedInitial b) (z : ℂ) : ℂ :=
  match d with
  | .posTail k => genusFactor (z * (w.posTail.value k : ℂ))
  | .negTail k => genusFactor (-z * (w.negTail.value k : ℂ))
  | _ => 1

theorem RootDeletion.outerCanonical_eq_factor {b : ℝ} (d : RootDeletion)
    (w : ExtendedInitial b) (z : ℂ) :
    w.outerCanonical z = d.outerFactor w z * (d.data w).outerCanonical z := by
  cases d with
  | zero => simp [RootDeletion.outerFactor, RootDeletion.data, ExtendedInitial.outerCanonical, ExtendedInitial.eraseZero]
  | posInner k => simp [RootDeletion.outerFactor, RootDeletion.data, ExtendedInitial.outerCanonical, ExtendedInitial.erasePosInner]
  | negInner k => simp [RootDeletion.outerFactor, RootDeletion.data, ExtendedInitial.outerCanonical, ExtendedInitial.eraseNegInner]
  | posTail k =>
    change Complex.exp (-(w.gamma1 : ℂ) * z) * genusOneProduct w.posTail.value z *
      genusOneProduct w.negTail.value (-z) = genusFactor (z * (w.posTail.value k : ℂ)) *
        (Complex.exp (-(w.gamma1 : ℂ) * z) *
          genusOneProduct (fun i => w.posTail.value (eraseNatIndex k i)) z *
            genusOneProduct w.negTail.value (-z))
    rw [genusOneProduct_erase_factor w.posTail.squareSummable k z]
    ring
  | negTail k =>
    change Complex.exp (-(w.gamma1 : ℂ) * z) * genusOneProduct w.posTail.value z *
      genusOneProduct w.negTail.value (-z) = genusFactor (-z * (w.negTail.value k : ℂ)) *
        (Complex.exp (-(w.gamma1 : ℂ) * z) * genusOneProduct w.posTail.value z *
          genusOneProduct (fun i => w.negTail.value (eraseNatIndex k i)) (-z))
    rw [genusOneProduct_erase_factor w.negTail.squareSummable k (-z)]
    ring

/-- A possible opposite root contributes exactly the source's `e/2` when it is
outer, and one when it is inner. The common bound covers both cases. -/
theorem RootDeletion.inverse_outerFactor_at_opposite_le {b : ℝ} (d : RootDeletion)
    (w : ExtendedInitial b) (x : ℝ) (hd : d.Valid w) (hpoint : d.point w = -x) :
    ‖d.outerFactor w (x : ℂ)‖⁻¹ ≤ 1 + Real.exp 1 / 2 := by
  cases d with
  | zero => simp [RootDeletion.outerFactor]; positivity
  | posInner k => simp [RootDeletion.outerFactor]; positivity
  | negInner k => simp [RootDeletion.outerFactor]; positivity
  | posTail k =>
    change 0 < w.posTail.value k at hd
    change (w.posTail.value k)⁻¹ = -x at hpoint
    have hi := inv_mul_cancel₀ hd.ne'
    rw [hpoint] at hi
    have hm : (x : ℂ) * (w.posTail.value k : ℂ) = -1 := by
      exact_mod_cast (show x * w.posTail.value k = -1 by nlinarith)
    rw [RootDeletion.outerFactor, hm, inverse_norm_genusFactor_neg_one]
    linarith
  | negTail k =>
    change 0 < w.negTail.value k at hd
    change -(w.negTail.value k)⁻¹ = -x at hpoint
    have he : (w.negTail.value k)⁻¹ = x := neg_injective hpoint
    have hi := inv_mul_cancel₀ hd.ne'
    rw [he] at hi
    have hm : -(x : ℂ) * (w.negTail.value k : ℂ) = -1 := by
      exact_mod_cast (show -x * w.negTail.value k = -1 by nlinarith)
    rw [RootDeletion.outerFactor, hm, inverse_norm_genusFactor_neg_one]
    linarith

/-- Exact reinsertion of the single possible opposite-root factor. -/
theorem RootDeletion.inverse_outerCanonical_at_opposite_le {b : ℝ} (d : RootDeletion)
    (w : ExtendedInitial b) (x : ℝ) (hd : d.Valid w) (hpoint : d.point w = -x) :
    ‖w.outerCanonical (x : ℂ)‖⁻¹ ≤ (1 + Real.exp 1 / 2) *
      ‖(d.data w).outerCanonical (x : ℂ)‖⁻¹ := by
  rw [d.outerCanonical_eq_factor w (x : ℂ), norm_mul, mul_inv_rev, mul_comm]
  exact mul_le_mul_of_nonneg_right (d.inverse_outerFactor_at_opposite_le w x hd hpoint) (by positivity)

/-- The once-deleted outer denominator differs from the regular symmetric
part only by the explicitly controlled opposite-root factor. -/
theorem inverse_rootDeletedData_outerCanonical_le_symmetric {b : ℝ} (w : ExtendedInitial b)
    (x : ℝ) (hx : 0 < w.rootMeasure {x}) :
    ‖(rootDeletedData w x hx).outerCanonical (x : ℂ)‖⁻¹ ≤ (1 + Real.exp 1 / 2) *
      ‖(symmetricRootDeletedData w x hx).outerCanonical (x : ℂ)‖⁻¹ := by
  unfold symmetricRootDeletedData
  dsimp only
  split_ifs with hnx
  · let d := Classical.choose (exists_validRootDeletion_of_atom (rootDeletedData w x hx) (-x) hnx)
    have hd := Classical.choose_spec (exists_validRootDeletion_of_atom (rootDeletedData w x hx) (-x) hnx)
    exact d.inverse_outerCanonical_at_opposite_le _ x hd.1 hd.2
  · apply le_mul_of_one_le_left (by positivity)
    have hp : 0 ≤ Real.exp 1 / 2 := by positivity
    linarith

/-- The full once-deleted outer denominator in Proposition 4.4 satisfies the
source uniform subquadratic inverse bound, including possible opposite roots. -/
theorem uniform_deleted_outer_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}),
      ‖(rootDeletedData (u n) x hx).outerCanonical (x : ℂ)‖⁻¹ ≤
        C * Real.exp (η * x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_symmetric_deleted_outer_denominator_bound hb h hzero hvzero hroot hsimple hsep hη
  refine ⟨(1 + Real.exp 1 / 2) * C, by positivity, fun n x hx => ?_⟩
  apply (inverse_rootDeletedData_outerCanonical_le_symmetric (u n) x hx).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbound n x hx)
    (show 0 ≤ 1 + Real.exp 1 / 2 by positivity)

/-- Finite inner polynomial in the interpolation denominator. -/
def ExtendedInitial.innerPolynomial {b : ℝ} (w : ExtendedInitial b) (z : ℂ) : ℂ :=
  z ^ (w.posInner.zeroCount + w.negInner.zeroCount) *
    (∏ j ∈ w.posInner.indices, (z - (w.posInner.value j : ℂ))) *
    (∏ j ∈ w.negInner.indices, (z + (w.negInner.value j : ℂ)))

theorem ExtendedInitial.canonical_eq_inner_mul_outer {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (z : ℂ) :
    w.canonical z = w.innerPolynomial z * w.outerCanonical z := by
  unfold ExtendedInitial.canonical ExtendedInitial.innerPolynomial ExtendedInitial.outerCanonical genusOneProduct
  rw [hzero]
  simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero]
  ring

/-- On the exterior of a fixed box, every inner polynomial factor has norm at
least one. This estimate is independent of the number of inner roots. -/
theorem ExtendedInitial.one_le_norm_innerPolynomial {b : ℝ} (hb : 0 < b)
    (w : ExtendedInitial b) (x : ℝ) (hx : b + 1 ≤ |x|) :
    1 ≤ ‖w.innerPolynomial (x : ℂ)‖ := by
  have hfactor : ∀ a : ℝ, |a| < b → 1 ≤ ‖(x : ℂ) - (a : ℂ)‖ := by
    intro a ha
    have ht : |x| ≤ |x - a| + |a| := by simpa only [sub_add_cancel] using abs_add_le (x - a) a
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hpos : 1 ≤ ∏ j ∈ w.posInner.indices, ‖(x : ℂ) - (w.posInner.value j : ℂ)‖ := by
    calc
      1 = ∏ _j ∈ w.posInner.indices, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro j _
        apply hfactor
        rw [abs_of_nonneg (w.posInner.nonneg j)]
        exact (w.posInner.ordered (Nat.zero_le j)).trans_lt w.posInner.belowCutoff
  have hneg : 1 ≤ ∏ j ∈ w.negInner.indices, ‖(x : ℂ) + (w.negInner.value j : ℂ)‖ := by
    calc
      1 = ∏ _j ∈ w.negInner.indices, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro j _
        have hh := hfactor (-w.negInner.value j) (by
          rw [abs_neg, abs_of_nonneg (w.negInner.nonneg j)]
          exact (w.negInner.ordered (Nat.zero_le j)).trans_lt w.negInner.belowCutoff)
        simpa only [Complex.ofReal_neg, sub_neg_eq_add] using hh
  have hz : 1 ≤ ‖(x : ℂ)‖ ^ (w.posInner.zeroCount + w.negInner.zeroCount) := by
    apply one_le_pow₀
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  unfold ExtendedInitial.innerPolynomial
  rw [norm_mul, norm_mul, norm_pow, norm_prod, norm_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hz hpos) hneg

/-- The finite inner factor cannot enlarge the inverse denominator outside the
fixed inner box. -/
theorem ExtendedInitial.inverse_canonical_le_outer_of_large {b : ℝ} (hb : 0 < b)
    (w : ExtendedInitial b) (hzero : w.gamma2 = 0) (x : ℝ) (hx : b + 1 ≤ |x|) :
    ‖w.canonical (x : ℂ)‖⁻¹ ≤ ‖w.outerCanonical (x : ℂ)‖⁻¹ := by
  rw [w.canonical_eq_inner_mul_outer hzero, norm_mul, mul_inv_rev]
  apply mul_le_of_le_one_right (by positivity)
  exact inv_le_one_of_one_le₀ (w.one_le_norm_innerPolynomial hb x hx)

/-- Equation (4.8) for all reference roots outside one fixed compact box, under
exactly the original separation and simplicity inputs. -/
theorem uniform_deleted_denominator_bound_of_large_root {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}), b + 1 ≤ |x| →
      ‖(rootDeletedData (u n) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_deleted_outer_denominator_bound hb h hzero hvzero hroot hsimple hsep hη
  refine ⟨C, hC, fun n x hx hlarge => ?_⟩
  exact ((rootDeletedData (u n) x hx).inverse_canonical_le_outer_of_large hb
    (rootDeletedData_minorant (u n) x hx).gamma2_zero x hlarge).trans (hbound n x hx)

/-- A sorted finite positive support is an initial segment. This is the explicit
carrier bridge for the finite-degree argument in the compact denominator region. -/
theorem InnerRoots.indices_eq_initialSegment {b : ℝ} (a : InnerRoots b) :
    a.indices = range a.indices.card := by
  have hmem (i : ℕ) : i ∈ a.indices ↔ 0 < a.value i := by simp [InnerRoots.indices]
  by_cases hs : a.indices.Nonempty
  · let m := a.indices.max' hs
    have hm : m ∈ a.indices := max'_mem _ _
    have hrange : a.indices = range (m + 1) := by
      ext i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun hi => le_max' _ _ hi,
        fun hi => (hmem i).2 (((hmem m).1 hm).trans_le (a.ordered hi))⟩
    conv_rhs => rw [hrange, card_range]
    exact hrange
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem InnerRoots.positive_iff_lt_card {b : ℝ} (a : InnerRoots b) (j : ℕ) :
    0 < a.value j ↔ j < a.indices.card := by
  have hh : j ∈ a.indices ↔ 0 < a.value j := by simp [InnerRoots.indices]
  rw [a.indices_eq_initialSegment, Finset.mem_range] at hh
  exact hh.symm

private theorem bounded_nonnegative_sequence_from_eventual_bound (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) {C : ℝ} (hC : ∀ᶠ n in atTop, f n ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, f n ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let M := max C 0 + ∑ n ∈ range N, f n
  have hsum : 0 ≤ ∑ n ∈ range N, f n := sum_nonneg fun n _ => hf n
  refine ⟨M, by dsimp only [M]; positivity, fun n => ?_⟩
  by_cases hn : n < N
  · have hsmall : f n ≤ ∑ k ∈ range N, f k := single_le_sum (fun k _ => hf k) (Finset.mem_range.mpr hn)
    dsimp only [M]
    linarith [le_max_right C 0]
  · have hlarge := hN n (Nat.le_of_not_gt hn)
    dsimp only [M]
    linarith [le_max_left C 0]

/-- The negative inner roots have uniformly bounded reciprocals along a
convergent family: their degrees stabilize and their zero count is always zero.
This controls a possible opposite-root factor in the compact inner region. -/
theorem uniform_inverse_negative_inner_of_converges {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j, 0 < (u n).negInner.value j → ((u n).negInner.value j)⁻¹ ≤ B := by
  let d : ℕ := v.negInner.degree
  let f : ℕ → ℝ := fun n => if (u n).negInner.degree = 0 then 0 else
    ((u n).negInner.value ((u n).negInner.degree - 1))⁻¹
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr ((u n).negInner.nonneg _)
  have hdeg : ∀ᶠ n in atTop, (u n).negInner.degree = d := h.2.2.2.2.1.mono (fun _ hn => hn.2)
  have hbounded : ∃ B : ℝ, ∀ᶠ n in atTop, f n ≤ B := by
    by_cases hd : d = 0
    · refine ⟨0, ?_⟩
      filter_upwards [hdeg] with n hn
      simp only [f, hn, hd, ite_true, le_refl]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hvpos : 0 < v.negInner.value (d - 1) := by
        apply (v.negInner.positive_iff_lt_card _).mpr
        have he : v.negInner.indices.card = d := by
          dsimp only [d, InnerRoots.degree]
          rw [v.zeroConvention, add_zero]
        rw [he]
        omega
      have ht := (h.2.2.2.1 (d - 1)).inv₀ hvpos.ne'
      refine ⟨(v.negInner.value (d - 1))⁻¹ + 1, ?_⟩
      filter_upwards [hdeg, ht.eventually_le_const (lt_add_one _)] with n hn hh
      simpa only [f, hn, ite_eq_right hd] using hh
  obtain ⟨B₀, hB₀⟩ := hbounded
  obtain ⟨B, hB, hbound⟩ := bounded_nonnegative_sequence_from_eventual_bound f hf hB₀
  refine ⟨B, hB, fun n j hj => ?_⟩
  have hcard : j < (u n).negInner.indices.card := ((u n).negInner.positive_iff_lt_card j).mp hj
  have hdcard : (u n).negInner.degree = (u n).negInner.indices.card := by
    simp only [InnerRoots.degree, (u n).zeroConvention, add_zero]
  have hdpos : 0 < (u n).negInner.degree := by omega
  have hlastpos : 0 < (u n).negInner.value ((u n).negInner.degree - 1) := by
    apply ((u n).negInner.positive_iff_lt_card _).mpr
    omega
  apply le_trans _ (hbound n)
  dsimp only [f]
  rw [ite_eq_right (Nat.ne_of_gt hdpos)]
  apply inv_anti₀ hlastpos
  apply (u n).negInner.ordered
  omega




theorem uniform_inverse_negative_atom_of_converges {b : ℝ} (_hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, 0 < (u n).rootMeasure {x} → x < 0 → |x|⁻¹ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := uniform_inverse_negative_inner_of_converges h
  refine ⟨max B b⁻¹, le_max_of_le_left hB, ?_⟩
  intro n x hx hneg
  obtain ⟨d, hd, hpoint⟩ := exists_validRootDeletion_of_atom (u n) x hx
  cases d with
  | zero => change 0 = x at hpoint; linarith
  | posInner k =>
    change (u n).posInner.value k = x at hpoint
    linarith [(u n).posInner.nonneg k]
  | negInner k =>
    change 0 < (u n).negInner.value k at hd
    change -(u n).negInner.value k = x at hpoint
    have habs : |x| = (u n).negInner.value k := by rw [← hpoint, abs_neg, abs_of_pos hd]
    rw [habs]
    exact (hbound n k hd).trans (le_max_left _ _)
  | posTail k =>
    change 0 < (u n).posTail.value k at hd
    change ((u n).posTail.value k)⁻¹ = x at hpoint
    linarith [inv_pos.mpr hd]
  | negTail k =>
    change 0 < (u n).negTail.value k at hd
    change -((u n).negTail.value k)⁻¹ = x at hpoint
    have habs : |x| = ((u n).negTail.value k)⁻¹ := by
      rw [← hpoint, abs_neg, abs_of_pos (inv_pos.mpr hd)]
    rw [habs, inv_inv]
    exact ((u n).negTail.ordered (Nat.zero_le k)).trans
      ((u n).negTail.belowCutoff.le.trans (le_max_right _ _))

/-- The separation functional controls the distance to every nonexceptional
root. The only excluded opposite root is controlled by its negative member. -/
theorem inverse_distance_to_inner_atom_le {b : ℝ} (hb : 0 < b)
    (ξ : Configuration) (x y E B : ℝ) (hE : 0 ≤ E) (_hB : 0 ≤ B)
    (hx : ξ.HasAtom x) (hy : Measure.dirac y ≤ ξ.mass) (hxy : y ≠ x)
    (hxbox : |x| ≤ b + 1) (hybox : |y| < b)
    (hsep : squareSeparation ξ x ≤ ENNReal.ofReal E)
    (hnegative : ∀ z, ξ.HasAtom z → z < 0 → |z|⁻¹ ≤ B) :
    |x - y|⁻¹ ≤ max 1 (max B ((2 * b + 1) * E)) := by
  by_cases hop : y = -x
  · have hxne : x ≠ 0 := by intro hh; apply hxy; simpa [hh] using hop
    have hbound : |x|⁻¹ ≤ B := by
      by_cases hxneg : x < 0
      · exact hnegative x hx hxneg
      · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hxne)
        have hyatom : ξ.HasAtom y := by
          change 0 < ξ.mass {y}
          exact lt_of_lt_of_le (by simp) (hy {y})
        have hh := hnegative y hyatom (by rw [hop]; linarith)
        simpa only [hop, abs_neg] using hh
    have he : |x - y| = 2 * |x| := by
      rw [hop, sub_neg_eq_add, ← two_mul, abs_mul]
      norm_num
    rw [he]
    exact ((inv_anti₀ (abs_pos.mpr hxne) (by linarith [abs_nonneg x])).trans hbound).trans
      ((le_max_left B _).trans (le_max_right 1 _))
  · have hweight : ENNReal.ofReal |y ^ 2 - x ^ 2|⁻¹ ≤ ENNReal.ofReal E := by
      calc
        _ = ∫⁻ z, squareSeparationWeight x z ∂Measure.dirac y := by
          rw [lintegral_dirac]
          simp only [squareSeparationWeight, indicator_of_mem (show y ∈ {z : ℝ | z ≠ x ∧ z ≠ -x} from ⟨hxy, hop⟩)]
        _ ≤ ∫⁻ z, squareSeparationWeight x z ∂ξ.mass := lintegral_mono' hy (fun _ => le_rfl)
        _ ≤ _ := by simpa only [squareSeparation_eq_lintegral_weight] using hsep
    have hsquare : |y ^ 2 - x ^ 2|⁻¹ ≤ E := (ENNReal.ofReal_le_ofReal_iff hE).mp hweight
    have hsumne : x + y ≠ 0 := by intro hh; apply hop; linarith
    have he : |y ^ 2 - x ^ 2| = |x - y| * |x + y| := by
      rw [show y ^ 2 - x ^ 2 = -(x - y) * (x + y) by ring, abs_mul, abs_neg]
    have hid : |x - y|⁻¹ = |x + y| * |y ^ 2 - x ^ 2|⁻¹ := by
      rw [he, mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hsumne), one_mul]
    rw [hid]
    have hsum : |x + y| ≤ 2 * b + 1 := (abs_add_le x y).trans (by linarith)
    exact (mul_le_mul hsum hsquare (inv_nonneg.mpr (abs_nonneg _)) (by linarith)).trans
      ((le_max_right B _).trans (le_max_right 1 _))

/-- A valid labelled root contributes one full Dirac measure. -/
theorem RootDeletion.dirac_point_le {b : ℝ} (d : RootDeletion) (w : ExtendedInitial b)
    (hd : d.Valid w) : Measure.dirac (d.point w) ≤ w.rootMeasure := by
  rw [← d.rootMeasure_add w hd]
  exact le_add_of_nonneg_left bot_le

/-- A bound for inverse distances to inner atoms bounds the complete finite
inner polynomial, with precisely its padded degree. -/
theorem ExtendedInitial.inverse_innerPolynomial_le_pow {b : ℝ} (w : ExtendedInitial b)
    (x M : ℝ) (hM : 1 ≤ M)
    (hbound : ∀ y, Measure.dirac y ≤ w.rootMeasure → |y| < b → |x - y|⁻¹ ≤ M) :
    ‖w.innerPolynomial (x : ℂ)‖⁻¹ ≤ M ^ (w.posInner.degree + w.negInner.degree) := by
  have hpos : ∀ j ∈ w.posInner.indices, ‖(x : ℂ) - (w.posInner.value j : ℂ)‖⁻¹ ≤ M := by
    intro j hj
    have hp : 0 < w.posInner.value j := by simpa [InnerRoots.indices] using hj
    have hh := hbound (w.posInner.value j) ((RootDeletion.posInner j).dirac_point_le w hp) (by
      rw [abs_of_pos hp]
      exact (w.posInner.ordered (Nat.zero_le j)).trans_lt w.posInner.belowCutoff)
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hh
  have hneg : ∀ j ∈ w.negInner.indices, ‖(x : ℂ) + (w.negInner.value j : ℂ)‖⁻¹ ≤ M := by
    intro j hj
    have hp : 0 < w.negInner.value j := by simpa [InnerRoots.indices] using hj
    have hh := hbound (-w.negInner.value j) ((RootDeletion.negInner j).dirac_point_le w hp) (by
      rw [abs_neg, abs_of_pos hp]
      exact (w.negInner.ordered (Nat.zero_le j)).trans_lt w.negInner.belowCutoff)
    simpa only [sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] using hh
  have hz : ‖(x : ℂ)‖⁻¹ ^ (w.posInner.zeroCount + w.negInner.zeroCount) ≤
      M ^ (w.posInner.zeroCount + w.negInner.zeroCount) := by
    by_cases hzero : w.posInner.zeroCount + w.negInner.zeroCount = 0
    · simp only [hzero, pow_zero, le_refl]
    · have hp : 0 < w.posInner.zeroCount := by have hh := w.zeroConvention; omega
      have hh := hbound 0 (RootDeletion.zero.dirac_point_le w hp) (by simpa using w.posInner.belowCutoff.trans_le' (w.posInner.nonneg 0))
      apply pow_le_pow_left₀ (by positivity)
      simpa only [sub_zero, Complex.norm_real, Real.norm_eq_abs] using hh
  unfold ExtendedInitial.innerPolynomial
  rw [norm_mul, norm_mul, mul_inv_rev, mul_inv_rev, norm_pow, ← inv_pow, norm_prod, norm_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  have hpp : (∏ j ∈ w.posInner.indices, ‖(x : ℂ) - (w.posInner.value j : ℂ)‖⁻¹) ≤ M ^ w.posInner.indices.card := by
    simpa using Finset.prod_le_prod₀ (fun _ _ => by positivity) hpos
  have hnp : (∏ j ∈ w.negInner.indices, ‖(x : ℂ) + (w.negInner.value j : ℂ)‖⁻¹) ≤ M ^ w.negInner.indices.card := by
    simpa using Finset.prod_le_prod₀ (fun _ _ => by positivity) hneg
  calc
    _ ≤ M ^ w.negInner.indices.card * (M ^ w.posInner.indices.card * M ^ (w.posInner.zeroCount + w.negInner.zeroCount)) :=
      mul_le_mul hnp (mul_le_mul hpp hz (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by simp only [InnerRoots.degree, ← pow_add]; congr 1; omega

/-- Uniform compact-region estimate for the complete deleted inner polynomial.
The source separation bound controls ordinary roots; the stabilized negative
inner degree controls the single possible opposite-root factor. -/
theorem uniform_deleted_inner_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}),
      ‖(rootDeletedData (u n) x hx).innerPolynomial (x : ℂ)‖⁻¹ ≤ C := by
  obtain ⟨e, he, hnonneg, hlimit, hsep⟩ := hsep
  obtain ⟨B, hB, hnegative⟩ := uniform_inverse_negative_atom_of_converges hb h
  obtain ⟨G, hG, D, hdegree⟩ := bounded_head_parameters_of_converges h
  let M := max 1 (max B ((2 * b + 1) * e 0))
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M ^ D, pow_pos hMpos _, fun n x hx => ?_⟩
  let w := rootDeletedData (u n) x hx
  have hw := rootDeletedData_minorant (u n) x hx
  have hwmeasure : w.rootMeasure ≤ (ξN n).mass :=
    (rootDeletedData_rootMeasure_le (u n) x hx).trans_eq (hroot n)
  have hno : w.rootMeasure {x} = 0 := rootDeletedData_no_atom (u n) x hx (by rw [hroot]; exact hsimple n)
  have hdeg : w.posInner.degree + w.negInner.degree ≤ D := hw.innerDegree_le.trans (hdegree n).2
  by_cases hxbox : |x| ≤ b + 1
  · apply (w.inverse_innerPolynomial_le_pow x M hM ?_).trans
      (pow_le_pow_right₀ hM hdeg)
    intro y hy hybox
    have hxy : y ≠ x := by
      intro heq
      have hh := hy {x}
      rw [heq, hno] at hh
      simp at hh
    apply inverse_distance_to_inner_atom_le hb (ξN n) x y (e 0) B (hnonneg 0 le_rfl) hB
      (by change 0 < (ξN n).mass {x}; rwa [← hroot n]) (hy.trans hwmeasure) hxy hxbox hybox
    · apply (hsep n x (by change 0 < (ξN n).mass {x}; rwa [← hroot n])).trans
      apply ENNReal.ofReal_le_ofReal
      exact he (by simp) (abs_nonneg x) (abs_nonneg x)
    · intro z hz hneg
      exact hnegative n z (by change 0 < (ξN n).mass {z} at hz; rwa [hroot n]) hneg
  · have hone : ‖w.innerPolynomial (x : ℂ)‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (w.one_le_norm_innerPolynomial hb x (le_of_lt (lt_of_not_ge hxbox)))
    exact hone.trans (one_le_pow₀ hM)

/-- The full approximant denominator estimate (4.8): deletion at a source atom
has a common subquadratic inverse bound, with no nonexceptionality or auxiliary
summability assumptions. -/
theorem uniform_deleted_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}),
      ‖(rootDeletedData (u n) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨Ci, hCi, hi⟩ := uniform_deleted_inner_denominator_bound hb h hroot hsimple hsep
  obtain ⟨Co, hCo, ho⟩ := uniform_deleted_outer_denominator_bound hb h hzero hvzero hroot hsimple hsep hη
  refine ⟨Ci * Co, mul_pos hCi hCo, fun n x hx => ?_⟩
  rw [(rootDeletedData (u n) x hx).canonical_eq_inner_mul_outer
    (rootDeletedData_minorant (u n) x hx).gamma2_zero, norm_mul, mul_inv_rev]
  apply (mul_le_mul (ho n x hx) (hi n x hx) (by positivity) (by positivity)).trans_eq
  ring

/-- Source-hypothesis packaging of (4.8), using Lemma 4.2 to discharge the
limiting Gaussian defect. -/
theorem uniform_deleted_denominator_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ∀ n, (ξN n).Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x (hx : 0 < (u n).rootMeasure {x}),
      ‖(rootDeletedData (u n) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) :=
  uniform_deleted_denominator_bound hb h (fun n => (hemb n).2.2)
    (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep)
    (fun n => (hemb n).1) hsimple hsep hη

/-- Spatial truncation removes reciprocal atoms and never increases the root
measure. This domination holds even before imposing a source cutoff convention. -/
theorem ReciprocalTail.countingMeasure_spatialTruncate_le {b : ℝ} (a : ReciprocalTail b)
    (L sign : ℝ) : (a.spatialTruncate L).countingMeasure sign ≤ a.countingMeasure sign := by
  unfold ReciprocalTail.countingMeasure
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : L⁻¹ < a.value j
  · simp only [ReciprocalTail.spatialTruncate_value, ite_eq_left hj, le_refl]
  · simp only [ReciprocalTail.spatialTruncate_value, ite_eq_right hj, lt_self_iff_false, ite_false]
    exact bot_le

theorem ExtendedInitial.rootMeasure_spatialTruncate_le {b : ℝ} (w : ExtendedInitial b)
    (L : ℝ) : (w.spatialTruncate L).rootMeasure ≤ w.rootMeasure := by
  rw [rootMeasure_eq_inner_add_tail, rootMeasure_eq_inner_add_tail]
  have hinner : innerRootMeasure (w.spatialTruncate L) = innerRootMeasure w := rfl
  rw [hinner]
  exact add_le_add (add_le_add le_rfl (w.posTail.countingMeasure_spatialTruncate_le L 1))
    (w.negTail.countingMeasure_spatialTruncate_le L (-1))

/-- Uniform denominator control is stable under actual subconfigurations that
are coordinate minorants. The mass domination premise is a checked bridge for
spatial truncation, not an additional source hypothesis. -/
theorem uniform_deleted_denominator_bound_of_subdata {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n w, CanonicalCoordinateMinorant w (u n) →
      w.rootMeasure ≤ (ξN n).mass → ∀ x (hx : 0 < w.rootMeasure {x}),
      ‖(rootDeletedData w x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨Co, hCo, ho⟩ := uniform_nonexceptional_outer_denominator_bound hb h hzero hvzero hsep hη
  obtain ⟨e, he, hnonneg, hlimit, hseparation⟩ := hsep
  obtain ⟨B, hB, hnegative⟩ := uniform_inverse_negative_atom_of_converges hb h
  obtain ⟨G, hG, D, hdegree⟩ := bounded_head_parameters_of_converges h
  let M := max 1 (max B ((2 * b + 1) * e 0))
  let A := 1 + Real.exp 1 / 2
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨M ^ D * (A * Co), by positivity, ?_⟩
  intro n w hw hmeasure x hx
  have hwsimple : ∀ y, w.rootMeasure {y} ≤ 1 := fun y => (hmeasure {y}).trans (hsimple n y)
  have hxsource : (ξN n).HasAtom x := hx.trans_le (hmeasure {x})
  let r := rootDeletedData w x hx
  have hr := rootDeletedData_minorant w x hx
  have hrmeasure : r.rootMeasure ≤ (ξN n).mass := (rootDeletedData_rootMeasure_le w x hx).trans hmeasure
  have hno : r.rootMeasure {x} = 0 := rootDeletedData_no_atom w x hx hwsimple
  have hdeg : r.posInner.degree + r.negInner.degree ≤ D :=
    hr.innerDegree_le.trans (hw.innerDegree_le.trans (hdegree n).2)
  have hinner : ‖r.innerPolynomial (x : ℂ)‖⁻¹ ≤ M ^ D := by
    by_cases hxbox : |x| ≤ b + 1
    · apply (r.inverse_innerPolynomial_le_pow x M hM ?_).trans (pow_le_pow_right₀ hM hdeg)
      intro y hy hybox
      have hxy : y ≠ x := by
        intro heq
        have hh := hy {x}
        rw [heq, hno] at hh
        simp at hh
      apply inverse_distance_to_inner_atom_le hb (ξN n) x y (e 0) B (hnonneg 0 le_rfl) hB
        hxsource (hy.trans hrmeasure) hxy hxbox hybox
      · apply (hseparation n x hxsource).trans
        exact ENNReal.ofReal_le_ofReal (he (by simp) (abs_nonneg x) (abs_nonneg x))
      · intro z hz hneg
        exact hnegative n z (by change 0 < (ξN n).mass {z} at hz; rwa [hroot n]) hneg
    · exact (inv_le_one_of_one_le₀ (r.one_le_norm_innerPolynomial hb x (le_of_lt (lt_of_not_ge hxbox)))).trans
        (one_le_pow₀ hM)
  obtain ⟨hp, hn⟩ := symmetricRootDeletedData_nonexceptional w x hx hwsimple
  have hregular := ho n (symmetricRootDeletedData w x hx)
    ((symmetricRootDeletedData_minorant w x hx).trans hw)
    ((symmetricRootDeletedData_rootMeasure_le w x hx).trans hmeasure) x hxsource hp hn
  have houter : ‖r.outerCanonical (x : ℂ)‖⁻¹ ≤ A * Co * Real.exp (η * x ^ 2) := by
    apply (inverse_rootDeletedData_outerCanonical_le_symmetric w x hx).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hregular hA.le
  rw [r.canonical_eq_inner_mul_outer hr.gamma2_zero, norm_mul, mul_inv_rev]
  apply (mul_le_mul houter hinner (by positivity) (by positivity)).trans_eq
  ring

/-- One constant controls the deleted denominators of the approximants and all
of their spatial truncations. The truncation mass bridge is proved above. -/
theorem uniform_deleted_and_truncated_denominator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (∀ x (hx : 0 < (u n).rootMeasure {x}),
        ‖(rootDeletedData (u n) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2)) ∧
      ∀ L x (hx : 0 < ((u n).spatialTruncate L).rootMeasure {x}),
        ‖(rootDeletedData ((u n).spatialTruncate L) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_deleted_denominator_bound_of_subdata hb h hzero hvzero hroot hsimple hsep hη
  refine ⟨C, hC, fun n => ⟨?_, ?_⟩⟩
  · exact hbound n (u n) ⟨hzero n, rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩ (hroot n).le
  · intro L
    exact hbound n _ ((u n).spatialTruncate_minorant L)
      (((u n).rootMeasure_spatialTruncate_le L).trans_eq (hroot n))

/-- Exact original-source packaging of the common approximant/truncation
estimate (4.8). -/
theorem uniform_deleted_and_truncated_denominator_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ∀ n, (ξN n).Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (∀ x (hx : 0 < (u n).rootMeasure {x}),
        ‖(rootDeletedData (u n) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2)) ∧
      ∀ L x (hx : 0 < ((u n).spatialTruncate L).rootMeasure {x}),
        ‖(rootDeletedData ((u n).spatialTruncate L) x hx).canonical (x : ℂ)‖⁻¹ ≤ C * Real.exp (η * x ^ 2) :=
  uniform_deleted_and_truncated_denominator_bound hb h (fun n => (hemb n).2.2)
    (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep)
    (fun n => (hemb n).1) hsimple hsep hη

/-- An absent root cannot be a zero of the canonical product on the real axis. -/
theorem ExtendedInitial.canonical_ne_zero_of_no_atom {b : ℝ} (w : ExtendedInitial b)
    (x : ℝ) (hno : w.rootMeasure {x} = 0) : w.canonical (x : ℂ) ≠ 0 := by
  have hpoint : ∀ d : RootDeletion, d.Valid w → d.point w ≠ x := by
    intro d hd he
    have hh := d.dirac_point_le w hd {x}
    rw [he, hno] at hh
    simp at hh
  have hz : (x : ℂ) ^ (w.posInner.zeroCount + w.negInner.zeroCount) ≠ 0 := by
    by_cases he : w.posInner.zeroCount + w.negInner.zeroCount = 0
    · simp only [he, pow_zero, ne_eq, one_ne_zero, not_false_eq_true]
    · apply pow_ne_zero
      intro hx
      have hxreal : x = 0 := by exact_mod_cast hx
      have hp : 0 < w.posInner.zeroCount := by have hh := w.zeroConvention; omega
      exact hpoint .zero hp (by simpa only [RootDeletion.point] using hxreal.symm)
  have hp : (∏ j ∈ w.posInner.indices, ((x : ℂ) - (w.posInner.value j : ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hv : 0 < w.posInner.value j := by simpa [InnerRoots.indices] using hj
    intro he
    have hr : x = w.posInner.value j := by exact_mod_cast (sub_eq_zero.mp he)
    exact hpoint (.posInner j) hv hr.symm
  have hn : (∏ j ∈ w.negInner.indices, ((x : ℂ) + (w.negInner.value j : ℂ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hv : 0 < w.negInner.value j := by simpa [InnerRoots.indices] using hj
    intro he
    have hr : x + w.negInner.value j = 0 := by exact_mod_cast he
    exact hpoint (.negInner j) hv (by change -w.negInner.value j = x; linarith)
  have hpt : genusOneProduct w.posTail.value (x : ℂ) ≠ 0 := by
    rw [ne_eq, genusOneProduct_eq_zero_iff w.posTail.squareSummable]
    rintro ⟨j, hj⟩
    have hr : x * w.posTail.value j = 1 := by exact_mod_cast hj
    have hv : 0 < w.posTail.value j := by
      by_contra hnot
      have he : w.posTail.value j = 0 := le_antisymm (le_of_not_gt hnot) (w.posTail.nonneg j)
      simp [he] at hr
    have he : (w.posTail.value j)⁻¹ = x := by
      apply mul_right_cancel₀ hv.ne'
      rw [inv_mul_cancel₀ hv.ne', hr]
    exact hpoint (.posTail j) hv he
  have hnt : genusOneProduct w.negTail.value (-(x : ℂ)) ≠ 0 := by
    rw [ne_eq, genusOneProduct_eq_zero_iff w.negTail.squareSummable]
    rintro ⟨j, hj⟩
    have hr : -x * w.negTail.value j = 1 := by exact_mod_cast hj
    have hv : 0 < w.negTail.value j := by
      by_contra hnot
      have he : w.negTail.value j = 0 := le_antisymm (le_of_not_gt hnot) (w.negTail.nonneg j)
      simp [he] at hr
    have he : -(w.negTail.value j)⁻¹ = x := by
      have hh : (w.negTail.value j)⁻¹ = -x := by
        apply mul_right_cancel₀ hv.ne'
        rw [inv_mul_cancel₀ hv.ne', hr]
      rw [hh, neg_neg]
    exact hpoint (.negTail j) hv he
  unfold ExtendedInitial.canonical
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.exp_ne_zero _) hz) hp) hn) hpt) hnt

/-- The source simple-root deletion has a nonzero normalization denominator. -/
theorem rootDeletedData_canonical_ne_zero {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    (rootDeletedData w x hx).canonical (x : ℂ) ≠ 0 :=
  (rootDeletedData w x hx).canonical_ne_zero_of_no_atom x (rootDeletedData_no_atom w x hx hsimple)

/-- The normalized entire interpolation function at a labelled simple atom,
using the exact root-deletion embedding proved in `InterpolationBounds`. -/
def rootInterpolation {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (z : ℂ) : ℂ :=
  (rootDeletedData w x hx).canonical z / (rootDeletedData w x hx).canonical (x : ℂ)

theorem rootInterpolation_at_root {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    rootInterpolation w x hx (x : ℂ) = 1 := by
  exact div_self (rootDeletedData_canonical_ne_zero w x hx hsimple)

/-- Uniform subquadratic estimate (4.3) for the normalized interpolation
functions of all approximants and all their spatial truncations. -/
theorem uniform_rootInterpolation_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ∀ n, (ξN n).Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n z,
      (∀ x (hx : 0 < (u n).rootMeasure {x}),
        ‖rootInterpolation (u n) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      ∀ L x (hx : 0 < ((u n).spatialTruncate L).rootMeasure {x}),
        ‖rootInterpolation ((u n).spatialTruncate L) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  have hzero : ∀ n, (u n).gamma2 = 0 := fun n => (hemb n).2.2
  have hvzero := gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep
  obtain ⟨Cn, hCn, hn⟩ := uniform_norm_rootDeletedData_le_exp hb h hzero hvzero hη
  obtain ⟨Cd, hCd, hd⟩ := uniform_deleted_and_truncated_denominator_bound hb h hzero hvzero
    (fun n => (hemb n).1) hsimple hsep hη
  have hcombine : ∀ (w : ExtendedInitial b) (x : ℝ) (hx : 0 < w.rootMeasure {x}) (z : ℂ),
      ‖(rootDeletedData w x hx).canonical z‖ ≤ Cn * Real.exp (η * ‖z‖ ^ 2) →
      ‖(rootDeletedData w x hx).canonical (x : ℂ)‖⁻¹ ≤ Cd * Real.exp (η * x ^ 2) →
      ‖rootInterpolation w x hx z‖ ≤ Cn * Cd * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
    intro w x hx z hnum hden
    rw [rootInterpolation, norm_div, div_eq_mul_inv]
    apply (mul_le_mul hnum hden (by positivity) (by positivity)).trans_eq
    rw [mul_add, Real.exp_add]
    ring
  exact ⟨Cn * Cd, mul_pos hCn hCd, fun n z =>
    ⟨fun x hx => hcombine (u n) x hx z ((hn n z).1 x hx) ((hd n).1 x hx),
      fun L x hx => hcombine _ x hx z ((hn n z).2 L x hx) ((hd n).2 L x hx)⟩⟩

end
end InfiniteDyson
