module

public import InfiniteDyson.SquareSeparation
public import InfiniteDyson.CanonicalGrowth
public import Mathlib.MeasureTheory.Measure.Sub

/-! Initial estimates for Proposition 4.4 in Assiotis–Li,
arXiv:2609.26386v1. The uniform reciprocal-square tail is equation (4.5),
and the scalar inverse-factor identity is equation (4.7). -/

@[expose] public section

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology ENNReal

namespace InfiniteDyson

noncomputable section

theorem tailSquaresFrom_nonneg {b : ℝ} (v : ExtendedInitial b) (m : ℕ) :
    0 ≤ v.tailSquaresFrom m :=
  add_nonneg (tsum_nonneg (fun _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _))

/-- Ordered-index reciprocal-square tails decrease as the cutoff increases. -/
theorem antitone_tailSquaresFrom {b : ℝ} (v : ExtendedInitial b) : Antitone v.tailSquaresFrom := by
  intro m n hmn
  have hp : (∑ j ∈ range m, v.posTail.value j ^ 2) ≤ ∑ j ∈ range n, v.posTail.value j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun _ _ _ => sq_nonneg _)
  have hn : (∑ j ∈ range m, v.negTail.value j ^ 2) ≤ ∑ j ∈ range n, v.negTail.value j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun _ _ _ => sq_nonneg _)
  have hm := tailSquaresFrom_add_gamma2 v m
  have hn' := tailSquaresFrom_add_gamma2 v n
  unfold squareHead at hm hn'
  linarith

/-- Every individual square-summable reciprocal tail vanishes at infinity. -/
theorem tendsto_tailSquaresFrom_zero {b : ℝ} (v : ExtendedInitial b) :
    Tendsto v.tailSquaresFrom atTop (𝓝 0) := by
  have hh : Tendsto (squareHead v) atTop (𝓝 v.tailSquares) :=
    v.posTail.squareSummable.hasSum.tendsto_sum_nat.add
      v.negTail.squareSummable.hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun m => v.delta - squareHead v m) atTop
      (𝓝 (v.delta - v.tailSquares)) := tendsto_const_nhds.sub hh
  have heq : (fun m => v.delta - squareHead v m) =
      (fun m => v.tailSquaresFrom m + v.gamma2) :=
    funext fun m => (tailSquaresFrom_add_gamma2 v m).symm
  have htail := (hlim.congr' (Filter.Eventually.of_forall fun m => congrFun heq m)).sub_const v.gamma2
  simpa only [add_sub_cancel_right, ExtendedInitial.gamma2, sub_self] using htail

/-- Equation (4.5): convergence with zero Gaussian defect gives a uniformly small
tail for every approximant, including the finitely many initial exceptions. -/
theorem uniform_tailSquaresFrom_of_gamma2_zero {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, (u n).tailSquaresFrom m ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := h.eventually_tailSquaresFrom_add_gamma2_le hε
  have hlarge : ∀ᶠ n in atTop, (u n).tailSquaresFrom m₀ ≤ ε := by
    simpa only [hzero, hvzero, zero_add, add_zero] using hm₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  have hfinite : ∀ᶠ m in atTop, ∀ n ∈ range N, (u n).tailSquaresFrom m ≤ ε := by
    rw [Filter.eventually_all_finset]
    intro n _
    exact (tendsto_tailSquaresFrom_zero (u n)).eventually_le_const hε
  obtain ⟨M, hM, hm₀M⟩ := (hfinite.and (eventually_ge_atTop m₀)).exists
  refine ⟨M, fun m hm n => ?_⟩
  apply ((antitone_tailSquaresFrom (u n)) hm).trans
  by_cases hn : n < N
  · exact hM n (mem_range.mpr hn)
  · exact ((antitone_tailSquaresFrom (u n)) hm₀M).trans (hN n (Nat.le_of_not_gt hn))

/-- Equation (4.5) under the hypotheses of Lemma 4.2, without an extra no-defect premise. -/
theorem uniform_tailSquaresFrom_of_squareSeparation {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, (u n).tailSquaresFrom m ≤ ε :=
  uniform_tailSquaresFrom_of_gamma2_zero h (fun N => (hemb N).2.2)
    (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep) hε

/-- Scalar inverse-factor identity (4.7), with its exact signs and genus-one normalization. -/
theorem inverse_genusFactor_ratio (x y : ℂ) (hy : y ≠ 0) (hxy : x ^ 2 ≠ y ^ 2) :
    (genusFactor (x / y))⁻¹ =
      (1 + x ^ 2 / (y ^ 2 - x ^ 2)) * (1 + x / y) * Complex.exp (-x / y) := by
  have hden : y ^ 2 - x ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hsub : 1 - x / y ≠ 0 := by
    intro hh
    have hdiv : x / y = 1 := by linear_combination -hh
    have heq : x = y := (div_eq_one_iff_eq hy).mp hdiv
    exact hxy (congrArg (fun z : ℂ => z ^ 2) heq)
  have hdiff : y - x ≠ 0 := by
    intro hh
    have heq : y = x := sub_eq_zero.mp hh
    exact hxy (by rw [heq])
  unfold genusFactor
  rw [mul_inv_rev, ← Complex.exp_neg]
  have he : -x / y = -(x / y) := by ring
  rw [he]
  congr 1
  field_simp [hy, hden, hsub, hdiff]
  ring

/-- The subquadratic canonical bound is uniform in all approximants, rather than
only in sufficiently large indices, once all Gaussian defects vanish. -/
theorem uniform_norm_canonical_le_exp {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, ∀ z : ℂ, ‖(u n).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2)) ∧
      ∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hlarge, hlim⟩ := h.norm_canonical_le_exp hb (show 0 < 2 * η by positivity)
  have hlarge' : ∀ᶠ n in atTop, ∀ z : ℂ,
      ‖(u n).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
    simpa only [hvzero, zero_add, mul_div_cancel_left₀ η (by norm_num : (2 : ℝ) ≠ 0)] using hlarge
  have hlim' : ∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
    simpa only [hvzero, zero_add, mul_div_cancel_left₀ η (by norm_num : (2 : ℝ) ≠ 0)] using hlim
  have hsingle (n : ℕ) : ∃ Cn : ℝ, 0 < Cn ∧ ∀ z : ℂ,
      ‖(u n).canonical z‖ ≤ Cn * Real.exp (η * ‖z‖ ^ 2) := by
    have hc : ExtendedInitial.Converges (fun _ : ℕ => u n) (u n) :=
      ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
        fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
        Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), tendsto_const_nhds, tendsto_const_nhds⟩
    obtain ⟨Cn, hCn, _, hbound⟩ := hc.norm_canonical_le_exp hb (show 0 < 2 * η by positivity)
    refine ⟨Cn, hCn, ?_⟩
    simpa only [hzero n, zero_add, mul_div_cancel_left₀ η (by norm_num : (2 : ℝ) ≠ 0)] using hbound
  choose Cn hCn hboundn using hsingle
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge'
  let M := C + ∑ n ∈ range N, Cn n
  have hsum : 0 ≤ ∑ n ∈ range N, Cn n := sum_nonneg (fun n _ => (hCn n).le)
  have hCM : C ≤ M := by dsimp only [M]; linarith
  refine ⟨M, hC.trans_le hCM, ?_, fun z => (hlim' z).trans (by gcongr)⟩
  intro n z
  by_cases hn : N ≤ n
  · exact (hN n hn z).trans (by gcongr)
  · have hnN : n ∈ range N := mem_range.mpr (Nat.lt_of_not_ge hn)
    have hCnM : Cn n ≤ M := by
      have hsumCn : Cn n ≤ ∑ k ∈ range N, Cn k := single_le_sum (fun k _ => (hCn k).le) hnN
      dsimp only [M]
      linarith
    exact (hboundn n z).trans (by gcongr)

/-- Uniform subquadratic growth of the undeleted numerators in the setting of Proposition 4.4. -/
theorem uniform_norm_canonical_le_exp_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, ∀ z : ℂ, ‖(u n).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2)) ∧
      ∀ z : ℂ, ‖v.canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) :=
  uniform_norm_canonical_le_exp hb h (fun N => (hemb N).2.2)
    (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep) hη

/-- Uniform-convergence formulation of the reciprocal-square tail estimate (4.5). -/
theorem tendstoUniformly_tailSquaresFrom_zero {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0) :
    TendstoUniformly (fun m n => (u n).tailSquaresFrom m) (fun _ => (0 : ℝ)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := uniform_tailSquaresFrom_of_gamma2_zero h hzero hvzero (half_pos hε)
  filter_upwards [eventually_ge_atTop M] with m hm n
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (tailSquaresFrom_nonneg (u n) m)]
  exact (hM m hm n).trans_lt (half_lt_self hε)

/-- Uniform numerator bound for any family with bounded linear parameter, bounded
inner degree, zero Gaussian defect, and uniformly vanishing reciprocal tails.
This form applies to deletion and truncation once the subdata relation is supplied. -/
theorem uniform_norm_canonical_le_exp_of_uniform_tails {b : ℝ} (hb : 0 < b)
    (V : Set (ExtendedInitial b)) (G : ℝ) (D : ℕ)
    (hzero : ∀ w ∈ V, w.gamma2 = 0) (hgamma : ∀ w ∈ V, |w.gamma1| ≤ G)
    (hdegree : ∀ w ∈ V, w.posInner.degree + w.negInner.degree ≤ D)
    (htails : ∀ ε > 0, ∃ m : ℕ, ∀ w ∈ V, w.tailSquaresFrom m ≤ ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ V, ∀ z : ℂ, ‖w.canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨m, hm⟩ := htails η hη
  let C₀ := (1 + b) ^ D * (1 + b⁻¹) ^ (2 * m)
  let L := G + (D : ℝ) + (2 * m : ℕ) * (b⁻¹ + 1)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀ * Real.exp (L ^ 2 / (4 * (η / 2))), by positivity, ?_⟩
  intro w hw z
  have hhead : ‖w.canonicalHead m z‖ ≤ C₀ * Real.exp (L * ‖z‖) := by
    apply (w.norm_canonicalHead_le_linear_exp hb m (hgamma w hw) z).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + b) (hdegree w hw)) (by positivity)
    · apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hdeg : ((w.posInner.degree + w.negInner.degree : ℕ) : ℝ) ≤ D := by
        exact_mod_cast hdegree w hw
      dsimp only [L]
      linarith
    · exact (Real.exp_pos _).le
    · exact hC₀.le
  have htail : ‖w.canonicalTail m z‖ ≤ Real.exp (η / 2 * ‖z‖ ^ 2) := by
    apply (w.norm_canonicalTail_le_exp m z).trans
    apply Real.exp_le_exp.mpr
    rw [hzero w hw, add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith [hm w hw]) (sq_nonneg _)
  rw [w.canonical_eq_head_mul_tail m z, norm_mul]
  calc
    _ ≤ (C₀ * Real.exp (L * ‖z‖)) * Real.exp (η / 2 * ‖z‖ ^ 2) :=
      mul_le_mul hhead htail (norm_nonneg _) (by positivity)
    _ ≤ (C₀ * (Real.exp (L ^ 2 / (4 * (η / 2))) * Real.exp (η / 2 * ‖z‖ ^ 2))) *
        Real.exp (η / 2 * ‖z‖ ^ 2) := by
      gcongr
      exact exp_linear_le_const_mul_exp_sq (half_pos hη)
    _ = _ := by
      rw [show η * ‖z‖ ^ 2 = η / 2 * ‖z‖ ^ 2 + η / 2 * ‖z‖ ^ 2 by ring, Real.exp_add]
      ring

/-- Keeping roots with `|root| < L` means keeping reciprocal coordinates above `1/L`. -/
def ReciprocalTail.spatialTruncate {b : ℝ} (a : ReciprocalTail b) (L : ℝ) : ReciprocalTail b where
  value j := if L⁻¹ < a.value j then a.value j else 0
  nonneg j := by
    split_ifs
    · exact a.nonneg j
    · exact le_rfl
  ordered := by
    intro i j hij
    dsimp only
    split_ifs with hj hi hi
    · exact a.ordered hij
    · exact False.elim (hi ((a.ordered hij).trans_lt' hj))
    · exact a.nonneg i
    · exact le_rfl
  belowCutoff := by
    split_ifs
    · exact a.belowCutoff
    · exact (a.nonneg 0).trans_lt a.belowCutoff
  squareSummable := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ a.squareSummable
    intro j
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (a.value j)

@[simp] theorem ReciprocalTail.spatialTruncate_value {b : ℝ} (a : ReciprocalTail b) (L : ℝ) (j : ℕ) :
    (a.spatialTruncate L).value j = if L⁻¹ < a.value j then a.value j else 0 := rfl

theorem ReciprocalTail.spatialTruncate_le {b : ℝ} (a : ReciprocalTail b) (L : ℝ) (j : ℕ) :
    (a.spatialTruncate L).value j ≤ a.value j := by
  rw [spatialTruncate_value]
  split_ifs
  · exact le_rfl
  · exact a.nonneg j

/-- The spatial truncation is exactly restriction of the signed reciprocal-root measure. -/
theorem ReciprocalTail.countingMeasure_spatialTruncate {b : ℝ} (a : ReciprocalTail b)
    {L sign : ℝ} (hL : 0 < L) (hsign : |sign| = 1) :
    (a.spatialTruncate L).countingMeasure sign = (a.countingMeasure sign).restrict {x : ℝ | |x| < L} := by
  unfold countingMeasure
  rw [Measure.restrict_sum _ (isOpen_lt continuous_abs continuous_const).measurableSet]
  apply congrArg Measure.sum
  funext j
  by_cases hk : L⁻¹ < a.value j
  · have hp : 0 < a.value j := (inv_pos.mpr hL).trans hk
    have hm : sign * (a.value j)⁻¹ ∈ {x : ℝ | |x| < L} := by
      rw [Set.mem_ofPred_eq, a.abs_root hsign]
      exact (inv_lt_comm₀ hp hL).mpr hk
    simp only [spatialTruncate_value, ite_eq_left hk, ite_eq_left hp, restrict_dirac, ite_eq_left hm]
  · have hz : (a.spatialTruncate L).value j = 0 := by simp only [spatialTruncate_value, ite_eq_right hk]
    rw [hz]
    simp only [lt_self_iff_false, ite_false]
    by_cases hp : 0 < a.value j
    · have hm : sign * (a.value j)⁻¹ ∉ {x : ℝ | |x| < L} := by
        rw [Set.mem_ofPred_eq, a.abs_root hsign, inv_lt_comm₀ hp hL]
        exact hk
      simp only [ite_eq_left hp, restrict_dirac, ite_eq_right hm]
    · simp only [ite_eq_right hp, Measure.restrict_zero]

/-- Zero-defect root data for a spatial truncation; the finite inner core is retained. -/
def ExtendedInitial.spatialTruncate {b : ℝ} (v : ExtendedInitial b) (L : ℝ) : ExtendedInitial b where
  posTail := v.posTail.spatialTruncate L
  negTail := v.negTail.spatialTruncate L
  posInner := v.posInner
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := (∑' j, (v.posTail.spatialTruncate L).value j ^ 2) +
    (∑' j, (v.negTail.spatialTruncate L).value j ^ 2)
  squareBound := le_rfl

@[simp] theorem ExtendedInitial.spatialTruncate_gamma2 {b : ℝ} (v : ExtendedInitial b) (L : ℝ) :
    (v.spatialTruncate L).gamma2 = 0 := by
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares ExtendedInitial.spatialTruncate
  exact sub_self _

@[simp] theorem ExtendedInitial.spatialTruncate_gamma1 {b : ℝ} (v : ExtendedInitial b) (L : ℝ) :
    (v.spatialTruncate L).gamma1 = v.gamma1 := rfl

/-- Sufficient coordinate domination for the uniform numerator bound. Actual deletion
and truncation adapters additionally prove their precise root-measure correspondence. -/
structure CanonicalCoordinateMinorant {b : ℝ} (w v : ExtendedInitial b) : Prop where
  gamma2_zero : w.gamma2 = 0
  gamma1_eq : w.gamma1 = v.gamma1
  innerDegree_le : w.posInner.degree + w.negInner.degree ≤ v.posInner.degree + v.negInner.degree
  pos_le : ∀ j, w.posTail.value j ≤ v.posTail.value j
  neg_le : ∀ j, w.negTail.value j ≤ v.negTail.value j

theorem ExtendedInitial.spatialTruncate_minorant {b : ℝ} (v : ExtendedInitial b) (L : ℝ) :
    CanonicalCoordinateMinorant (v.spatialTruncate L) v :=
  ⟨v.spatialTruncate_gamma2 L, rfl, le_rfl,
    v.posTail.spatialTruncate_le L, v.negTail.spatialTruncate_le L⟩

theorem CanonicalCoordinateMinorant.tailSquaresFrom_le {b : ℝ} {w v : ExtendedInitial b}
    (h : CanonicalCoordinateMinorant w v) (m : ℕ) : w.tailSquaresFrom m ≤ v.tailSquaresFrom m := by
  unfold ExtendedInitial.tailSquaresFrom
  apply add_le_add
  · apply ((summable_nat_add_iff m).mpr w.posTail.squareSummable).tsum_le_tsum _
      ((summable_nat_add_iff m).mpr v.posTail.squareSummable)
    intro j
    exact pow_le_pow_left₀ (w.posTail.nonneg _) (h.pos_le _) 2
  · apply ((summable_nat_add_iff m).mpr w.negTail.squareSummable).tsum_le_tsum _
      ((summable_nat_add_iff m).mpr v.negTail.squareSummable)
    intro j
    exact pow_le_pow_left₀ (w.negTail.nonneg _) (h.neg_le _) 2

/-- The finite inner part of the encoded root measure. -/
def innerRootMeasure {b : ℝ} (v : ExtendedInitial b) : Measure ℝ :=
  (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
    (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) +
    (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j))

theorem rootMeasure_eq_inner_add_tail {b : ℝ} (v : ExtendedInitial b) :
    v.rootMeasure = innerRootMeasure v + v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by
  simp only [ExtendedInitial.rootMeasure, innerRootMeasure, ReciprocalTail.countingMeasure, one_mul, neg_one_mul]

/-- Spatial truncation outside the cutoff leaves the finite inner part untouched. -/
theorem innerRootMeasure_restrict {b L : ℝ} (v : ExtendedInitial b) (hb : 0 < b) (hbL : b < L) :
    (innerRootMeasure v).restrict {x : ℝ | |x| < L} = innerRootMeasure v := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hL : 0 < L := hb.trans hbL
  have hp (j : ℕ) : |v.posInner.value j| < L := (v.posInner.abs_value_lt_cutoff j).trans hbL
  have hn (j : ℕ) : |v.negInner.value j| < L := (v.negInner.abs_value_lt_cutoff j).trans hbL
  simp [innerRootMeasure, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply, hL, hp, hn]

/-- Checked bridge from the synthetic truncated tuple to the source spatial restriction. -/
theorem ExtendedInitial.rootMeasure_spatialTruncate {b L : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) (hbL : b < L) :
    (v.spatialTruncate L).rootMeasure = v.rootMeasure.restrict {x : ℝ | |x| < L} := by
  rw [rootMeasure_eq_inner_add_tail, rootMeasure_eq_inner_add_tail,
    Measure.restrict_add, Measure.restrict_add, innerRootMeasure_restrict v hb hbL]
  change innerRootMeasure v + (v.posTail.spatialTruncate L).countingMeasure 1 +
    (v.negTail.spatialTruncate L).countingMeasure (-1) = _
  rw [ReciprocalTail.countingMeasure_spatialTruncate _ (hb.trans hbL) (by norm_num : |(1 : ℝ)| = 1),
    ReciprocalTail.countingMeasure_spatialTruncate _ (hb.trans hbL) (by norm_num : |(-1 : ℝ)| = 1)]

/-- The truncated tuple is the exact zero-defect embedding at the prescribed linear parameter. -/
theorem ExtendedInitial.spatialTruncate_isEmbedding {b L : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) (hbL : b < L) :
    (v.spatialTruncate L).IsEmbedding (v.rootMeasure.restrict {x : ℝ | |x| < L}) v.gamma1 :=
  ⟨v.rootMeasure_spatialTruncate hb hbL, rfl, v.spatialTruncate_gamma2 L⟩

private theorem bounded_nonneg_sequence (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {C : ℝ} (hC : ∀ᶠ n in atTop, f n ≤ C) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, f n ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  let M := max C 0 + ∑ n ∈ range N, f n
  have hsum : 0 ≤ ∑ n ∈ range N, f n := sum_nonneg fun n _ => hf n
  refine ⟨M, by dsimp only [M]; positivity, fun n => ?_⟩
  by_cases hn : n < N
  · have hsmall : f n ≤ ∑ k ∈ range N, f k := single_le_sum (fun k _ => hf k) (mem_range.mpr hn)
    dsimp only [M]
    linarith [le_max_right C 0]
  · have hlarge := hN n (Nat.le_of_not_gt hn)
    dsimp only [M]
    linarith [le_max_left C 0]

/-- The finite head parameters are bounded across the entire convergent sequence. -/
theorem bounded_head_parameters_of_converges {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v) :
    ∃ G : ℝ, 0 ≤ G ∧ ∃ D : ℕ, ∀ n,
      |(u n).gamma1| ≤ G ∧ (u n).posInner.degree + (u n).negInner.degree ≤ D := by
  obtain ⟨G, hG, hgamma⟩ := bounded_nonneg_sequence (fun n => |(u n).gamma1|)
    (fun _ => abs_nonneg _) (h.2.2.2.2.2.1.abs.eventually_le_const (lt_add_one _))
  have hdegrees : ∀ᶠ n in atTop,
      (((u n).posInner.degree + (u n).negInner.degree : ℕ) : ℝ) ≤
        ((v.posInner.degree + v.negInner.degree : ℕ) : ℝ) := by
    filter_upwards [h.2.2.2.2.1] with n hn
    simp only [hn.1, hn.2, le_refl]
  obtain ⟨B, _, hB⟩ := bounded_nonneg_sequence
    (fun n => (((u n).posInner.degree + (u n).negInner.degree : ℕ) : ℝ))
    (fun _ => Nat.cast_nonneg _) hdegrees
  obtain ⟨D, hD⟩ := exists_nat_ge B
  refine ⟨G, hG, D, fun n => ⟨hgamma n, ?_⟩⟩
  exact_mod_cast (hB n).trans hD

/-- Uniform numerator control is stable under all coordinate minorants, so a
single constant also controls deleted and truncated data after their adapters. -/
theorem uniform_norm_canonical_minorant_le_exp {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ w : ExtendedInitial b,
      CanonicalCoordinateMinorant w (u n) → ∀ z : ℂ,
        ‖w.canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨G, _, D, hhead⟩ := bounded_head_parameters_of_converges h
  let V : Set (ExtendedInitial b) := {w | ∃ n, CanonicalCoordinateMinorant w (u n)}
  have ht : ∀ ε > 0, ∃ m : ℕ, ∀ w ∈ V, w.tailSquaresFrom m ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := uniform_tailSquaresFrom_of_gamma2_zero h hzero hvzero hε
    refine ⟨M, fun w hw => ?_⟩
    obtain ⟨n, hn⟩ := hw
    exact (hn.tailSquaresFrom_le M).trans (hM M le_rfl n)
  obtain ⟨C, hC, hbound⟩ := uniform_norm_canonical_le_exp_of_uniform_tails hb V G D
    (fun w hw => by obtain ⟨n, hn⟩ := hw; exact hn.gamma2_zero)
    (fun w hw => by obtain ⟨n, hn⟩ := hw; rw [hn.gamma1_eq]; exact (hhead n).1)
    (fun w hw => by obtain ⟨n, hn⟩ := hw; exact hn.innerDegree_le.trans (hhead n).2) ht hη
  exact ⟨C, hC, fun n w hw => hbound w ⟨n, hw⟩⟩

/-- Spatial truncation satisfies the exact root-measure bridge above and does not
increase the uniform subquadratic numerator bound. -/
theorem uniform_norm_spatialTruncate_le_exp {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ L : ℝ, ∀ z : ℂ,
      ‖((u n).spatialTruncate L).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_norm_canonical_minorant_le_exp hb h hzero hvzero hη
  exact ⟨C, hC, fun n L => hbound n _ ((u n).spatialTruncate_minorant L)⟩

/-- With the source's non-atomic cutoff choice, open and closed truncations agree. -/
theorem ExtendedInitial.rootMeasure_spatialTruncate_closed {b L : ℝ} (v : ExtendedInitial b)
    (hb : 0 < b) (hbL : b < L) (hplus : v.rootMeasure {L} = 0) (hminus : v.rootMeasure {-L} = 0) :
    (v.spatialTruncate L).rootMeasure = v.rootMeasure.restrict (Set.Icc (-L) L) := by
  rw [v.rootMeasure_spatialTruncate hb hbL]
  apply Measure.restrict_congr_set
  have hnull : v.rootMeasure {x : ℝ | |x| = L} = 0 := by
    apply measure_mono_null _ (measure_union_null hplus hminus)
    intro x hx
    change |x| = L at hx
    by_cases hx0 : 0 ≤ x
    · exact Or.inl (by simpa only [Set.mem_singleton_iff, abs_of_nonneg hx0] using hx)
    · apply Or.inr
      have hh : -x = L := by simpa only [Set.mem_ofPred_eq, abs_of_neg (lt_of_not_ge hx0)] using hx
      change x = -L
      linarith
  have hav : ∀ᵐ x ∂v.rootMeasure, |x| ≠ L := by
    simpa only [ae_iff, not_not] using hnull
  filter_upwards [hav] with x hx
  apply propext
  change (|x| < L) ↔ -L ≤ x ∧ x ≤ L
  rw [← abs_le]
  exact ⟨fun hh => hh.le, fun hh => lt_of_le_of_ne hh hx⟩

/-- The increasing enumeration of all natural indices except `k`. -/
def eraseNatIndex (k i : ℕ) : ℕ := if i < k then i else i + 1

theorem strictMono_eraseNatIndex (k : ℕ) : StrictMono (eraseNatIndex k) := by
  intro i j hij
  unfold eraseNatIndex
  split_ifs <;> omega

theorem le_eraseNatIndex (k i : ℕ) : i ≤ eraseNatIndex k i := by
  unfold eraseNatIndex
  split_ifs <;> omega

def eraseNatEquiv (k : ℕ) : ℕ ≃ ({i : ℕ | i ≠ k} : Set ℕ) where
  toFun i := ⟨eraseNatIndex k i, by
    change eraseNatIndex k i ≠ k
    unfold eraseNatIndex
    split_ifs <;> omega⟩
  invFun i := if i.val < k then i.val else i.val - 1
  left_inv i := by dsimp only [eraseNatIndex]; split_ifs <;> omega
  right_inv i := by
    apply Subtype.ext
    have hi : (i : ℕ) ≠ k := i.property
    dsimp only [eraseNatIndex]
    split_ifs <;> omega

/-- Delete one labelled reciprocal coordinate, preserving the sorted padded carrier. -/
def ReciprocalTail.erase {b : ℝ} (a : ReciprocalTail b) (k : ℕ) : ReciprocalTail b where
  value i := a.value (eraseNatIndex k i)
  nonneg i := a.nonneg (eraseNatIndex k i)
  ordered := fun _ _ hij => a.ordered ((strictMono_eraseNatIndex k).monotone hij)
  belowCutoff := (a.ordered (Nat.zero_le _)).trans_lt a.belowCutoff
  squareSummable := a.squareSummable.comp_injective (strictMono_eraseNatIndex k).injective

@[simp] theorem ReciprocalTail.erase_value {b : ℝ} (a : ReciprocalTail b) (k i : ℕ) :
    (a.erase k).value i = a.value (eraseNatIndex k i) := rfl

theorem ReciprocalTail.erase_le {b : ℝ} (a : ReciprocalTail b) (k i : ℕ) :
    (a.erase k).value i ≤ a.value i := a.ordered (le_eraseNatIndex k i)

/-- Exact root-measure deletion bridge, also valid for repeated roots. -/
theorem ReciprocalTail.countingMeasure_erase_add {b : ℝ} (a : ReciprocalTail b) (k : ℕ) (sign : ℝ) :
    (a.erase k).countingMeasure sign +
      (if 0 < a.value k then Measure.dirac (sign * (a.value k)⁻¹) else 0) = a.countingMeasure sign := by
  classical
  ext A hA
  simp only [countingMeasure, Measure.add_apply, Measure.sum_apply _ hA, erase_value]
  let f : ℕ → ℝ≥0∞ := fun i => (if 0 < a.value i then Measure.dirac (sign * (a.value i)⁻¹) else 0) A
  change (∑' i, f (eraseNatIndex k i)) + f k = ∑' i, f i
  have he : (∑' i, f (eraseNatIndex k i)) = ∑' i, if i = k then 0 else f i := by
    calc
      _ = ∑' i : ({i : ℕ | i ≠ k} : Set ℕ), f i := (eraseNatEquiv k).tsum_eq (fun i => f i)
      _ = _ := by
        rw [_root_.tsum_subtype]
        apply tsum_congr
        intro i
        by_cases hi : i = k <;> simp [hi]
  rw [he]
  apply (add_comm _ _).trans
  convert (ENNReal.tsum_eq_add_tsum_ite (f := f) k).symm using 1
  congr 1
  apply tsum_congr
  intro i
  by_cases hi : i = k <;> simp [hi]

/-- Delete one positive outer root while retaining zero defect and the linear parameter. -/
def ExtendedInitial.erasePosTail {b : ℝ} (v : ExtendedInitial b) (k : ℕ) : ExtendedInitial b where
  posTail := v.posTail.erase k
  negTail := v.negTail
  posInner := v.posInner
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := (∑' j, (v.posTail.erase k).value j ^ 2) + (∑' j, v.negTail.value j ^ 2)
  squareBound := le_rfl

/-- Delete one negative outer root with the same prescribed reciprocal parameter. -/
def ExtendedInitial.eraseNegTail {b : ℝ} (v : ExtendedInitial b) (k : ℕ) : ExtendedInitial b where
  posTail := v.posTail
  negTail := v.negTail.erase k
  posInner := v.posInner
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := (∑' j, v.posTail.value j ^ 2) + (∑' j, (v.negTail.erase k).value j ^ 2)
  squareBound := le_rfl

theorem ExtendedInitial.erasePosTail_minorant {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    CanonicalCoordinateMinorant (v.erasePosTail k) v := by
  refine ⟨?_, rfl, le_rfl, v.posTail.erase_le k, fun _ => le_rfl⟩
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares erasePosTail
  exact sub_self _

theorem ExtendedInitial.eraseNegTail_minorant {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    CanonicalCoordinateMinorant (v.eraseNegTail k) v := by
  refine ⟨?_, rfl, le_rfl, fun _ => le_rfl, v.negTail.erase_le k⟩
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares eraseNegTail
  exact sub_self _

theorem ExtendedInitial.rootMeasure_erasePosTail {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.posTail.value k) :
    (v.erasePosTail k).rootMeasure + Measure.dirac ((v.posTail.value k)⁻¹) = v.rootMeasure := by
  rw [rootMeasure_eq_inner_add_tail, rootMeasure_eq_inner_add_tail]
  change innerRootMeasure v + (v.posTail.erase k).countingMeasure 1 + v.negTail.countingMeasure (-1) +
    Measure.dirac ((v.posTail.value k)⁻¹) = _
  have he := v.posTail.countingMeasure_erase_add k 1
  simp only [ite_eq_left hk, one_mul] at he
  calc
    _ = innerRootMeasure v + ((v.posTail.erase k).countingMeasure 1 + Measure.dirac ((v.posTail.value k)⁻¹)) +
        v.negTail.countingMeasure (-1) := by ac_rfl
    _ = _ := by rw [he]

theorem ExtendedInitial.rootMeasure_eraseNegTail {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.negTail.value k) :
    (v.eraseNegTail k).rootMeasure + Measure.dirac (-(v.negTail.value k)⁻¹) = v.rootMeasure := by
  rw [rootMeasure_eq_inner_add_tail, rootMeasure_eq_inner_add_tail]
  change innerRootMeasure v + v.posTail.countingMeasure 1 + (v.negTail.erase k).countingMeasure (-1) +
    Measure.dirac (-(v.negTail.value k)⁻¹) = _
  have he := v.negTail.countingMeasure_erase_add k (-1)
  simp only [ite_eq_left hk, neg_one_mul] at he
  rw [add_assoc, he]

/-- Coordinate domination is transitive, including zero-defect normalization. -/
theorem CanonicalCoordinateMinorant.trans {b : ℝ} {w v u : ExtendedInitial b}
    (h : CanonicalCoordinateMinorant w v) (h' : CanonicalCoordinateMinorant v u) :
    CanonicalCoordinateMinorant w u :=
  ⟨h.gamma2_zero, h.gamma1_eq.trans h'.gamma1_eq, h.innerDegree_le.trans h'.innerDegree_le,
    fun i => (h.pos_le i).trans (h'.pos_le i), fun i => (h.neg_le i).trans (h'.neg_le i)⟩

/-- The synthetic outer-root deletion is the exact measure-theoretic deletion in (4.6). -/
theorem ExtendedInitial.erasePosTail_isEmbedding {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.posTail.value k) :
    (v.erasePosTail k).IsEmbedding
      (v.rootMeasure - Measure.dirac ((v.posTail.value k)⁻¹)) v.gamma1 := by
  refine ⟨?_, rfl, (v.erasePosTail_minorant k).gamma2_zero⟩
  rw [← v.rootMeasure_erasePosTail hk, Measure.add_sub_cancel]

theorem ExtendedInitial.eraseNegTail_isEmbedding {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.negTail.value k) :
    (v.eraseNegTail k).IsEmbedding
      (v.rootMeasure - Measure.dirac (-(v.negTail.value k)⁻¹)) v.gamma1 := by
  refine ⟨?_, rfl, (v.eraseNegTail_minorant k).gamma2_zero⟩
  rw [← v.rootMeasure_eraseNegTail hk, Measure.add_sub_cancel]

/-- Uniform numerator bound (4.6) for positive/negative outer-root deletions,
including outer-root deletions from every spatial truncation. -/
theorem uniform_norm_outer_deleted_numerators {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ k : ℕ, ∀ z : ℂ,
      ‖((u n).erasePosTail k).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) ∧
      ‖((u n).eraseNegTail k).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) ∧
      ∀ L : ℝ,
        ‖(((u n).spatialTruncate L).erasePosTail k).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) ∧
        ‖(((u n).spatialTruncate L).eraseNegTail k).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_norm_canonical_minorant_le_exp hb h hzero hvzero hη
  refine ⟨C, hC, fun n k z => ⟨hbound n _ ((u n).erasePosTail_minorant k) z,
    hbound n _ ((u n).eraseNegTail_minorant k) z, fun L => ⟨?_, ?_⟩⟩⟩
  · exact hbound n _ ((((u n).spatialTruncate L).erasePosTail_minorant k).trans
      ((u n).spatialTruncate_minorant L)) z
  · exact hbound n _ ((((u n).spatialTruncate L).eraseNegTail_minorant k).trans
      ((u n).spatialTruncate_minorant L)) z

private theorem measure_sum_eraseNatIndex_add (f : ℕ → Measure ℝ) (k : ℕ) :
    (Measure.sum fun i => f (eraseNatIndex k i)) + f k = Measure.sum f := by
  classical
  ext A hA
  simp only [Measure.add_apply, Measure.sum_apply _ hA]
  let g : ℕ → ℝ≥0∞ := fun i => f i A
  change (∑' i, g (eraseNatIndex k i)) + g k = ∑' i, g i
  have he : (∑' i, g (eraseNatIndex k i)) = ∑' i, if i = k then 0 else g i := by
    calc
      _ = ∑' i : ({i : ℕ | i ≠ k} : Set ℕ), g i := (eraseNatEquiv k).tsum_eq (fun i => g i)
      _ = _ := by
        rw [_root_.tsum_subtype]
        apply tsum_congr
        intro i
        by_cases hi : i = k <;> simp [hi]
  rw [he]
  apply (add_comm _ _).trans
  convert (ENNReal.tsum_eq_add_tsum_ite (f := g) k).symm using 1
  congr 1
  apply tsum_congr
  intro i
  by_cases hi : i = k <;> simp [hi]

/-- The finite nonzero inner roots written as a padded counting measure. -/
def InnerRoots.countingMeasure {b : ℝ} (a : InnerRoots b) (sign : ℝ) : Measure ℝ :=
  Measure.sum fun j => if 0 < a.value j then Measure.dirac (sign * a.value j) else 0

theorem InnerRoots.countingMeasure_eq_finsetSum {b : ℝ} (a : InnerRoots b) (sign : ℝ) :
    a.countingMeasure sign = ∑ j ∈ a.indices, Measure.dirac (sign * a.value j) := by
  classical
  ext A hA
  simp only [countingMeasure, Measure.sum_apply _ hA, Measure.finsetSum_apply]
  calc
    _ = ∑ j ∈ a.indices, (if 0 < a.value j then Measure.dirac (sign * a.value j) else 0) A := by
      apply tsum_eq_sum
      intro j hj
      have hnot : ¬ 0 < a.value j := by
        simpa only [indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hj
      simp [hnot]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hpos : 0 < a.value j := by
        simpa only [indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hj
      rw [ite_eq_left hpos]

/-- Delete one padded nonzero inner coordinate. -/
def InnerRoots.erase {b : ℝ} (a : InnerRoots b) (k : ℕ) : InnerRoots b where
  value i := a.value (eraseNatIndex k i)
  nonneg i := a.nonneg (eraseNatIndex k i)
  ordered := fun _ _ hij => a.ordered ((strictMono_eraseNatIndex k).monotone hij)
  belowCutoff := (a.ordered (Nat.zero_le _)).trans_lt a.belowCutoff
  finitelyMany := a.finitelyMany.preimage (f := eraseNatIndex k) (strictMono_eraseNatIndex k).injective.injOn
  zeroCount := a.zeroCount

@[simp] theorem InnerRoots.erase_value {b : ℝ} (a : InnerRoots b) (k i : ℕ) :
    (a.erase k).value i = a.value (eraseNatIndex k i) := rfl

theorem InnerRoots.erase_degree_le {b : ℝ} (a : InnerRoots b) (k : ℕ) :
    (a.erase k).degree ≤ a.degree := by
  classical
  let f : (a.erase k).indices → a.indices := fun i =>
    ⟨eraseNatIndex k i, by
      have hi : 0 < a.value (eraseNatIndex k i) := by
        simpa only [indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, erase_value] using i.property
      simpa only [indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact (strictMono_eraseNatIndex k).injective (congrArg Subtype.val hij)
  have hc : (a.erase k).indices.card ≤ a.indices.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  exact Nat.add_le_add_right hc a.zeroCount

theorem InnerRoots.countingMeasure_erase_add {b : ℝ} (a : InnerRoots b) (k : ℕ) (sign : ℝ) :
    (a.erase k).countingMeasure sign +
      (if 0 < a.value k then Measure.dirac (sign * a.value k) else 0) = a.countingMeasure sign := by
  classical
  unfold countingMeasure
  convert measure_sum_eraseNatIndex_add
    (fun i => if 0 < a.value i then Measure.dirac (sign * a.value i) else 0) k using 1
  congr 1

def ExtendedInitial.erasePosInner {b : ℝ} (v : ExtendedInitial b) (k : ℕ) : ExtendedInitial b where
  posTail := v.posTail
  negTail := v.negTail
  posInner := v.posInner.erase k
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := v.tailSquares
  squareBound := le_rfl

def ExtendedInitial.eraseNegInner {b : ℝ} (v : ExtendedInitial b) (k : ℕ) : ExtendedInitial b where
  posTail := v.posTail
  negTail := v.negTail
  posInner := v.posInner
  negInner := v.negInner.erase k
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := v.tailSquares
  squareBound := le_rfl

theorem ExtendedInitial.erasePosInner_minorant {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    CanonicalCoordinateMinorant (v.erasePosInner k) v := by
  refine ⟨?_, rfl, Nat.add_le_add_right (v.posInner.erase_degree_le k) _, fun _ => le_rfl, fun _ => le_rfl⟩
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares erasePosInner
  exact sub_self _

theorem ExtendedInitial.eraseNegInner_minorant {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    CanonicalCoordinateMinorant (v.eraseNegInner k) v := by
  refine ⟨?_, rfl, Nat.add_le_add_left (v.negInner.erase_degree_le k) _, fun _ => le_rfl, fun _ => le_rfl⟩
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares eraseNegInner
  exact sub_self _

private theorem rootMeasure_eq_allCounting {b : ℝ} (v : ExtendedInitial b) :
    v.rootMeasure = (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
      v.posInner.countingMeasure 1 + v.negInner.countingMeasure (-1) +
      v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by
  rw [InnerRoots.countingMeasure_eq_finsetSum, InnerRoots.countingMeasure_eq_finsetSum]
  simp only [ExtendedInitial.rootMeasure, ReciprocalTail.countingMeasure, one_mul, neg_one_mul]

theorem ExtendedInitial.rootMeasure_erasePosInner {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.posInner.value k) :
    (v.erasePosInner k).rootMeasure + Measure.dirac (v.posInner.value k) = v.rootMeasure := by
  rw [rootMeasure_eq_allCounting, rootMeasure_eq_allCounting]
  have he := v.posInner.countingMeasure_erase_add k 1
  simp only [ite_eq_left hk, one_mul] at he
  change _ + (v.posInner.erase k).countingMeasure 1 + _ + _ + _ + Measure.dirac (v.posInner.value k) = _
  calc
    _ = (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
        ((v.posInner.erase k).countingMeasure 1 + Measure.dirac (v.posInner.value k)) +
        v.negInner.countingMeasure (-1) + v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by ac_rfl
    _ = _ := by rw [he]

theorem ExtendedInitial.rootMeasure_eraseNegInner {b : ℝ} (v : ExtendedInitial b) {k : ℕ}
    (hk : 0 < v.negInner.value k) :
    (v.eraseNegInner k).rootMeasure + Measure.dirac (-v.negInner.value k) = v.rootMeasure := by
  rw [rootMeasure_eq_allCounting, rootMeasure_eq_allCounting]
  have he := v.negInner.countingMeasure_erase_add k (-1)
  simp only [ite_eq_left hk, neg_one_mul] at he
  change _ + _ + (v.negInner.erase k).countingMeasure (-1) + _ + _ + Measure.dirac (-v.negInner.value k) = _
  calc
    _ = (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
        v.posInner.countingMeasure 1 +
        ((v.negInner.erase k).countingMeasure (-1) + Measure.dirac (-v.negInner.value k)) +
        v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by ac_rfl
    _ = _ := by rw [he]

def InnerRoots.eraseZero {b : ℝ} (a : InnerRoots b) : InnerRoots b :=
  {a with zeroCount := a.zeroCount - 1}

def ExtendedInitial.eraseZero {b : ℝ} (v : ExtendedInitial b) : ExtendedInitial b where
  posTail := v.posTail
  negTail := v.negTail
  posInner := v.posInner.eraseZero
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := v.gamma1
  delta := v.tailSquares
  squareBound := le_rfl

theorem ExtendedInitial.eraseZero_minorant {b : ℝ} (v : ExtendedInitial b) :
    CanonicalCoordinateMinorant v.eraseZero v := by
  refine ⟨?_, rfl, ?_, fun _ => le_rfl, fun _ => le_rfl⟩
  · unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares eraseZero
    exact sub_self _
  · change (v.posInner.indices.card + (v.posInner.zeroCount - 1)) + v.negInner.degree ≤
      v.posInner.indices.card + v.posInner.zeroCount + v.negInner.degree
    omega

theorem ExtendedInitial.rootMeasure_eraseZero {b : ℝ} (v : ExtendedInitial b)
    (hk : 0 < v.posInner.zeroCount) :
    v.eraseZero.rootMeasure + Measure.dirac 0 = v.rootMeasure := by
  rw [rootMeasure_eq_allCounting, rootMeasure_eq_allCounting]
  have hnat : (v.posInner.zeroCount - 1 + v.negInner.zeroCount) + 1 =
      v.posInner.zeroCount + v.negInner.zeroCount := by omega
  have hc : (↑(v.posInner.zeroCount - 1 + v.negInner.zeroCount) : ℝ≥0∞) + 1 =
      ↑(v.posInner.zeroCount + v.negInner.zeroCount) := by exact_mod_cast hnat
  change (↑(v.posInner.zeroCount - 1 + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
    v.posInner.countingMeasure 1 + v.negInner.countingMeasure (-1) +
    v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) + Measure.dirac 0 = _
  calc
    _ = ((↑(v.posInner.zeroCount - 1 + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 + Measure.dirac 0) +
        v.posInner.countingMeasure 1 + v.negInner.countingMeasure (-1) +
        v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by ac_rfl
    _ = (((↑(v.posInner.zeroCount - 1 + v.negInner.zeroCount) : ℝ≥0∞) + 1) • Measure.dirac 0) +
        v.posInner.countingMeasure 1 + v.negInner.countingMeasure (-1) +
        v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by rw [add_smul, one_smul]
    _ = _ := by rw [hc]

 
inductive RootDeletion where
  | zero
  | posInner (index : ℕ)
  | negInner (index : ℕ)
  | posTail (index : ℕ)
  | negTail (index : ℕ)

def RootDeletion.point {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) : ℝ :=
  match d with
  | .zero => 0
  | .posInner k => v.posInner.value k
  | .negInner k => -v.negInner.value k
  | .posTail k => (v.posTail.value k)⁻¹
  | .negTail k => -(v.negTail.value k)⁻¹

def RootDeletion.Valid {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) : Prop :=
  match d with
  | .zero => 0 < v.posInner.zeroCount
  | .posInner k => 0 < v.posInner.value k
  | .negInner k => 0 < v.negInner.value k
  | .posTail k => 0 < v.posTail.value k
  | .negTail k => 0 < v.negTail.value k

def RootDeletion.data {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) : ExtendedInitial b :=
  match d with
  | .zero => v.eraseZero
  | .posInner k => v.erasePosInner k
  | .negInner k => v.eraseNegInner k
  | .posTail k => v.erasePosTail k
  | .negTail k => v.eraseNegTail k

theorem RootDeletion.minorant {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) :
    CanonicalCoordinateMinorant (d.data v) v := by
  cases d
  · exact v.eraseZero_minorant
  · exact v.erasePosInner_minorant _
  · exact v.eraseNegInner_minorant _
  · exact v.erasePosTail_minorant _
  · exact v.eraseNegTail_minorant _

/-- Every valid synthetic deletion equals removal of exactly one root atom. -/
theorem RootDeletion.rootMeasure_add {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b)
    (hd : d.Valid v) : (d.data v).rootMeasure + Measure.dirac (d.point v) = v.rootMeasure := by
  cases d
  · exact v.rootMeasure_eraseZero hd
  · exact v.rootMeasure_erasePosInner hd
  · exact v.rootMeasure_eraseNegInner hd
  · exact v.rootMeasure_erasePosTail hd
  · exact v.rootMeasure_eraseNegTail hd

theorem RootDeletion.isEmbedding {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b)
    (hd : d.Valid v) :
    (d.data v).IsEmbedding (v.rootMeasure - Measure.dirac (d.point v)) v.gamma1 := by
  refine ⟨?_, (d.minorant v).gamma1_eq, (d.minorant v).gamma2_zero⟩
  rw [← d.rootMeasure_add v hd, Measure.add_sub_cancel]

/-- Every atom of the encoded configuration has a valid finite-index deletion label. -/
theorem exists_validRootDeletion_of_atom {b : ℝ} (v : ExtendedInitial b) (x : ℝ)
    (hx : 0 < v.rootMeasure {x}) : ∃ d : RootDeletion, d.Valid v ∧ d.point v = x := by
  classical
  by_contra hnone
  have hn (d : RootDeletion) (hd : d.Valid v) : d.point v ≠ x :=
    fun he => hnone ⟨d, hd, he⟩
  have hz : ((↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0) {x} = 0 := by
    by_cases hx0 : x = 0
    · subst x
      have hp : v.posInner.zeroCount = 0 := by
        by_contra hp
        exact hn .zero (Nat.pos_of_ne_zero hp) rfl
      simp only [hp, v.zeroConvention, zero_add, Nat.cast_zero, zero_smul, Measure.coe_zero, Pi.zero_apply]
    · simp [Measure.smul_apply, Ne.symm hx0]
  have hp : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjpos : 0 < v.posInner.value j := by
      simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hj
    have hne : v.posInner.value j ≠ x := hn (.posInner j) hjpos
    simp [hne]
  have hm : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hjpos : 0 < v.negInner.value j := by
      simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hj
    have hne : -v.negInner.value j ≠ x := hn (.negInner j) hjpos
    simp [hne]
  have hpt : v.posTail.countingMeasure 1 {x} = 0 := by
    rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.posTail.value j
    · have hne : (v.posTail.value j)⁻¹ ≠ x := hn (.posTail j) hj
      simp [hj, hne]
    · simp [hj]
  have hnt : v.negTail.countingMeasure (-1) {x} = 0 := by
    rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.negTail.value j
    · have hne : -(v.negTail.value j)⁻¹ ≠ x := hn (.negTail j) hj
      simp [hj, hne]
    · simp [hj]
  have hrootzero : v.rootMeasure {x} = 0 := by
    simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hpt hnt
    unfold ExtendedInitial.rootMeasure
    simp only [Measure.add_apply, hz, hp, hm, hpt, hnt, zero_add]
  rw [hrootzero] at hx
  exact lt_irrefl _ hx

/-- The source datum `f_r(ξ \ {x})`, constructed by deleting an actual labelled root.
The following bridge identifies its mass, linear parameter and Gaussian defect exactly. -/
def rootDeletedData {b : ℝ} (v : ExtendedInitial b) (x : ℝ) (hx : 0 < v.rootMeasure {x}) : ExtendedInitial b :=
  (Classical.choose (exists_validRootDeletion_of_atom v x hx)).data v

theorem rootDeletedData_minorant {b : ℝ} (v : ExtendedInitial b) (x : ℝ) (hx : 0 < v.rootMeasure {x}) :
    CanonicalCoordinateMinorant (rootDeletedData v x hx) v :=
  (Classical.choose (exists_validRootDeletion_of_atom v x hx)).minorant v

/-- Exact bridge to deleting one atom from the source configuration, including at zero. -/
theorem rootDeletedData_isEmbedding {b : ℝ} (v : ExtendedInitial b) (x : ℝ) (hx : 0 < v.rootMeasure {x}) :
    (rootDeletedData v x hx).IsEmbedding (v.rootMeasure - Measure.dirac x) v.gamma1 := by
  have hd := Classical.choose_spec (exists_validRootDeletion_of_atom v x hx)
  have he := (Classical.choose (exists_validRootDeletion_of_atom v x hx)).isEmbedding v hd.1
  simpa only [hd.2, rootDeletedData] using he

/-- Equation (4.6) for all labelled root deletions in the approximants and their
spatial truncations, with one constant independent of the removed root and cutoff. -/
theorem uniform_norm_rootDeletedData_le_exp {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ z : ℂ,
      (∀ x : ℝ, ∀ hx : 0 < (u n).rootMeasure {x},
        ‖(rootDeletedData (u n) x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2)) ∧
      ∀ L x : ℝ, ∀ hx : 0 < ((u n).spatialTruncate L).rootMeasure {x},
        ‖(rootDeletedData ((u n).spatialTruncate L) x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_norm_canonical_minorant_le_exp hb h hzero hvzero hη
  refine ⟨C, hC, fun n z => ⟨fun x hx => hbound n _ (rootDeletedData_minorant (u n) x hx) z, ?_⟩⟩
  intro L x hx
  exact hbound n _ ((rootDeletedData_minorant ((u n).spatialTruncate L) x hx).trans
    ((u n).spatialTruncate_minorant L)) z

/-- The numerator bound (4.6) for all four source families: approximants,
the limit, and every spatial truncation of either, after deleting any root. -/
theorem uniform_deleted_numerator_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ExtendedInitial b, (w = v ∨ ∃ n : ℕ, w = u n) → ∀ z : ℂ,
      (∀ x : ℝ, ∀ hx : 0 < w.rootMeasure {x},
        ‖(rootDeletedData w x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2)) ∧
      ∀ L x : ℝ, ∀ hx : 0 < (w.spatialTruncate L).rootMeasure {x},
        ‖(rootDeletedData (w.spatialTruncate L) x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) := by
  obtain ⟨Cu, hCu, hu⟩ := uniform_norm_rootDeletedData_le_exp hb h hzero hvzero hη
  have hc : ExtendedInitial.Converges (fun _ : ℕ => v) v :=
    ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
      Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨Cv, hCv, hv⟩ := uniform_norm_rootDeletedData_le_exp hb hc (fun _ => hvzero) hvzero hη
  refine ⟨Cu + Cv, add_pos hCu hCv, fun w hw z => ?_⟩
  rcases hw with rfl | ⟨n, rfl⟩
  · refine ⟨fun x hx => ((hv 0 z).1 x hx).trans ?_, fun L x hx => ((hv 0 z).2 L x hx).trans ?_⟩ <;>
      gcongr <;> linarith
  · refine ⟨fun x hx => ((hu n z).1 x hx).trans ?_, fun L x hx => ((hu n z).2 L x hx).trans ?_⟩ <;>
      gcongr <;> linarith

/-- Proposition 4.4's numerator estimate under its original square-separation inputs;
Lemma 4.2 supplies the zero-defect premise, so none is added to the source hypotheses. -/
theorem uniform_deleted_numerator_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξN : ℕ → Configuration} {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ N, (u N).IsEmbedding (ξN N).mass (r N))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ExtendedInitial b, (w = v ∨ ∃ n : ℕ, w = u n) → ∀ z : ℂ,
      (∀ x : ℝ, ∀ hx : 0 < w.rootMeasure {x},
        ‖(rootDeletedData w x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2)) ∧
      ∀ L x : ℝ, ∀ hx : 0 < (w.spatialTruncate L).rootMeasure {x},
        ‖(rootDeletedData (w.spatialTruncate L) x hx).canonical z‖ ≤ C * Real.exp (η * ‖z‖ ^ 2) :=
  uniform_deleted_numerator_bound hb h (fun N => (hemb N).2.2)
    (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep) hη

/-- The inverse-factor identity gives the scalar exponential estimate used in (4.10). -/
theorem inverse_genusFactor_ratio_norm_le (x y : ℂ) (hy : y ≠ 0) (hxy : x ^ 2 ≠ y ^ 2) :
    ‖genusFactor (x / y)‖⁻¹ ≤
      Real.exp ‖x ^ 2 / (y ^ 2 - x ^ 2)‖ * ‖genusFactor (-x / y)‖ := by
  rw [← norm_inv, inverse_genusFactor_ratio x y hy hxy]
  have he : (1 + x / y) * Complex.exp (-x / y) = genusFactor (-x / y) := by
    unfold genusFactor
    have hh : -x / y = -(x / y) := by ring
    rw [hh]
    ring
  rw [mul_assoc, he, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 1 + ‖x ^ 2 / (y ^ 2 - x ^ 2)‖ := by
      simpa only [norm_one] using norm_add_le (1 : ℂ) (x ^ 2 / (y ^ 2 - x ^ 2))
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ‖x ^ 2 / (y ^ 2 - x ^ 2)‖

theorem inverse_genusFactor_real_norm_le (x y : ℝ) (hy : y ≠ 0) (hxy : x ^ 2 ≠ y ^ 2) :
    ‖genusFactor ((x : ℂ) / (y : ℂ))‖⁻¹ ≤
      Real.exp (x ^ 2 * |y ^ 2 - x ^ 2|⁻¹) * ‖genusFactor (-(x : ℂ) / (y : ℂ))‖ := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hxyc : (x : ℂ) ^ 2 ≠ (y : ℂ) ^ 2 := by exact_mod_cast hxy
  have hn : ‖(x : ℂ) ^ 2 / ((y : ℂ) ^ 2 - (x : ℂ) ^ 2)‖ = x ^ 2 * |y ^ 2 - x ^ 2|⁻¹ := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have he : (y : ℂ) ^ 2 - (x : ℂ) ^ 2 = ((y ^ 2 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  simpa only [hn] using inverse_genusFactor_ratio_norm_le (x : ℂ) (y : ℂ) hyc hxyc

/-- Finite-product form of the outer denominator estimate leading to (4.10).
The two exceptional roots `±x` are explicitly excluded, exactly as in the source. -/
theorem inverse_genusFactor_finset_bound {ι : Type*} (I : Finset ι) (x : ℝ) (y : ι → ℝ)
    (hy : ∀ i ∈ I, y i ≠ 0) (hxy : ∀ i ∈ I, x ^ 2 ≠ (y i) ^ 2) :
    (∏ i ∈ I, ‖genusFactor ((x : ℂ) / (y i : ℂ))‖⁻¹) ≤
      Real.exp (x ^ 2 * ∑ i ∈ I, |(y i) ^ 2 - x ^ 2|⁻¹) *
        ∏ i ∈ I, ‖genusFactor (-(x : ℂ) / (y i : ℂ))‖ := by
  calc
    _ ≤ ∏ i ∈ I, (Real.exp (x ^ 2 * |(y i) ^ 2 - x ^ 2|⁻¹) *
        ‖genusFactor (-(x : ℂ) / (y i : ℂ))‖) := by
      apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
      intro i hi
      exact inverse_genusFactor_real_norm_le x (y i) (hy i hi) (hxy i hi)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

end
end InfiniteDyson
