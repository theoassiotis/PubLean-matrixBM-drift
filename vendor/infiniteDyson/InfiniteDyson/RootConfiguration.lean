module

public import InfiniteDyson.Configuration
public import InfiniteDyson.CanonicalProducts
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The configuration determined by the root data in Assiotis–Li,
arXiv:2609.26386v1, Definitions 2.11–2.14 and 2.18 (2.10)–(2.11).
The definitions of the parameter space, configuration and root measure are unchanged.
-/

@[expose] public section

open Filter MeasureTheory Finset Set
open scoped BigOperators ENNReal NNReal Topology Classical

namespace InfiniteDyson

noncomputable section

/-- The signed counting measure of the nonzero reciprocal coordinates. -/
def ReciprocalTail.countingMeasure {b : ℝ} (a : ReciprocalTail b) (sign : ℝ) : Measure ℝ :=
  Measure.sum (fun j => if 0 < a.value j then Measure.dirac (sign * (a.value j)⁻¹) else 0)

/-- Positive reciprocal roots lie strictly outside the cutoff. -/
theorem ReciprocalTail.cutoff_lt_inv {b : ℝ} (a : ReciprocalTail b)
    (hb : 0 < b) {j : ℕ} (hj : 0 < a.value j) : b < (a.value j)⁻¹ := by
  exact (lt_inv_comm₀ hb hj).mpr ((a.ordered (Nat.zero_le j)).trans_lt a.belowCutoff)

/-- Signed reciprocal roots have the required absolute value. -/
theorem ReciprocalTail.abs_root {b : ℝ} (a : ReciprocalTail b) {sign : ℝ}
    (hs : |sign| = 1) (j : ℕ) : |sign * (a.value j)⁻¹| = (a.value j)⁻¹ := by
  rw [abs_mul, hs, one_mul, abs_of_nonneg (inv_nonneg.mpr (a.nonneg j))]

/-- Only finitely many reciprocal roots can meet a bounded set. -/
theorem ReciprocalTail.eventually_root_notMem_of_isBounded {b : ℝ}
    (a : ReciprocalTail b) {sign : ℝ} (hs : |sign| = 1)
    {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∀ᶠ j in atTop, 0 < a.value j → sign * (a.value j)⁻¹ ∉ A := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : ℝ)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hbound : ∀ x ∈ A, |x| ≤ R := by
    intro x hx
    have hx' : |x| ≤ r := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr hx
    exact hx'.trans (le_max_left _ _)
  have he : 0 < (R + 1)⁻¹ := inv_pos.mpr (by positivity)
  filter_upwards [(tendsto_abs_of_summable_sq a.squareSummable).eventually_lt_const he]
    with j hj hjpos hmem
  have hsmall : a.value j < (R + 1)⁻¹ := by simpa only [abs_of_nonneg (a.nonneg j)] using hj
  have hlarge : R + 1 < (a.value j)⁻¹ :=
    (lt_inv_comm₀ (by positivity : 0 < R + 1) hjpos).mpr hsmall
  have hbounded := hbound _ hmem
  rw [a.abs_root hs j] at hbounded
  linarith

private theorem counting_sum_apply {ι : Type*} (I : Finset ι) (x : ι → ℝ) (A : Set ℝ) :
    (∑ j ∈ I, Measure.dirac (x j)) A = (I.filter (fun j => x j ∈ A)).card := by
  classical
  simp only [Measure.finsetSum_apply, Measure.dirac_apply, indicator_apply, Pi.one_apply]
  exact Finset.sum_boole _ _

/-- The reciprocal counting measure is natural-valued on every bounded set. -/
theorem ReciprocalTail.countingMeasure_nat_of_isBounded {b : ℝ}
    (a : ReciprocalTail b) {sign : ℝ} (hs : |sign| = 1)
    {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∃ n : ℕ, a.countingMeasure sign A = n := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (a.eventually_root_notMem_of_isBounded hs hA)
  let f (j : ℕ) : Measure ℝ := if 0 < a.value j then Measure.dirac (sign * (a.value j)⁻¹) else 0
  have hzero : ∀ j ∉ range N, f j A = 0 := by
    intro j hj
    have hNj : N ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
    by_cases hpos : 0 < a.value j
    · simp [f, hpos, Measure.dirac_apply, hN j hNj hpos]
    · simp [f, hpos]
  refine ⟨((range N).filter (fun j => 0 < a.value j ∧ sign * (a.value j)⁻¹ ∈ A)).card, ?_⟩
  rw [countingMeasure, Measure.sum_apply_of_countable, tsum_eq_sum hzero]
  convert (Finset.sum_boole (fun j => 0 < a.value j ∧ sign * (a.value j)⁻¹ ∈ A) (range N)) using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : 0 < a.value j <;> simp [f, hp, Measure.dirac_apply, indicator_apply]

 
theorem ExtendedInitial.rootMeasure_nat_of_isBounded {b : ℝ}
    (v : ExtendedInitial b) {A : Set ℝ} (hA : Bornology.IsBounded A) :
    ∃ n : ℕ, v.rootMeasure A = n := by
  classical
  obtain ⟨p, hp⟩ := v.posTail.countingMeasure_nat_of_isBounded (sign := 1) (by norm_num) hA
  obtain ⟨n, hn⟩ := v.negTail.countingMeasure_nat_of_isBounded (sign := -1) (by norm_num) hA
  have hP : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) A = p := by
    simpa only [ReciprocalTail.countingMeasure, one_mul] using hp
  have hN : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) A = n := by
    simpa only [ReciprocalTail.countingMeasure, neg_one_mul] using hn
  refine ⟨(if 0 ∈ A then v.posInner.zeroCount + v.negInner.zeroCount else 0) +
    (v.posInner.indices.filter (fun j => v.posInner.value j ∈ A)).card +
    (v.negInner.indices.filter (fun j => -v.negInner.value j ∈ A)).card + p + n, ?_⟩
  unfold rootMeasure
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hP, hN, counting_sum_apply]
  by_cases h0 : (0 : ℝ) ∈ A <;> simp [Measure.dirac_apply, h0, Nat.cast_add]

/-- The root measure is finite on compact sets. -/
theorem ExtendedInitial.rootMeasure_isFiniteMeasureOnCompacts {b : ℝ} (v : ExtendedInitial b) :
    IsFiniteMeasureOnCompacts v.rootMeasure := by
  constructor
  intro K hK
  obtain ⟨n, hn⟩ := v.rootMeasure_nat_of_isBounded hK.isBounded
  rw [hn]
  exact ENNReal.natCast_lt_top n

 
def ExtendedInitial.rootConfiguration {b : ℝ} (v : ExtendedInitial b) : Configuration where
  mass := v.rootMeasure
  locallyFinite := by
    let := v.rootMeasure_isFiniteMeasureOnCompacts
    infer_instance
  integerOnCompacts := by
    intro A _ hA
    exact v.rootMeasure_nat_of_isBounded (hA.isBounded.subset subset_closure)

@[simp] theorem ExtendedInitial.rootConfiguration_mass {b : ℝ} (v : ExtendedInitial b) :
    v.rootConfiguration.mass = v.rootMeasure := rfl

/-- All finite inner roots are strictly inside the cutoff. -/
theorem InnerRoots.abs_value_lt_cutoff {b : ℝ} (a : InnerRoots b) (j : ℕ) :
    |a.value j| < b := by
  rw [abs_of_nonneg (a.nonneg j)]
  exact (a.ordered (Nat.zero_le _)).trans_lt a.belowCutoff

/-- No reciprocal root lies at either cutoff point. -/
theorem ReciprocalTail.countingMeasure_singleton_eq_zero_at_cutoff {b : ℝ}
    (a : ReciprocalTail b) (hb : 0 < b) {sign x : ℝ} (hs : |sign| = 1) (hx : |x| = b) :
    a.countingMeasure sign {x} = 0 := by
  unfold countingMeasure
  rw [Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  by_cases hp : 0 < a.value j
  · have hroot : sign * (a.value j)⁻¹ ≠ x := by
      intro heq
      have hc := a.cutoff_lt_inv hb hp
      have hnorm := a.abs_root hs j
      rw [heq, hx] at hnorm
      linarith
    simp [hp, hroot]
  · simp [hp]

/-- The root measure has no atom at a point of absolute value b. -/
theorem ExtendedInitial.rootMeasure_singleton_eq_zero_at_cutoff {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) {x : ℝ} (hx : |x| = b) :
    v.rootMeasure {x} = 0 := by
  have hx0 : x ≠ 0 := by intro heq; simp only [heq, abs_zero] at hx; linarith
  have hP : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hne : v.posInner.value j ≠ x := by
      intro heq
      have h := v.posInner.abs_value_lt_cutoff j
      rw [heq, hx] at h
      exact lt_irrefl _ h
    simp [hne]
  have hN : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hne : -v.negInner.value j ≠ x := by
      intro heq
      have h := v.negInner.abs_value_lt_cutoff j
      have hh : |v.negInner.value j| = b := by rw [← abs_neg, heq, hx]
      rw [hh] at h
      exact lt_irrefl _ h
    simp [hne]
  have hp := v.posTail.countingMeasure_singleton_eq_zero_at_cutoff hb (sign := 1) (by norm_num) hx
  have hn := v.negTail.countingMeasure_singleton_eq_zero_at_cutoff hb (sign := -1) (by norm_num) hx
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hp hn
  unfold rootMeasure
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hP, hN, hp, hn]
  simp [Ne.symm hx0]

/-- The cutoff condition in Definition 2.18 holds for the encoded configuration. -/
theorem ExtendedInitial.rootConfiguration_cutoff {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) :
    v.rootConfiguration.Cutoff b := by
  exact ⟨hb, v.rootMeasure_singleton_eq_zero_at_cutoff hb (abs_of_pos hb),
    v.rootMeasure_singleton_eq_zero_at_cutoff hb (by rw [abs_neg, abs_of_pos hb])⟩

/-- The square-tail integrand extended by zero across the cutoff. -/
def squareTailWeight (b x : ℝ) : ℝ≥0∞ :=
  {y : ℝ | b < |y|}.indicator (fun y => ENNReal.ofReal (y ^ 2)⁻¹) x

theorem squareTail_eq_lintegral_weight (ξ : Configuration) (b : ℝ) :
    squareTail ξ b = ∫⁻ x, squareTailWeight b x ∂ξ.mass := by
  unfold squareTail squareTailWeight
  rw [lintegral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]

theorem squareTailWeight_eq_zero_of_abs_le {b x : ℝ} (hx : |x| ≤ b) :
    squareTailWeight b x = 0 := by
  unfold squareTailWeight
  rw [indicator_of_notMem (show x ∉ {y : ℝ | b < |y|} from not_lt.mpr hx)]

/-- One signed reciprocal root contributes exactly its squared coordinate. -/
theorem ReciprocalTail.squareTailWeight_root {b : ℝ} (a : ReciprocalTail b)
    (hb : 0 < b) {sign : ℝ} (hs : |sign| = 1) {j : ℕ} (hj : 0 < a.value j) :
    squareTailWeight b (sign * (a.value j)⁻¹) = ENNReal.ofReal (a.value j ^ 2) := by
  have hmem : sign * (a.value j)⁻¹ ∈ {x : ℝ | b < |x|} := by
    rw [Set.mem_ofPred_eq, a.abs_root hs]
    exact a.cutoff_lt_inv hb hj
  have hsign : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  unfold squareTailWeight
  rw [indicator_of_mem hmem, mul_pow, hsign, one_mul, inv_pow]
  rw [inv_inv]

/-- Exact square-tail integral of one signed reciprocal counting measure. -/
theorem ReciprocalTail.lintegral_squareTailWeight_countingMeasure {b : ℝ}
    (a : ReciprocalTail b) (hb : 0 < b) {sign : ℝ} (hs : |sign| = 1) :
    ∫⁻ x, squareTailWeight b x ∂a.countingMeasure sign =
      ENNReal.ofReal (∑' j, a.value j ^ 2) := by
  unfold countingMeasure
  rw [lintegral_sum_measure, ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) a.squareSummable]
  apply tsum_congr
  intro j
  by_cases hp : 0 < a.value j
  · simp only [ite_eq_left hp, lintegral_dirac]
    exact a.squareTailWeight_root hb hs hp
  · have hz : a.value j = 0 := le_antisymm (le_of_not_gt hp) (a.nonneg j)
    simp [hz]

 
theorem ExtendedInitial.squareTail_rootConfiguration {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) :
    squareTail v.rootConfiguration b = ENNReal.ofReal v.tailSquares := by
  rw [squareTail_eq_lintegral_weight, rootConfiguration_mass]
  have h0 : squareTailWeight b 0 = 0 := squareTailWeight_eq_zero_of_abs_le (by simpa using hb.le)
  have hp : (∑ j ∈ v.posInner.indices, squareTailWeight b (v.posInner.value j)) = 0 := by
    apply Finset.sum_eq_zero
    exact fun j _ => squareTailWeight_eq_zero_of_abs_le (v.posInner.abs_value_lt_cutoff j).le
  have hn : (∑ j ∈ v.negInner.indices, squareTailWeight b (-v.negInner.value j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply squareTailWeight_eq_zero_of_abs_le
    rw [abs_neg]
    exact (v.negInner.abs_value_lt_cutoff j).le
  have hP := v.posTail.lintegral_squareTailWeight_countingMeasure hb (sign := 1) (by norm_num)
  have hN := v.negTail.lintegral_squareTailWeight_countingMeasure hb (sign := -1) (by norm_num)
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hP hN
  unfold rootMeasure
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, h0, smul_zero, hp, hn, zero_add, hP, hN]
  exact (ENNReal.ofReal_add (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).symm

/-- In particular the root configuration lies in the square-tail class of Definition 2.18. -/
theorem ExtendedInitial.squareTail_rootConfiguration_lt_top {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) : squareTail v.rootConfiguration b < ⊤ := by
  rw [v.squareTail_rootConfiguration hb]
  exact ENNReal.ofReal_lt_top

/-- Eventually-zero coordinates make the reciprocal counting measure a finite sum. -/
theorem ReciprocalTail.countingMeasure_eq_finsetSum_of_eventually_zero {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hz : ∀ᶠ j in atTop, a.value j = 0) :
    ∃ N : ℕ, a.countingMeasure sign = ∑ j ∈ range N,
      if 0 < a.value j then Measure.dirac (sign * (a.value j)⁻¹) else 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  refine ⟨N, ?_⟩
  ext A hA
  rw [countingMeasure, Measure.sum_apply_of_countable, Measure.finsetSum_apply]
  apply tsum_eq_sum
  intro j hj
  have hNj : N ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
  simp [hN j hNj]

/-- Finite-tail root data give a finite reciprocal counting measure. -/
theorem ReciprocalTail.countingMeasure_isFiniteMeasure_of_eventually_zero {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hz : ∀ᶠ j in atTop, a.value j = 0) :
    IsFiniteMeasure (a.countingMeasure sign) := by
  obtain ⟨N, hN⟩ := a.countingMeasure_eq_finsetSum_of_eventually_zero sign hz
  constructor
  rw [hN, Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  split_ifs <;> simp


/-- The root configuration has finite total mass when both tails are eventually zero. -/
theorem ExtendedInitial.rootMeasure_isFiniteMeasure_of_eventually_zero {b : ℝ}
    (v : ExtendedInitial b) (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) : IsFiniteMeasure v.rootMeasure := by
  let := v.posTail.countingMeasure_isFiniteMeasure_of_eventually_zero 1 hp
  let := v.negTail.countingMeasure_isFiniteMeasure_of_eventually_zero (-1) hn
  let : IsFiniteMeasure
      ((↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have heq : v.rootMeasure =
      (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
      (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) +
      (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) +
      v.posTail.countingMeasure 1 + v.negTail.countingMeasure (-1) := by
    simp only [rootMeasure, ReciprocalTail.countingMeasure, one_mul, neg_one_mul]
  rw [heq]
  infer_instance

/-- A convenient scalar-independent statement of finite total mass. -/
theorem ExtendedInitial.rootMeasure_univ_lt_top_of_eventually_zero {b : ℝ}
    (v : ExtendedInitial b) (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) : v.rootMeasure univ < ⊤ := by
  let := v.rootMeasure_isFiniteMeasure_of_eventually_zero hp hn
  exact measure_lt_top _ _

/-- Scalar parameters do not change the encoded root configuration. -/
@[simp] theorem ExtendedInitial.rootMeasure_withScalars {b : ℝ} (v : ExtendedInitial b)
    (r d : ℝ) (hd : 0 ≤ d) : (v.withScalars r d hd).rootMeasure = v.rootMeasure := rfl

/-- The prescribed-r embedding of the configuration already represented by root data. -/
theorem ExtendedInitial.withScalars_isEmbedding_rootConfiguration {b : ℝ}
    (v : ExtendedInitial b) (r : ℝ) :
    (v.withScalars r 0 (by positivity)).IsEmbedding v.rootConfiguration.mass r := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [gamma2, withScalars, tailSquares, add_zero, sub_self]

end
end InfiniteDyson
