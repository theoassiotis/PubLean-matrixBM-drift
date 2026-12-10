module

public import InfiniteDyson.FiniteInitialApproximation
public import InfiniteDyson.Kernels
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite root configurations and their natural embeddings, Assiotis–Li,
arXiv:2609.26386v1, Definitions 2.18–2.19 and Proposition 2.22.
The symmetric spatial reciprocal integral stabilizes once the cutoff contains
all nonzero finite reciprocal roots. Multiplicities are retained throughout.
-/

@[expose] public section

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology ENNReal Classical

namespace InfiniteDyson

noncomputable section

/-- The signed reciprocal integrand with the two spatial cutoffs built in. -/
def reciprocalPartialWeight (b : ℝ) (R : ℕ) (x : ℝ) : ℝ :=
  {y : ℝ | b < |y| ∧ |y| ≤ R}.indicator (fun y => y⁻¹) x

theorem reciprocalPartial_eq_integral_weight (ξ : Configuration) (b : ℝ) (R : ℕ) :
    reciprocalPartial ξ b R = ∫ x, reciprocalPartialWeight b R x ∂ξ.mass := by
  unfold reciprocalPartial reciprocalPartialWeight
  rw [integral_indicator (by measurability)]

/-- Every real function is integrable against an eventually finite reciprocal root measure. -/
theorem ReciprocalTail.integrable_countingMeasure_of_eventually_zero {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hz : ∀ᶠ j in atTop, a.value j = 0)
    (f : ℝ → ℝ) : Integrable f (a.countingMeasure sign) := by
  obtain ⟨N, hN⟩ := a.countingMeasure_eq_finsetSum_of_eventually_zero sign hz
  rw [hN, integrable_finsetSum_measure]
  intro j _
  split_ifs
  · exact integrable_dirac (by simp)
  · simp

/-- The ordinary integral over finite reciprocal roots retains their multiplicities. -/
theorem ReciprocalTail.integral_countingMeasure_of_eventually_zero {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hz : ∀ᶠ j in atTop, a.value j = 0)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂a.countingMeasure sign =
      ∑' j, if 0 < a.value j then f (sign * (a.value j)⁻¹) else 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  have heq : a.countingMeasure sign = ∑ j ∈ range N,
      if 0 < a.value j then Measure.dirac (sign * (a.value j)⁻¹) else 0 := by
    ext A hA
    rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable,
      Measure.finsetSum_apply]
    apply tsum_eq_sum
    intro j hj
    have hNj : N ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
    simp [hN j hNj]
  rw [heq, integral_finsetSum_measure]
  · rw [tsum_eq_sum (s := range N) (fun j hj => by
      have hNj : N ≤ j := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)
      simp [hN j hNj])]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · intro j _
    split_ifs
    · exact integrable_dirac (by simp)
    · simp

/-- For finite tails the spatial reciprocal integral eventually includes every root. -/
theorem ReciprocalTail.eventually_integral_reciprocalPartialWeight {b : ℝ}
    (a : ReciprocalTail b) (hb : 0 < b) {sign : ℝ} (hs : |sign| = 1)
    (hz : ∀ᶠ j in atTop, a.value j = 0) :
    ∀ᶠ R : ℕ in atTop,
      ∫ x, reciprocalPartialWeight b R x ∂a.countingMeasure sign = sign * ∑' j, a.value j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  have hbound : ∀ᶠ R : ℕ in atTop, ∀ j ∈ range N,
      |sign * (a.value j)⁻¹| ≤ (R : ℝ) := by
    apply (eventually_all_finset (range N)).2
    intro j _
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbound] with R hR
  rw [a.integral_countingMeasure_of_eventually_zero sign hz]
  have hterm : ∀ j, (if 0 < a.value j then
      reciprocalPartialWeight b R (sign * (a.value j)⁻¹) else 0) = sign * a.value j := by
    intro j
    by_cases hp : 0 < a.value j
    · have hj : j ∈ range N := by
        rw [Finset.mem_range]
        by_contra h
        have := hN j (Nat.le_of_not_gt h)
        linarith
      have hmem : sign * (a.value j)⁻¹ ∈ {x : ℝ | b < |x| ∧ |x| ≤ R} := by
        exact ⟨by rw [a.abs_root hs]; exact a.cutoff_lt_inv hb hp, hR j hj⟩
      rw [ite_eq_left hp, reciprocalPartialWeight, indicator_of_mem hmem, mul_inv_rev, inv_inv]
      have hinv : sign⁻¹ = sign := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with h | h <;> simp [h]
      rw [hinv, mul_comm]
    · have hzero : a.value j = 0 := le_antisymm (le_of_not_gt hp) (a.nonneg j)
      simp [hzero]
  simp_rw [hterm]
  exact tsum_mul_left

/-- Every real function is integrable against the finite encoded root measure. -/
theorem ExtendedInitial.integrable_rootMeasure_of_eventually_zero {b : ℝ}
    (v : ExtendedInitial b) (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (f : ℝ → ℝ) :
    Integrable f v.rootMeasure := by
  have hP := v.posTail.integrable_countingMeasure_of_eventually_zero 1 hp f
  have hN := v.negTail.integrable_countingMeasure_of_eventually_zero (-1) hn f
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hP hN
  unfold rootMeasure
  apply Integrable.add_measure _ hN
  apply Integrable.add_measure _ hP
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact integrable_finsetSum_measure.mpr (fun j _ => integrable_dirac (by simp))
  · exact integrable_finsetSum_measure.mpr (fun j _ => integrable_dirac (by simp))

/-- Evaluation of an integral against finite encoded root data. -/
theorem ExtendedInitial.integral_rootMeasure_of_eventually_zero {b : ℝ}
    (v : ExtendedInitial b) (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂v.rootMeasure =
      ((v.posInner.zeroCount + v.negInner.zeroCount : ℕ) : ℝ) * f 0 +
      (∑ j ∈ v.posInner.indices, f (v.posInner.value j)) +
      (∑ j ∈ v.negInner.indices, f (-v.negInner.value j)) +
      (∫ x, f x ∂v.posTail.countingMeasure 1) +
      (∫ x, f x ∂v.negTail.countingMeasure (-1)) := by
  have hi := v.integrable_rootMeasure_of_eventually_zero hp hn f
  unfold rootMeasure at hi ⊢
  simp only [integrable_add_measure] at hi
  have h01 := hi.1.1.1.1.add_measure hi.1.1.1.2
  have h012 := h01.add_measure hi.1.1.2
  have h012P := h012.add_measure hi.1.2
  rw [integral_add_measure h012P hi.2,
    integral_add_measure h012 hi.1.2,
    integral_add_measure h01 hi.1.1.2,
    integral_add_measure hi.1.1.1.1 hi.1.1.1.2,
    integral_smul_measure,
    integral_finsetSum_measure (fun j _ => integrable_dirac (by simp)),
    integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_natCast, smul_eq_mul,
    ReciprocalTail.countingMeasure, one_mul, neg_one_mul]

/-- Inner roots make no contribution to the exterior reciprocal integral. -/
theorem reciprocalPartialWeight_eq_zero_of_abs_le {b x : ℝ} (R : ℕ) (hx : |x| ≤ b) :
    reciprocalPartialWeight b R x = 0 := by
  exact indicator_of_notMem (by exact fun h => (not_lt.mpr hx) h.1) _

/-- The finite symmetric spatial reciprocal sum eventually equals the signed coordinate sum. -/
theorem ExtendedInitial.eventually_reciprocalPartial_rootConfiguration {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    ∀ᶠ R : ℕ in atTop, reciprocalPartial v.rootConfiguration b R =
      (∑' j, v.posTail.value j) - ∑' j, v.negTail.value j := by
  filter_upwards [v.posTail.eventually_integral_reciprocalPartialWeight hb (sign := 1)
      (by norm_num) hp,
    v.negTail.eventually_integral_reciprocalPartialWeight hb (sign := -1)
      (by norm_num) hn] with R hP hN
  rw [reciprocalPartial_eq_integral_weight, rootConfiguration_mass,
    v.integral_rootMeasure_of_eventually_zero hp hn, hP, hN]
  have h0 : reciprocalPartialWeight b R 0 = 0 :=
    reciprocalPartialWeight_eq_zero_of_abs_le R (by simpa using hb.le)
  have hpi : (∑ j ∈ v.posInner.indices,
      reciprocalPartialWeight b R (v.posInner.value j)) = 0 := by
    apply Finset.sum_eq_zero
    exact fun j _ => reciprocalPartialWeight_eq_zero_of_abs_le R
      (v.posInner.abs_value_lt_cutoff j).le
  have hni : (∑ j ∈ v.negInner.indices,
      reciprocalPartialWeight b R (-v.negInner.value j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply reciprocalPartialWeight_eq_zero_of_abs_le
    rw [abs_neg]
    exact (v.negInner.abs_value_lt_cutoff j).le
  simp only [h0, mul_zero, hpi, hni, zero_add, one_mul, neg_one_mul, sub_eq_add_neg]

/-- Finite root data have their natural reciprocal-sum limit. -/
theorem ExtendedInitial.tendsto_reciprocalPartial_rootConfiguration {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    Tendsto (reciprocalPartial v.rootConfiguration b) atTop
      (𝓝 ((∑' j, v.posTail.value j) - ∑' j, v.negTail.value j)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [v.eventually_reciprocalPartial_rootConfiguration hb hp hn] with R hR
  exact hR.symm

/-- Finite approximants are natural embeddings of their finite configurations. -/
theorem ExtendedInitial.finiteApproximation_naturalData {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (N : ℕ) :
    NaturalData (v.finiteApproximationConfiguration hb N) (v.finiteApproximation hb N) := by
  obtain ⟨hp, hn⟩ := v.finiteApproximation_eventually_zero hb N
  refine ⟨v.finiteApproximationConfiguration_cutoff hb N,
    (v.finiteApproximation hb N).squareTail_rootConfiguration_lt_top hb,
    v.finiteApproximation_isEmbedding hb N, ?_⟩
  have h := (v.finiteApproximation hb N).tendsto_reciprocalPartial_rootConfiguration hb hp hn
  rwa [v.finiteApproximation_signed_sum hb N] at h


/-- A finite reciprocal root measure cannot have an infinite nonzero tail. -/
theorem ReciprocalTail.eventually_zero_of_countingMeasure_univ_lt_top {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hfin : a.countingMeasure sign univ < ⊤) :
    ∀ᶠ j in atTop, a.value j = 0 := by
  by_contra h
  have hpos : ∀ j, 0 < a.value j := by
    intro j
    by_contra hj
    have hj0 : a.value j = 0 := le_antisymm (le_of_not_gt hj) (a.nonneg j)
    apply h
    filter_upwards [eventually_ge_atTop j] with k hk
    exact le_antisymm ((a.ordered hk).trans_eq hj0) (a.nonneg k)
  have hinf : a.countingMeasure sign univ = ⊤ := by
    rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable]
    simp only [hpos, ite_eq_left, Measure.dirac_apply_of_mem (mem_univ _)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
  rw [hinf] at hfin
  exact lt_irrefl _ hfin

/-- Both reciprocal coordinate sequences of finite encoded data are eventually zero. -/
theorem ExtendedInitial.eventually_zero_of_rootMeasure_univ_lt_top {b : ℝ}
    (v : ExtendedInitial b) (hfin : v.rootMeasure univ < ⊤) :
    (∀ᶠ j in atTop, v.posTail.value j = 0) ∧
      (∀ᶠ j in atTop, v.negTail.value j = 0) := by
  have hP : v.posTail.countingMeasure 1 ≤ v.rootMeasure := by
    unfold rootMeasure ReciprocalTail.countingMeasure
    simp only [one_mul]
    exact Measure.le_add_right (Measure.le_add_left le_rfl)
  have hN : v.negTail.countingMeasure (-1) ≤ v.rootMeasure := by
    unfold rootMeasure ReciprocalTail.countingMeasure
    simp only [neg_one_mul]
    exact Measure.le_add_left le_rfl
  exact ⟨v.posTail.eventually_zero_of_countingMeasure_univ_lt_top 1
    ((hP univ).trans_lt hfin),
    v.negTail.eventually_zero_of_countingMeasure_univ_lt_top (-1)
      ((hN univ).trans_lt hfin)⟩

/-- Natural finite data prescribe exactly the signed sum of their reciprocal coordinates. -/
theorem ExtendedInitial.gamma1_eq_signed_sum_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (hfin : IsFiniteMeasure ξ.mass) :
    v.gamma1 = (∑' j, v.posTail.value j) - ∑' j, v.negTail.value j := by
  obtain ⟨hp, hn⟩ := v.eventually_zero_of_rootMeasure_univ_lt_top (by
    rw [hNat.2.2.1.1]
    exact hfin.measure_univ_lt_top)
  have ht := v.tendsto_reciprocalPartial_rootConfiguration hNat.1.1 hp hn
  have ht' : Tendsto (reciprocalPartial ξ b) atTop
      (𝓝 ((∑' j, v.posTail.value j) - ∑' j, v.negTail.value j)) := by
    have heq : reciprocalPartial v.rootConfiguration b = reciprocalPartial ξ b := by
      funext R
      unfold reciprocalPartial
      rw [rootConfiguration_mass, hNat.2.2.1.1]
    rwa [heq] at ht
  exact tendsto_nhds_unique hNat.2.2.2 ht'

/-- Finite reciprocal data split into a linear exponential and the root factors. -/
theorem genusOneProduct_eq_exp_mul_of_eventually_zero (a : ℕ → ℝ)
    (hz : ∀ᶠ j in atTop, a j = 0) (z : ℂ) :
    genusOneProduct a z = Complex.exp (z * ((∑' j, a j : ℝ) : ℂ)) *
      ∏' j, (1 - z * (a j : ℂ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  have hout : ∀ j ∉ range N, a j = 0 := by
    intro j hj
    exact hN j (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj))
  rw [genusOneProduct,
    tprod_eq_prod (s := range N) (fun j hj => by simp [hout j hj, genusFactor]),
    tprod_eq_prod (s := range N) (fun j hj => by simp [hout j hj]),
    tsum_eq_sum hout]
  simp only [genusFactor, Finset.prod_mul_distrib]
  rw [← Complex.exp_sum]
  congr 2
  simp only [Complex.ofReal_sum, Finset.mul_sum]

/-- The signed reciprocal sum cancels the complete linear genus exponential. -/
theorem ExtendedInitial.canonical_eq_finite_root_factors {b : ℝ}
    (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0)
    (hg1 : v.gamma1 = (∑' j, v.posTail.value j) - ∑' j, v.negTail.value j)
    (hg2 : v.gamma2 = 0) (z : ℂ) :
    v.canonical z =
      z ^ (v.posInner.zeroCount + v.negInner.zeroCount) *
      (∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))) *
      (∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))) *
      (∏' j, (1 - z * (v.posTail.value j : ℂ))) *
      (∏' j, (1 + z * (v.negTail.value j : ℂ))) := by
  have hP := genusOneProduct_eq_exp_mul_of_eventually_zero v.posTail.value hp z
  have hN := genusOneProduct_eq_exp_mul_of_eventually_zero v.negTail.value hn (-z)
  simp only [genusOneProduct] at hP hN
  simp only [neg_mul, sub_neg_eq_add] at hN
  have hexp : Complex.exp (-(v.gamma1 : ℂ) * z) *
      Complex.exp (z * ((∑' j, v.posTail.value j : ℝ) : ℂ)) *
      Complex.exp (-(z * ((∑' j, v.negTail.value j : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, hg1]
    push_cast
    convert Complex.exp_zero using 1
    ring_nf
  unfold canonical
  rw [hg2, Complex.ofReal_zero, zero_mul, zero_div, sub_zero, hP]
  simp only [neg_mul]
  rw [hN]
  calc
    _ = (Complex.exp (-(v.gamma1 : ℂ) * z) *
        Complex.exp (z * ((∑' j, v.posTail.value j : ℝ) : ℂ)) *
        Complex.exp (-(z * ((∑' j, v.negTail.value j : ℝ) : ℂ)))) *
        (z ^ (v.posInner.zeroCount + v.negInner.zeroCount) *
        (∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))) *
        (∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))) *
        (∏' j, (1 - z * (v.posTail.value j : ℂ))) *
        (∏' j, (1 + z * (v.negTail.value j : ℂ)))) := by ring_nf
    _ = _ := by rw [hexp, one_mul]

/-- The finite set of nonzero reciprocal coordinates. Its labels retain multiplicity. -/
def ReciprocalTail.finiteIndices {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) : Finset ℕ := by
  have hf : {j | 0 < a.value j}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hz
    apply (Set.finite_lt_nat N).subset
    intro j hj
    by_contra h
    have := hN j (Nat.le_of_not_gt h)
    exact (ne_of_gt hj) this
  exact hf.toFinset

@[simp] theorem ReciprocalTail.mem_finiteIndices {b : ℝ} (a : ReciprocalTail b)
    (hz : ∀ᶠ j in atTop, a.value j = 0) (j : ℕ) :
    j ∈ a.finiteIndices hz ↔ 0 < a.value j := by
  simp only [ReciprocalTail.finiteIndices, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem ReciprocalTail.value_eq_zero_of_notMem_finiteIndices {b : ℝ}
    (a : ReciprocalTail b) (hz : ∀ᶠ j in atTop, a.value j = 0) {j : ℕ}
    (hj : j ∉ a.finiteIndices hz) : a.value j = 0 := by
  exact le_antisymm (le_of_not_gt (by simpa using hj)) (a.nonneg j)

/-- The finite reciprocal measure is precisely the sum over its active labels. -/
theorem ReciprocalTail.countingMeasure_eq_sum_finiteIndices {b : ℝ}
    (a : ReciprocalTail b) (sign : ℝ) (hz : ∀ᶠ j in atTop, a.value j = 0) :
    a.countingMeasure sign = ∑ j ∈ a.finiteIndices hz,
      Measure.dirac (sign * (a.value j)⁻¹) := by
  ext A hA
  rw [ReciprocalTail.countingMeasure, Measure.sum_apply_of_countable,
    tsum_eq_sum (s := a.finiteIndices hz) (fun j hj => by
      simp [a.value_eq_zero_of_notMem_finiteIndices hz hj]), Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [(a.mem_finiteIndices hz j).mp hj, ite_eq_left]

/-- One sign's normalized root factors differ from its monic root product by a nonzero scalar. -/
theorem ReciprocalTail.tprod_linear_eq_scalar_mul_rootProduct {b : ℝ}
    (a : ReciprocalTail b) (hz : ∀ᶠ j in atTop, a.value j = 0)
    {sign : ℝ} (hs : |sign| = 1) (z : ℂ) :
    (∏' j, (1 - z * ((sign * a.value j : ℝ) : ℂ))) =
      (∏ j ∈ a.finiteIndices hz, -((sign * a.value j : ℝ) : ℂ)) *
      ∏ j ∈ a.finiteIndices hz, (z - ((sign * (a.value j)⁻¹ : ℝ) : ℂ)) := by
  rw [tprod_eq_prod (s := a.finiteIndices hz) (fun j hj => by
    simp [a.value_eq_zero_of_notMem_finiteIndices hz hj]), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hp := (a.mem_finiteIndices hz j).mp hj
  have hs2 : sign ^ 2 = 1 := by nlinarith [sq_abs sign]
  have hroot : ((sign * a.value j : ℝ) : ℂ) *
      ((sign * (a.value j)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have heq : (sign * a.value j) * (sign * (a.value j)⁻¹) = 1 := by
      calc
        _ = sign ^ 2 * (a.value j * (a.value j)⁻¹) := by ring
        _ = 1 := by rw [hs2, mul_inv_cancel₀ hp.ne', mul_one]
    rw [heq, Complex.ofReal_one]
  calc
    _ = -((sign * a.value j : ℝ) : ℂ) * z + 1 := by ring
    _ = _ := by rw [← hroot]; ring

/-- The normalization scalar of a finite reciprocal root product never vanishes. -/
theorem ReciprocalTail.prod_linear_scalar_ne_zero {b : ℝ}
    (a : ReciprocalTail b) (hz : ∀ᶠ j in atTop, a.value j = 0)
    {sign : ℝ} (hs : |sign| = 1) :
    (∏ j ∈ a.finiteIndices hz, -((sign * a.value j : ℝ) : ℂ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hp := (a.mem_finiteIndices hz j).mp hj
  have hs0 : sign ≠ 0 := by intro h; simp [h] at hs
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs0 hp.ne'))

/-- The full finite root multiset, including all repeated atoms and zero roots. -/
def ExtendedInitial.finiteRootMultiset {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) : Multiset ℝ :=
  Multiset.replicate (v.posInner.zeroCount + v.negInner.zeroCount) 0 +
    v.posInner.indices.val.map v.posInner.value +
    v.negInner.indices.val.map (fun j => -v.negInner.value j) +
    (v.posTail.finiteIndices hp).val.map (fun j => (v.posTail.value j)⁻¹) +
    (v.negTail.finiteIndices hn).val.map (fun j => -(v.negTail.value j)⁻¹)

 
theorem ExtendedInitial.rootMeasure_eq_sum_finiteRootMultiset {b : ℝ}
    (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    v.rootMeasure = ((v.finiteRootMultiset hp hn).map Measure.dirac).sum := by
  have hP := v.posTail.countingMeasure_eq_sum_finiteIndices 1 hp
  have hN := v.negTail.countingMeasure_eq_sum_finiteIndices (-1) hn
  simp only [ReciprocalTail.countingMeasure, one_mul, neg_one_mul] at hP hN
  have hzero : (↑(v.posInner.zeroCount + v.negInner.zeroCount) : ℝ≥0∞) •
      Measure.dirac (0 : ℝ) = (v.posInner.zeroCount + v.negInner.zeroCount) •
        Measure.dirac (0 : ℝ) := by
    ext A hA
    simp only [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
  simp only [rootMeasure, hP, hN, finiteRootMultiset, Multiset.map_add,
    Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum, hzero]

/-- The monic characteristic product of the full encoded root multiset. -/
def ExtendedInitial.finiteRootPolynomial {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (z : ℂ) : ℂ :=
  ((v.finiteRootMultiset hp hn).map (fun x : ℝ => z - (x : ℂ))).prod

theorem ExtendedInitial.finiteRootPolynomial_eq {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) (z : ℂ) :
    v.finiteRootPolynomial hp hn z =
      z ^ (v.posInner.zeroCount + v.negInner.zeroCount) *
      (∏ j ∈ v.posInner.indices, (z - (v.posInner.value j : ℂ))) *
      (∏ j ∈ v.negInner.indices, (z + (v.negInner.value j : ℂ))) *
      (∏ j ∈ v.posTail.finiteIndices hp, (z - (((v.posTail.value j)⁻¹ : ℝ) : ℂ))) *
      (∏ j ∈ v.negTail.finiteIndices hn, (z + (((v.negTail.value j)⁻¹ : ℝ) : ℂ))) := by
  simp only [finiteRootPolynomial, finiteRootMultiset, Multiset.map_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod,
    Complex.ofReal_zero, sub_zero, Complex.ofReal_neg, sub_neg_eq_add]

/-- The nonzero constant relating the canonical entire function to its monic root product. -/
def ExtendedInitial.finiteCanonicalScalar {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) : ℂ :=
  (∏ j ∈ v.posTail.finiteIndices hp, -(v.posTail.value j : ℂ)) *
    ∏ j ∈ v.negTail.finiteIndices hn, (v.negTail.value j : ℂ)

theorem ExtendedInitial.finiteCanonicalScalar_ne_zero {b : ℝ} (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0) :
    v.finiteCanonicalScalar hp hn ≠ 0 := by
  have hP := v.posTail.prod_linear_scalar_ne_zero hp (sign := 1) (by norm_num)
  have hN := v.negTail.prod_linear_scalar_ne_zero hn (sign := -1) (by norm_num)
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg, neg_neg] at hP hN
  exact mul_ne_zero hP hN

/-- Exact finite polynomial factorization, with the linear exponential canceled. -/
theorem ExtendedInitial.canonical_eq_scalar_mul_finiteRootPolynomial {b : ℝ}
    (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0)
    (hg1 : v.gamma1 = (∑' j, v.posTail.value j) - ∑' j, v.negTail.value j)
    (hg2 : v.gamma2 = 0) (z : ℂ) :
    v.canonical z = v.finiteCanonicalScalar hp hn * v.finiteRootPolynomial hp hn z := by
  have hP := v.posTail.tprod_linear_eq_scalar_mul_rootProduct hp (sign := 1)
    (by norm_num) z
  have hN := v.negTail.tprod_linear_eq_scalar_mul_rootProduct hn (sign := -1)
    (by norm_num) z
  simp only [one_mul] at hP
  simp only [neg_one_mul, Complex.ofReal_neg, neg_neg, mul_neg, sub_neg_eq_add] at hN
  rw [v.canonical_eq_finite_root_factors hp hn hg1 hg2, hP, hN,
    v.finiteRootPolynomial_eq, finiteCanonicalScalar]
  ring

/-- The normalization scalar disappears in the finite canonical quotient. -/
theorem ExtendedInitial.canonical_ratio_eq_finiteRootMultiset {b : ℝ}
    (v : ExtendedInitial b)
    (hp : ∀ᶠ j in atTop, v.posTail.value j = 0)
    (hn : ∀ᶠ j in atTop, v.negTail.value j = 0)
    (hg1 : v.gamma1 = (∑' j, v.posTail.value j) - ∑' j, v.negTail.value j)
    (hg2 : v.gamma2 = 0) (z w : ℂ) :
    v.canonical w / v.canonical z =
      ((v.finiteRootMultiset hp hn).map
        (fun x : ℝ => (w - (x : ℂ)) / (z - (x : ℂ)))).prod := by
  rw [v.canonical_eq_scalar_mul_finiteRootPolynomial hp hn hg1 hg2 w,
    v.canonical_eq_scalar_mul_finiteRootPolynomial hp hn hg1 hg2 z,
    mul_div_mul_left _ _ (v.finiteCanonicalScalar_ne_zero hp hn),
    finiteRootPolynomial, finiteRootPolynomial, Multiset.prod_map_div]

/-- A finite natural configuration admits the exact finite canonical quotient,
with every atom counted according to its multiplicity. -/
theorem ExtendedInitial.exists_finite_root_multiset_canonical_ratio_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (hfin : IsFiniteMeasure ξ.mass) :
    ∃ s : Multiset ℝ, ξ.mass = (s.map Measure.dirac).sum ∧
      ∀ z w : ℂ, v.canonical w / v.canonical z =
        (s.map (fun x : ℝ => (w - (x : ℂ)) / (z - (x : ℂ)))).prod := by
  obtain ⟨hp, hn⟩ := v.eventually_zero_of_rootMeasure_univ_lt_top (by
    rw [hNat.2.2.1.1]
    exact hfin.measure_univ_lt_top)
  refine ⟨v.finiteRootMultiset hp hn, ?_, ?_⟩
  · rw [← hNat.2.2.1.1]
    exact v.rootMeasure_eq_sum_finiteRootMultiset hp hn
  · exact v.canonical_ratio_eq_finiteRootMultiset hp hn
      (v.gamma1_eq_signed_sum_of_naturalData ξ hNat hfin) hNat.2.2.1.2.2

/-- Singleton masses recover the multiplicities of a finite root multiset. -/
theorem sum_dirac_multiset_singleton (s : Multiset ℝ) (x : ℝ) :
    ((s.map Measure.dirac).sum) {x} = (s.count x : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    by_cases h : y = x
    · subst y
      simp [ih, add_comm]
    · simp [ih, h, Ne.symm h]

/-- Equality of finite counting measures is exactly equality of root multisets. -/
theorem sum_dirac_multiset_injective :
    Function.Injective (fun s : Multiset ℝ => (s.map Measure.dirac).sum) := by
  intro s t h
  apply Multiset.ext.mpr
  intro x
  have heq := congrArg (fun μ : Measure ℝ => μ {x}) h
  rw [sum_dirac_multiset_singleton, sum_dirac_multiset_singleton] at heq
  exact_mod_cast heq

/-- Lemma 2.20's product quotient for any enumeration of the finite natural atoms.
Repeated atoms are allowed; the equality is also valid with totalized division. -/
theorem ExtendedInitial.canonical_ratio_eq_root_multiset_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (hfin : IsFiniteMeasure ξ.mass) (s : Multiset ℝ)
    (hs : ξ.mass = (s.map Measure.dirac).sum) (z w : ℂ) :
    v.canonical w / v.canonical z =
      (s.map (fun x : ℝ => (w - (x : ℂ)) / (z - (x : ℂ)))).prod := by
  obtain ⟨t, ht, hratio⟩ := v.exists_finite_root_multiset_canonical_ratio_of_naturalData
    ξ hNat hfin
  have hts : t = s := sum_dirac_multiset_injective (ht.symm.trans hs)
  simpa only [hts] using hratio z w

/-- The canonical quotient for any finite labelled enumeration of the natural atoms.
The labels need not be injective. -/
theorem ExtendedInitial.canonical_ratio_eq_finsetProduct_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (x : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I x) (z w : ℂ) :
    v.canonical w / v.canonical z =
      ∏ j ∈ I, (w - (x j : ℂ)) / (z - (x j : ℂ)) := by
  have hfin : IsFiniteMeasure ξ.mass := by
    rw [hmass, countingMeasure]
    infer_instance
  have hs : ξ.mass = ((I.val.map x).map Measure.dirac).sum := by
    rw [hmass, countingMeasure, Multiset.map_map]
    exact Finset.sum_eq_multiset_sum I (fun j => Measure.dirac (x j))
  simpa only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] using
    v.canonical_ratio_eq_root_multiset_of_naturalData ξ hNat hfin (I.val.map x) hs z w

/-- The fixed-contour integral with the finite characteristic-product quotient. -/
def finiteProductContourIntegral (I : Finset ℤ) (x₀ : ℤ → ℝ)
    (s x t y sign : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ,
    let z := contourPoint sign p.1
    let w := Complex.I * (p.2 : ℂ)
    heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
      (w - z)⁻¹ * (∏ j ∈ I, (w - (x₀ j : ℂ)) / (z - (x₀ j : ℂ))) *
      contourTangent sign p.1

/-- The finite characteristic-product form of the fixed-contour kernel. -/
def finiteProductKernel (I : Finset ℤ) (x₀ : ℤ → ℝ) : CorrelationKernel :=
  fun s x t y =>
    (finiteProductContourIntegral I x₀ s x t y (-1) -
      finiteProductContourIntegral I x₀ s x t y 1) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) +
      residueCorrection s x t y - backwardHeat s x t y

/-- Lemma 2.20's quotient substitution inside the fixed contour integral. -/
theorem ExtendedInitial.contourIntegral_eq_finiteProduct_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (x₀ : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I x₀)
    (s x t y sign : ℝ) :
    contourIntegral v s x t y sign = finiteProductContourIntegral I x₀ s x t y sign := by
  unfold contourIntegral finiteProductContourIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [v.canonical_ratio_eq_finsetProduct_of_naturalData ξ hNat I x₀ hmass]

/-- The canonical fixed-contour kernel equals its finite characteristic-product form. -/
theorem ExtendedInitial.extendedKernel_eq_finiteProductKernel_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (x₀ : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I x₀) :
    extendedKernel v = finiteProductKernel I x₀ := by
  funext s x t y
  unfold extendedKernel finiteProductKernel
  rw [v.contourIntegral_eq_finiteProduct_of_naturalData ξ hNat I x₀ hmass,
    v.contourIntegral_eq_finiteProduct_of_naturalData ξ hNat I x₀ hmass]

end
end InfiniteDyson
