module

public import InfiniteDyson.RootConfiguration
public import InfiniteDyson.ConfigurationStandardBorel
public import InfiniteDyson.RelaxationRootCounts
public import Mathlib.Analysis.PSeries

/-! Natural initial data for the symmetric configurations in §7 of
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators

namespace InfiniteDyson

noncomputable section

theorem PowerCounting.summable_inv_square_positiveRoots {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2) := by
  obtain ⟨C, hC, hcomp⟩ := h.exists_positiveRoot_comparison
  have hc := h.2.2.2.1
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hp : 1 < 2 / q := (lt_div_iff₀ h.2.1).2 (by simpa using h.2.2.1)
  have hm := (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow_inv (p := 2 / q)).2 hp)
  refine ((hm.mul_left (C ^ 2 * c ^ (2 / q : ℝ))).of_nonneg_of_le (fun _ => sq_nonneg _) ?_)
  intro j
  let n := j + 1
  have ha : 0 < a n := h.1.1 n (Nat.succ_pos j)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hg : 0 < modelPositiveRoot q c n := Real.rpow_pos_of_pos (div_pos hn hc) _
  have hinv : (a n)⁻¹ ≤ C / modelPositiveRoot q c n := by
    have hd := (inv_le_inv₀ ha (mul_pos (inv_pos.2 hCp) hg)).2 (hcomp n (Nat.succ_pos j)).1
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm C] using hd
  calc
    _ ≤ (C / modelPositiveRoot q c n) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 ha.le) hinv 2
    _ = _ := by
      change (C / (((n : ℝ) / c) ^ (1 / q : ℝ))) ^ 2 =
        C ^ 2 * c ^ (2 / q : ℝ) * (((n : ℝ) ^ (2 / q : ℝ))⁻¹)
      rw [div_pow, ← Real.rpow_two (((n : ℝ) / c) ^ (1 / q : ℝ)),
        ← Real.rpow_mul (div_pos hn hc).le]
      have he : (1 / q) * (2 : ℝ) = 2 / q := by ring
      rw [he, Real.div_rpow hn.le hc.le]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

def symmetricReciprocalTail {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2))
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) : ReciprocalTail b where
  value j := (a (j + 1))⁻¹
  nonneg j := inv_nonneg.2 (ha.1 _ (Nat.succ_pos j)).le
  ordered := fun j k hjk => (inv_le_inv₀ (ha.1 _ (Nat.succ_pos k)) (ha.1 _ (Nat.succ_pos j))).2
    (ha.2.1.monotoneOn (Nat.succ_pos j) (Nat.succ_pos k) (Nat.succ_le_succ hjk))
  belowCutoff := (inv_lt_inv₀ (ha.1 1 le_rfl) hb).2 hb₁
  squareSummable := hs

def centralInnerRoots (b : ℝ) (hb : 0 < b) (k : ℕ) : InnerRoots b where
  value := fun _ => 0
  nonneg := fun _ => le_rfl
  ordered := fun _ _ _ => le_rfl
  belowCutoff := hb
  finitelyMany := by simp
  zeroCount := k

private theorem centralInnerRoots_indices (b : ℝ) (hb : 0 < b) (k : ℕ) :
    (centralInnerRoots b hb k).indices = ∅ := by
  ext j
  simp [InnerRoots.indices, centralInnerRoots]

/-- The natural parameter for a symmetric row, using a cutoff before the
first positive root. The total square parameter is exactly the tail square mass. -/
def symmetricNaturalParameter {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2)) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) : ExtendedInitial b where
  posTail := symmetricReciprocalTail ha hs hb hb₁
  negTail := symmetricReciprocalTail ha hs hb hb₁
  posInner := centralInnerRoots b hb (if ε then 1 else 0)
  negInner := centralInnerRoots b hb 0
  zeroConvention := rfl
  gamma1 := 0
  delta := (∑' j, (a (j + 1))⁻¹ ^ 2) + (∑' j, (a (j + 1))⁻¹ ^ 2)
  squareBound := le_rfl

theorem symmetricNaturalParameter_gamma2 {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2)) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) :
    (symmetricNaturalParameter ha hs ε hb hb₁).gamma2 = 0 := by
  simp [symmetricNaturalParameter, ExtendedInitial.gamma2, ExtendedInitial.tailSquares, symmetricReciprocalTail]

theorem symmetricNaturalParameter_rootMeasure {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (hs : Summable (fun j : ℕ => (a (j + 1))⁻¹ ^ 2)) (ε : Bool)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < a 1) :
    (symmetricNaturalParameter ha hs ε hb hb₁).rootMeasure = symmetricRootMeasure ε a := by
  let μ (j : ℕ) := Measure.dirac (a (j + 1))
  let ν (j : ℕ) := Measure.dirac (-a (j + 1))
  have hp : ∀ j : ℕ, 0 < (a (j + 1))⁻¹ := fun j => inv_pos.2 (ha.1 _ (Nat.succ_pos j))
  simp only [ExtendedInitial.rootMeasure, symmetricNaturalParameter]
  rw [centralInnerRoots_indices, centralInnerRoots_indices]
  simp only [Finset.sum_empty, add_zero, symmetricReciprocalTail, hp, ↓reduceIte, inv_inv,
    centralInnerRoots, symmetricRootMeasure]
  change (↑(if ε then (1 : ℕ) else 0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) + Measure.sum μ + Measure.sum ν =
    (if ε then Measure.dirac 0 else 0) + Measure.sum (fun j => μ j + ν j)
  rw [← Measure.sum_add_sum μ ν, add_assoc]
  cases ε <;> simp

theorem symmetricRootMeasure_map_neg (ε : Bool) (a : ℕ → ℝ) :
    (symmetricRootMeasure ε a).map (fun x : ℝ => -x) = symmetricRootMeasure ε a := by
  ext A hA
  have hm : Measurable (fun x : ℝ => -x) := continuous_neg.measurable
  have hA' : MeasurableSet ((fun x : ℝ => -x) ⁻¹' A) := hm hA
  have hd (x : ℝ) : Measure.dirac x ((fun y : ℝ => -y) ⁻¹' A) = Measure.dirac (-x) A := by
    rw [← Measure.map_apply hm hA, Measure.map_dirac' hm]
  have hz : (if ε then Measure.dirac (0 : ℝ) else 0) ((fun x : ℝ => -x) ⁻¹' A) =
      (if ε then Measure.dirac (0 : ℝ) else 0) A := by
    cases ε
    · rfl
    · simp only [↓reduceIte, hd, neg_zero]
  rw [Measure.map_apply hm hA, symmetricRootMeasure, Measure.add_apply, Measure.add_apply, hz,
    Measure.sum_apply _ hA', Measure.sum_apply _ hA]
  congr 1
  refine tsum_congr fun j => ?_
  rw [Measure.add_apply, Measure.add_apply, hd, hd, neg_neg, add_comm]

/-- On a symmetric measure, every reciprocal truncation already equals zero. -/
theorem reciprocalPartial_eq_zero_of_symmetric (ξ : Configuration)
    (h : ξ.mass.map (fun x : ℝ => -x) = ξ.mass) (b : ℝ) (R : ℕ) :
    reciprocalPartial ξ b R = 0 := by
  let A := {x : ℝ | b < |x| ∧ |x| ≤ (R : ℝ)}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let f := A.indicator (fun x : ℝ => x⁻¹)
  have hf : Measurable f := measurable_inv.indicator hA
  have hodd : (fun x => f (-x)) = fun x => -(f x) := by
    funext x
    have he : -x ∈ A ↔ x ∈ A := by simp [A]
    by_cases hx : x ∈ A <;> simp [f, hx, he, inv_neg]
  have hi := integral_map (μ := ξ.mass) (φ := fun x => -x) continuous_neg.measurable.aemeasurable
    (f := f) hf.stronglyMeasurable.aestronglyMeasurable
  rw [h, hodd, integral_neg] at hi
  unfold reciprocalPartial
  rw [← integral_indicator hA]
  change (∫ x, f x ∂ξ.mass) = 0
  linarith

/-- The natural configuration assertion in the relaxation clause of Theorem A. -/
theorem PowerCounting.exists_symmetric_naturalData {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ξ : Configuration) (ε : Bool)
    (hξ : ξ.mass = symmetricRootMeasure ε a) :
    ∃ b : ℝ, ∃ v : ExtendedInitial b, NaturalData ξ v := by
  let b := a 1 / 2
  have ha₁ := h.1.1 1 le_rfl
  have hb : 0 < b := half_pos ha₁
  have hb₁ : b < a 1 := half_lt_self ha₁
  let v := symmetricNaturalParameter h.1 h.summable_inv_square_positiveRoots ε hb hb₁
  have hv : v.rootMeasure = ξ.mass :=
    (symmetricNaturalParameter_rootMeasure h.1 h.summable_inv_square_positiveRoots ε hb hb₁).trans hξ.symm
  have hC : v.rootConfiguration = ξ := Configuration.ext_mass (v.rootConfiguration_mass.trans hv)
  have hsym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass := by
    rw [hξ, symmetricRootMeasure_map_neg]
  refine ⟨b, v, ?_, ?_, ⟨hv, rfl, symmetricNaturalParameter_gamma2 _ _ _ _ _⟩, ?_⟩
  · rw [← hC]
    exact v.rootConfiguration_cutoff hb
  · rw [← hC]
    exact v.squareTail_rootConfiguration_lt_top hb
  · change Tendsto (reciprocalPartial ξ b) atTop (𝓝 (0 : ℝ))
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr
      (fun R => (reciprocalPartial_eq_zero_of_symmetric ξ hsym b R).symm)

end
end InfiniteDyson
