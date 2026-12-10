module

public import InfiniteDyson.FiniteReciprocalTail
public import InfiniteDyson.RootConfiguration
public import InfiniteDyson.ParameterBounds
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The exact finite root-data construction in Assiotis–Li, arXiv:2609.26386v1,
Proposition 2.22, HTML lines 603–627. Natural-number indices use the first n+1
coordinates. Zero entries in the finite multisets are retained while sorting;
they represent no reciprocal atom and contribute the identity canonical factor.
The process-law conclusion is separate from this deterministic construction.
-/

@[expose] public section

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology ENNReal Classical

namespace InfiniteDyson

noncomputable section

/-- The asymmetric reciprocal-sum correction in Proposition 2.22. -/
def ExtendedInitial.approxCorrection {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : ℝ :=
  v.gamma1 - ((∑ j ∈ range (n + 1), v.posTail.value j) -
    (∑ j ∈ range (n + 1), v.negTail.value j))

/-- The source ceiling multiplicity. Its argument is positive, so Nat.ceil is the ordinary ceil. -/
def ExtendedInitial.approxMultiplicity {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : ℕ :=
  ⌈((n : ℝ) + 1) * (1 + |v.approxCorrection n| + v.approxCorrection n ^ 2)⌉₊

/-- The symmetric square-mass block in Proposition 2.22. -/
def ExtendedInitial.approxSymmetricAtom {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : ℝ :=
  Real.sqrt (v.gamma2 / (2 * ((n : ℝ) + 1)))

theorem ExtendedInitial.approxMultiplicity_pos {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    0 < v.approxMultiplicity n := by
  apply Nat.ceil_pos.mpr
  positivity

theorem ExtendedInitial.approxMultiplicity_bound {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    ((n : ℝ) + 1) * (1 + |v.approxCorrection n| + v.approxCorrection n ^ 2) ≤
      (v.approxMultiplicity n : ℝ) := Nat.le_ceil _

/-- The asymmetric atoms have uniformly vanishing size, exactly as in the source. -/
theorem ExtendedInitial.approxCorrection_div_le {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    |v.approxCorrection n| / (v.approxMultiplicity n : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
  have hM : (0 : ℝ) < v.approxMultiplicity n := by exact_mod_cast v.approxMultiplicity_pos n
  apply (div_le_div_iff₀ hM (by positivity : (0 : ℝ) < n + 1)).mpr
  have h := v.approxMultiplicity_bound n
  nlinarith [sq_nonneg (v.approxCorrection n), Nat.cast_nonneg (α := ℝ) n]

/-- The residual square mass of the asymmetric correction vanishes at the source's rate. -/
theorem ExtendedInitial.approxCorrection_sq_div_le {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    v.approxCorrection n ^ 2 / (v.approxMultiplicity n : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
  have hM : (0 : ℝ) < v.approxMultiplicity n := by exact_mod_cast v.approxMultiplicity_pos n
  apply (div_le_div_iff₀ hM (by positivity : (0 : ℝ) < n + 1)).mpr
  have h := v.approxMultiplicity_bound n
  nlinarith [abs_nonneg (v.approxCorrection n), Nat.cast_nonneg (α := ℝ) n]

theorem ExtendedInitial.approxCorrection_div_tendsto_zero {b : ℝ} (v : ExtendedInitial b) :
    Tendsto (fun n => |v.approxCorrection n| / (v.approxMultiplicity n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (v.approxCorrection_div_le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem ExtendedInitial.approxCorrection_sq_div_tendsto_zero {b : ℝ} (v : ExtendedInitial b) :
    Tendsto (fun n => v.approxCorrection n ^ 2 / (v.approxMultiplicity n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (v.approxCorrection_sq_div_le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem ExtendedInitial.approxSymmetricAtom_nonneg {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    0 ≤ v.approxSymmetricAtom n := Real.sqrt_nonneg _

theorem ExtendedInitial.approxSymmetricAtom_sq {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    v.approxSymmetricAtom n ^ 2 = v.gamma2 / (2 * ((n : ℝ) + 1)) := by
  exact Real.sq_sqrt (div_nonneg v.gamma2_nonneg (by positivity))

theorem ExtendedInitial.approxSymmetricAtom_tendsto_zero {b : ℝ} (v : ExtendedInitial b) :
    Tendsto v.approxSymmetricAtom atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => v.gamma2 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (v.gamma2 / 2)
    simpa only [mul_zero] using h.congr (fun n => by
      field_simp)
  unfold approxSymmetricAtom
  simpa only [Real.sqrt_zero] using ht.sqrt

/-- Common upper bound for all extra atoms in the rearrangement argument. -/
def ExtendedInitial.approxExtraBound {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : ℝ :=
  max (|v.approxCorrection n| / (v.approxMultiplicity n : ℝ)) (v.approxSymmetricAtom n)

theorem ExtendedInitial.approxExtraBound_nonneg {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    0 ≤ v.approxExtraBound n :=
  (v.approxSymmetricAtom_nonneg n).trans (le_max_right _ _)

theorem ExtendedInitial.approxExtraBound_tendsto_zero {b : ℝ} (v : ExtendedInitial b) :
    Tendsto v.approxExtraBound atTop (𝓝 0) := by
  unfold approxExtraBound
  simpa only [max_self] using
    v.approxCorrection_div_tendsto_zero.max v.approxSymmetricAtom_tendsto_zero

/-- Extra positive reciprocal coordinates in the source construction. -/
def ExtendedInitial.approxPosExtras {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : Multiset ℝ :=
  Multiset.replicate (v.approxMultiplicity n)
      (max (v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ)) +
    Multiset.replicate (n + 1) (v.approxSymmetricAtom n)

/-- Extra negative reciprocal coordinates in the source construction. -/
def ExtendedInitial.approxNegExtras {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : Multiset ℝ :=
  Multiset.replicate (v.approxMultiplicity n)
      (max (-v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ)) +
    Multiset.replicate (n + 1) (v.approxSymmetricAtom n)

private theorem max_correction_le_abs (c : ℝ) : max c 0 ≤ |c| :=
  max_le (le_abs_self _) (abs_nonneg _)

private theorem max_neg_correction_le_abs (c : ℝ) : max (-c) 0 ≤ |c| := by
  simpa only [abs_neg] using max_correction_le_abs (-c)

theorem ExtendedInitial.approxPosExtras_bounds {b : ℝ} (v : ExtendedInitial b) (n : ℕ)
    {x : ℝ} (hx : x ∈ v.approxPosExtras n) : 0 ≤ x ∧ x ≤ v.approxExtraBound n := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · have heq : x = max (v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ) :=
      (Multiset.mem_replicate.mp hx).2
    subst x
    refine ⟨div_nonneg (le_max_right _ _) (Nat.cast_nonneg _), ?_⟩
    exact (div_le_div_of_nonneg_right (max_correction_le_abs _) (Nat.cast_nonneg _)).trans (le_max_left _ _)
  · have heq : x = v.approxSymmetricAtom n := (Multiset.mem_replicate.mp hx).2
    subst x
    exact ⟨v.approxSymmetricAtom_nonneg n, le_max_right _ _⟩

theorem ExtendedInitial.approxNegExtras_bounds {b : ℝ} (v : ExtendedInitial b) (n : ℕ)
    {x : ℝ} (hx : x ∈ v.approxNegExtras n) : 0 ≤ x ∧ x ≤ v.approxExtraBound n := by
  rcases Multiset.mem_add.mp hx with hx | hx
  · have heq : x = max (-v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ) :=
      (Multiset.mem_replicate.mp hx).2
    subst x
    refine ⟨div_nonneg (le_max_right _ _) (Nat.cast_nonneg _), ?_⟩
    exact (div_le_div_of_nonneg_right (max_neg_correction_le_abs _) (Nat.cast_nonneg _)).trans (le_max_left _ _)
  · have heq : x = v.approxSymmetricAtom n := (Multiset.mem_replicate.mp hx).2
    subst x
    exact ⟨v.approxSymmetricAtom_nonneg n, le_max_right _ _⟩

/-- Positive source multiset, including its retained prefix. -/
def ExtendedInitial.approxPosMultiset {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : Multiset ℝ :=
  (Multiset.range (n + 1)).map v.posTail.value + v.approxPosExtras n

/-- Negative source multiset, including its retained prefix. -/
def ExtendedInitial.approxNegMultiset {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : Multiset ℝ :=
  (Multiset.range (n + 1)).map v.negTail.value + v.approxNegExtras n

theorem ExtendedInitial.approxPosMultiset_nonneg {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    ∀ x ∈ v.approxPosMultiset n, 0 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    exact v.posTail.nonneg j
  · exact (v.approxPosExtras_bounds n hx).1

theorem ExtendedInitial.approxNegMultiset_nonneg {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    ∀ x ∈ v.approxNegMultiset n, 0 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    exact v.negTail.nonneg j
  · exact (v.approxNegExtras_bounds n hx).1

/-- Both source multisets eventually satisfy the original reciprocal cutoff. -/
def ExtendedInitial.approxAdmissible {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : Prop :=
  (∀ x ∈ v.approxPosMultiset n, x < b⁻¹) ∧
    (∀ x ∈ v.approxNegMultiset n, x < b⁻¹)

theorem ExtendedInitial.eventually_approxAdmissible {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) :
    ∀ᶠ n in atTop, v.approxAdmissible n := by
  filter_upwards [v.approxExtraBound_tendsto_zero.eventually_lt_const (inv_pos.mpr hb)] with n hn
  constructor
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (v.posTail.ordered (Nat.zero_le j)).trans_lt v.posTail.belowCutoff
    · exact (v.approxPosExtras_bounds n hx).2.trans_lt hn
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (v.negTail.ordered (Nat.zero_le j)).trans_lt v.negTail.belowCutoff
    · exact (v.approxNegExtras_bounds n hx).2.trans_lt hn

private theorem sum_map_nat_prefix (u : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    (((Multiset.range n).map u).map f).sum = ∑ j ∈ range n, f (u j) := by
  rw [Multiset.map_map]
  exact Finset.sum_map_val (range n) (f ∘ u)

theorem ExtendedInitial.sum_map_approxPosMultiset {b : ℝ} (v : ExtendedInitial b)
    (n : ℕ) (f : ℝ → ℝ) :
    ((v.approxPosMultiset n).map f).sum = (∑ j ∈ range (n + 1), f (v.posTail.value j)) +
      (v.approxMultiplicity n : ℝ) * f (max (v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ)) +
      ((n : ℝ) + 1) * f (v.approxSymmetricAtom n) := by
  simp only [approxPosMultiset, Multiset.map_add, Multiset.sum_add, sum_map_nat_prefix,
    approxPosExtras, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

theorem ExtendedInitial.sum_map_approxNegMultiset {b : ℝ} (v : ExtendedInitial b)
    (n : ℕ) (f : ℝ → ℝ) :
    ((v.approxNegMultiset n).map f).sum = (∑ j ∈ range (n + 1), f (v.negTail.value j)) +
      (v.approxMultiplicity n : ℝ) * f (max (-v.approxCorrection n) 0 / (v.approxMultiplicity n : ℝ)) +
      ((n : ℝ) + 1) * f (v.approxSymmetricAtom n) := by
  simp only [approxNegMultiset, Multiset.map_add, Multiset.sum_add, sum_map_nat_prefix,
    approxNegExtras, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

private theorem max_sub_max_neg (c : ℝ) : max c 0 - max (-c) 0 = c := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc, max_eq_right (by linarith : -c ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : c ≤ 0), max_eq_left (by linarith : 0 ≤ -c)]
    ring

private theorem max_sq_add_max_neg_sq (c : ℝ) : (max c 0) ^ 2 + (max (-c) 0) ^ 2 = c ^ 2 := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc, max_eq_right (by linarith : -c ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : c ≤ 0), max_eq_left (by linarith : 0 ≤ -c)]
    ring

/-- The asymmetric block enforces exactly the prescribed reciprocal parameter. -/
theorem ExtendedInitial.approxMultisets_signed_sum {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    (v.approxPosMultiset n).sum - (v.approxNegMultiset n).sum = v.gamma1 := by
  have hp := v.sum_map_approxPosMultiset n id
  have hn := v.sum_map_approxNegMultiset n id
  simp only [id_eq] at hp hn
  rw [Multiset.map_id'] at hp hn
  have hM : (v.approxMultiplicity n : ℝ) ≠ 0 := by exact_mod_cast (v.approxMultiplicity_pos n).ne'
  rw [hp, hn]
  have hdiv (c : ℝ) : (v.approxMultiplicity n : ℝ) * (c / (v.approxMultiplicity n : ℝ)) = c := by
    field_simp
  rw [hdiv, hdiv]
  have hmax := max_sub_max_neg (v.approxCorrection n)
  unfold approxCorrection at hmax ⊢
  linarith

/-- Prefix square mass before the finite correction blocks are attached. -/
def ExtendedInitial.approxPrefixSquares {b : ℝ} (v : ExtendedInitial b) (n : ℕ) : ℝ :=
  (∑ j ∈ range (n + 1), v.posTail.value j ^ 2) +
    (∑ j ∈ range (n + 1), v.negTail.value j ^ 2)

/-- Exact total square mass, the central identity in Proposition 2.22. -/
theorem ExtendedInitial.approxMultisets_square_sum {b : ℝ} (v : ExtendedInitial b) (n : ℕ) :
    ((v.approxPosMultiset n).map (fun x => x ^ 2)).sum +
      ((v.approxNegMultiset n).map (fun x => x ^ 2)).sum =
        v.approxPrefixSquares n + v.approxCorrection n ^ 2 / (v.approxMultiplicity n : ℝ) + v.gamma2 := by
  rw [v.sum_map_approxPosMultiset n (fun x => x ^ 2),
    v.sum_map_approxNegMultiset n (fun x => x ^ 2), v.approxSymmetricAtom_sq n]
  have hM : (v.approxMultiplicity n : ℝ) ≠ 0 := by exact_mod_cast (v.approxMultiplicity_pos n).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmax := max_sq_add_max_neg_sq (v.approxCorrection n)
  unfold approxPrefixSquares
  field_simp
  nlinarith

theorem ExtendedInitial.approxPrefixSquares_tendsto {b : ℝ} (v : ExtendedInitial b) :
    Tendsto v.approxPrefixSquares atTop (𝓝 v.tailSquares) := by
  have hp := v.posTail.squareSummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hn := v.negTail.squareSummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  unfold approxPrefixSquares tailSquares
  exact hp.add hn

theorem ExtendedInitial.approxMultisets_square_sum_tendsto {b : ℝ} (v : ExtendedInitial b) :
    Tendsto (fun n => ((v.approxPosMultiset n).map (fun x => x ^ 2)).sum +
      ((v.approxNegMultiset n).map (fun x => x ^ 2)).sum) atTop (𝓝 v.delta) := by
  have ht := (v.approxPrefixSquares_tendsto.add v.approxCorrection_sq_div_tendsto_zero).add
    (tendsto_const_nhds (x := v.gamma2))
  have heq : v.tailSquares + 0 + v.gamma2 = v.delta := by unfold gamma2; ring
  rw [heq] at ht
  exact ht.congr (fun n => (v.approxMultisets_square_sum n).symm)

theorem ExtendedInitial.approxPosMultiset_coordinate_tendsto {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    Tendsto (fun n => finiteSortedCoordinates (v.approxPosMultiset n) k)
      atTop (𝓝 (v.posTail.value k)) := by
  have hb : ∀ᶠ n in atTop,
      v.posTail.value k ≤ finiteSortedCoordinates (v.approxPosMultiset n) k ∧
      finiteSortedCoordinates (v.approxPosMultiset n) k ≤ max (v.posTail.value k) (v.approxExtraBound n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact finiteSortedCoordinates_prefix_add_bounds v.posTail.ordered v.posTail.nonneg
      (Nat.lt_succ_of_le hn) (v.approxExtraBound_nonneg n) (fun _ hx => v.approxPosExtras_bounds n hx)
  have hup : Tendsto (fun n => max (v.posTail.value k) (v.approxExtraBound n)) atTop
      (𝓝 (v.posTail.value k)) := by
    simpa only [max_eq_left (v.posTail.nonneg k)] using
      (tendsto_const_nhds.max v.approxExtraBound_tendsto_zero :
        Tendsto (fun n => max (v.posTail.value k) (v.approxExtraBound n)) atTop (𝓝 (max (v.posTail.value k) 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem ExtendedInitial.approxNegMultiset_coordinate_tendsto {b : ℝ} (v : ExtendedInitial b) (k : ℕ) :
    Tendsto (fun n => finiteSortedCoordinates (v.approxNegMultiset n) k)
      atTop (𝓝 (v.negTail.value k)) := by
  have hb : ∀ᶠ n in atTop,
      v.negTail.value k ≤ finiteSortedCoordinates (v.approxNegMultiset n) k ∧
      finiteSortedCoordinates (v.approxNegMultiset n) k ≤ max (v.negTail.value k) (v.approxExtraBound n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact finiteSortedCoordinates_prefix_add_bounds v.negTail.ordered v.negTail.nonneg
      (Nat.lt_succ_of_le hn) (v.approxExtraBound_nonneg n) (fun _ hx => v.approxNegExtras_bounds n hx)
  have hup : Tendsto (fun n => max (v.negTail.value k) (v.approxExtraBound n)) atTop
      (𝓝 (v.negTail.value k)) := by
    simpa only [max_eq_left (v.negTail.nonneg k)] using
      (tendsto_const_nhds.max v.approxExtraBound_tendsto_zero :
        Tendsto (fun n => max (v.negTail.value k) (v.approxExtraBound n)) atTop (𝓝 (max (v.negTail.value k) 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

 
def ExtendedInitial.withFiniteTails {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b)
    (p q : Multiset ℝ) (hp : ∀ x ∈ p, 0 ≤ x) (hq : ∀ x ∈ q, 0 ≤ x)
    (hpc : ∀ x ∈ p, x < b⁻¹) (hqc : ∀ x ∈ q, x < b⁻¹) (r : ℝ) : ExtendedInitial b where
  posTail := ReciprocalTail.ofMultiset hb p hp hpc
  negTail := ReciprocalTail.ofMultiset hb q hq hqc
  posInner := v.posInner
  negInner := v.negInner
  zeroConvention := v.zeroConvention
  gamma1 := r
  delta := (p.map (fun x => x ^ 2)).sum + (q.map (fun x => x ^ 2)).sum
  squareBound := by
    rw [ReciprocalTail.ofMultiset_tsum_sq, ReciprocalTail.ofMultiset_tsum_sq]

@[simp] theorem ExtendedInitial.withFiniteTails_gamma2 {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b)
    (p q : Multiset ℝ) (hp : ∀ x ∈ p, 0 ≤ x) (hq : ∀ x ∈ q, 0 ≤ x)
    (hpc : ∀ x ∈ p, x < b⁻¹) (hqc : ∀ x ∈ q, x < b⁻¹) (r : ℝ) :
    (v.withFiniteTails hb p q hp hq hpc hqc r).gamma2 = 0 := by
  unfold gamma2 tailSquares
  change _ - ((∑' j, (ReciprocalTail.ofMultiset hb p hp hpc).value j ^ 2) +
    (∑' j, (ReciprocalTail.ofMultiset hb q hq hqc).value j ^ 2)) = 0
  rw [ReciprocalTail.ofMultiset_tsum_sq, ReciprocalTail.ofMultiset_tsum_sq]
  exact sub_self _

/-- The source formula at every admissible index. -/
def ExtendedInitial.sourceFiniteApproximation {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b)
    (n : ℕ) (hn : v.approxAdmissible n) : ExtendedInitial b :=
  v.withFiniteTails hb (v.approxPosMultiset n) (v.approxNegMultiset n)
    (v.approxPosMultiset_nonneg n) (v.approxNegMultiset_nonneg n) hn.1 hn.2 v.gamma1

/-- A harmless initial fallback with the same inner roots and zero reciprocal parameter. -/
def ExtendedInitial.zeroFiniteApproximation {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) : ExtendedInitial b :=
  v.withFiniteTails hb 0 0 (by simp) (by simp) (by simp) (by simp) 0

/-- A total sequence; the source discards the finitely many indices before admissibility. -/
def ExtendedInitial.finiteApproximation {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    ExtendedInitial b :=
  if hn : v.approxAdmissible n then v.sourceFiniteApproximation hb n hn else v.zeroFiniteApproximation hb

@[simp] theorem ExtendedInitial.finiteApproximation_posInner {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (v.finiteApproximation hb n).posInner = v.posInner := by
  unfold finiteApproximation
  split_ifs <;> rfl

@[simp] theorem ExtendedInitial.finiteApproximation_negInner {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (v.finiteApproximation hb n).negInner = v.negInner := by
  unfold finiteApproximation
  split_ifs <;> rfl

@[simp] theorem ExtendedInitial.finiteApproximation_gamma2 {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (v.finiteApproximation hb n).gamma2 = 0 := by
  unfold finiteApproximation
  split_ifs <;> simp only [sourceFiniteApproximation, zeroFiniteApproximation, withFiniteTails_gamma2]

/-- Every selected approximant has finite reciprocal support, including early fallback indices. -/
theorem ExtendedInitial.finiteApproximation_eventually_zero {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (∀ᶠ j in atTop, (v.finiteApproximation hb n).posTail.value j = 0) ∧
      (∀ᶠ j in atTop, (v.finiteApproximation hb n).negTail.value j = 0) := by
  unfold finiteApproximation
  split_ifs with hn
  · exact ⟨ReciprocalTail.ofMultiset_eventually_zero hb (v.approxPosMultiset n)
      (v.approxPosMultiset_nonneg n) hn.1,
      ReciprocalTail.ofMultiset_eventually_zero hb (v.approxNegMultiset n)
      (v.approxNegMultiset_nonneg n) hn.2⟩
  · exact ⟨ReciprocalTail.ofMultiset_eventually_zero hb 0 (by simp) (by simp),
      ReciprocalTail.ofMultiset_eventually_zero hb 0 (by simp) (by simp)⟩

private theorem tsum_finiteSortedCoordinates_id (s : Multiset ℝ) :
    (∑' j, finiteSortedCoordinates s j) = s.sum := by
  simpa only [id_eq, Multiset.map_id'] using tsum_finiteSortedCoordinates s id rfl

/-- Each finite approximant has exactly its prescribed signed reciprocal sum. -/
theorem ExtendedInitial.finiteApproximation_signed_sum {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (∑' j, (v.finiteApproximation hb n).posTail.value j) -
      (∑' j, (v.finiteApproximation hb n).negTail.value j) = (v.finiteApproximation hb n).gamma1 := by
  unfold finiteApproximation
  split_ifs with hn
  · change (∑' j, finiteSortedCoordinates (v.approxPosMultiset n) j) -
      (∑' j, finiteSortedCoordinates (v.approxNegMultiset n) j) = v.gamma1
    rw [tsum_finiteSortedCoordinates_id, tsum_finiteSortedCoordinates_id]
    exact v.approxMultisets_signed_sum n
  · change (∑' j, finiteSortedCoordinates 0 j) - (∑' j, finiteSortedCoordinates 0 j) = (0 : ℝ)
    exact sub_self _

 
theorem ExtendedInitial.finiteApproximation_converges {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) :
    ExtendedInitial.Converges (v.finiteApproximation hb) v := by
  have had := v.eventually_approxAdmissible hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    apply (v.approxPosMultiset_coordinate_tendsto k).congr'
    filter_upwards [had] with n hn
    simp only [finiteApproximation, dite_eq_left hn]
    rfl
  · intro k
    apply (v.approxNegMultiset_coordinate_tendsto k).congr'
    filter_upwards [had] with n hn
    simp only [finiteApproximation, dite_eq_left hn]
    rfl
  · intro j
    simpa only [finiteApproximation_posInner] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => v.posInner.value j) atTop (𝓝 (v.posInner.value j)))
  · intro j
    simpa only [finiteApproximation_negInner] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => v.negInner.value j) atTop (𝓝 (v.negInner.value j)))
  · exact Eventually.of_forall (fun n => by simp only [finiteApproximation_posInner, finiteApproximation_negInner, and_self])
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => v.gamma1) atTop (𝓝 v.gamma1)).congr'
    filter_upwards [had] with n hn
    simp only [finiteApproximation, dite_eq_left hn]
    rfl
  · apply v.approxMultisets_square_sum_tendsto.congr'
    filter_upwards [had] with n hn
    simp only [finiteApproximation, dite_eq_left hn]
    rfl

/-- The finite root configuration attached to the nth parameter approximant. -/
def ExtendedInitial.finiteApproximationConfiguration {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) : Configuration :=
  (v.finiteApproximation hb n).rootConfiguration

theorem ExtendedInitial.finiteApproximationConfiguration_isFiniteMeasure {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    IsFiniteMeasure (v.finiteApproximationConfiguration hb n).mass := by
  obtain ⟨hp, hn⟩ := v.finiteApproximation_eventually_zero hb n
  exact (v.finiteApproximation hb n).rootMeasure_isFiniteMeasure_of_eventually_zero hp hn

theorem ExtendedInitial.finiteApproximationConfiguration_cutoff {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (v.finiteApproximationConfiguration hb n).Cutoff b :=
  (v.finiteApproximation hb n).rootConfiguration_cutoff hb

theorem ExtendedInitial.finiteApproximation_isEmbedding {b : ℝ}
    (v : ExtendedInitial b) (hb : 0 < b) (n : ℕ) :
    (v.finiteApproximation hb n).IsEmbedding (v.finiteApproximationConfiguration hb n).mass
      (v.finiteApproximation hb n).gamma1 := by
  exact ⟨rfl, rfl, v.finiteApproximation_gamma2 hb n⟩

/-- The deterministic approximation assertion in Proposition 2.22.
The finite Dyson laws and their determinantal limit require the separate process results. -/
theorem exists_finite_root_approximation {b : ℝ} (hb : 0 < b) (v : ExtendedInitial b) :
    ∃ w : ℕ → ExtendedInitial b, ∃ ξ : ℕ → Configuration,
      ExtendedInitial.Converges w v ∧ ∀ n : ℕ,
        IsFiniteMeasure (ξ n).mass ∧ (ξ n).Cutoff b ∧
        (w n).IsEmbedding (ξ n).mass (w n).gamma1 ∧
        (w n).posInner = v.posInner ∧ (w n).negInner = v.negInner ∧
        (∑' j, (w n).posTail.value j) - (∑' j, (w n).negTail.value j) = (w n).gamma1 := by
  refine ⟨v.finiteApproximation hb, v.finiteApproximationConfiguration hb,
    v.finiteApproximation_converges hb, fun n => ?_⟩
  exact ⟨v.finiteApproximationConfiguration_isFiniteMeasure hb n,
    v.finiteApproximationConfiguration_cutoff hb n, v.finiteApproximation_isEmbedding hb n,
    v.finiteApproximation_posInner hb n, v.finiteApproximation_negInner hb n,
    v.finiteApproximation_signed_sum hb n⟩

end
end InfiniteDyson
