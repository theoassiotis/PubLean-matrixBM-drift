module

public import InfiniteDyson.DenseSaddleMapDisplacementAnnuli

/-! Actual finite symmetric root counts and the near-root contribution in
Assiotis–Li v1 (5.20). -/

@[expose] public section


open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical

namespace InfiniteDyson

noncomputable def denseSignedIndices (N : ℕ) : Finset (ℕ × Bool) :=
  (Finset.range N).product Finset.univ

def denseSignedRoot (a : ℕ → ℝ) (p : ℕ × Bool) : ℝ :=
  if p.2 then a (p.1 + 1) else -a (p.1 + 1)

theorem sum_denseSignedRoot {M : Type*} [AddCommMonoid M]
    (a : ℕ → ℝ) (N : ℕ) (F : ℝ → M) :
    (∑ p ∈ denseSignedIndices N, F (denseSignedRoot a p)) =
      ∑ j ∈ Finset.range N, (F (a (j + 1)) + F (-a (j + 1))) := by
  calc
    _ = ∑ j ∈ Finset.range N, ∑ s : Bool, F (denseSignedRoot a (j, s)) :=
      Finset.sum_product _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [denseSignedRoot]

private theorem denseSigned_card_eq (a : ℕ → ℝ) (N : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    (((denseSignedIndices N).filter (fun p => denseSignedRoot a p ∈ A)).card : ℝ≥0∞) =
      densePairRoots a N A := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have he := sum_denseSignedRoot a N (fun r => if r ∈ A then (1 : ℝ≥0∞) else 0)
  refine he.trans ?_
  unfold densePairRoots
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Measure.dirac_apply' _ hA, Set.indicator_apply]

/-- (UC) for the original configuration gives the literal finite signed
cardinal counts used in the annular estimate. -/
theorem denseSigned_radial_card_le {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool}
    {q C : ℝ} (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (N : ℕ) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    (((denseSignedIndices N).filter (fun p => |u - denseSignedRoot a p| ≤ r)).card : ℝ) ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q) := by
  classical
  have hset : ((denseSignedIndices N).filter (fun p => |u - denseSignedRoot a p| ≤ r)) =
      (denseSignedIndices N).filter (fun p => denseSignedRoot a p ∈ Icc (u - r) (u + r)) := by
    ext p
    simp only [Finset.mem_filter, mem_Icc, abs_le]
    constructor <;> rintro ⟨hp,h₁,h₂⟩ <;> refine ⟨hp, ?_, ?_⟩ <;> linarith
  rw [hset]
  have he := congrArg ENNReal.toReal (denseSigned_card_eq a N (Icc (u - r) (u + r)) measurableSet_Icc)
  simp only [ENNReal.toReal_natCast] at he
  have heq : (((denseSignedIndices N).filter (fun p => denseSignedRoot a p ∈ Icc (u - r) (u + r))).card : ℝ) =
      (densePairRoots a N (Icc (u - r) (u + r))).toReal := by
    convert he using 1
    congr 2
    ext p
    simp only [Finset.mem_filter]
  rw [heq]
  have hFin : ξ.mass (Icc (u - r) (u + r)) ≠ ⊤ := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    exact ne_of_lt isCompact_Icc.measure_lt_top
  apply le_trans ?_ (hUpper u r hu hr)
  apply ENNReal.toReal_mono hFin
  rw [hξ]
  exact densePairRoots_le_symmetricRootMeasure a origin N _

/-- Source (5.20), with its height comparison written as an exact premise. -/
theorem exists_denseSaddle_near_sum_bound {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool}
    {q C l : ℝ} (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hC : 0 < C) (hl : 0 < l)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N u v, 1 ≤ u → 0 < v → v ≤ u → l * u ^ (q - 1) ≤ v →
      (∑ p ∈ (denseSignedIndices N).filter (fun p => |denseSignedRoot a p| ≤ 2 * u),
        |u - denseSignedRoot a p| / ((u - denseSignedRoot a p) ^ 2 + v ^ 2)) ≤
          K * u ^ (q - 1) * Real.log (2 + u) := by
  classical
  obtain ⟨K, hK, hBound⟩ := exists_denseMap_near_bound (ι := ℕ × Bool) hq hC hl
  refine ⟨K, hK, ?_⟩
  intro N u v hu hv hvu hlv
  have hb := hBound (denseSignedIndices N) (fun p => |u - denseSignedRoot a p|) u v
    hu hv hvu hlv (fun p _ => abs_nonneg _)
    (fun r hr => denseSigned_radial_card_le hξ hUpper N (zero_le_one.trans hu) hr)
  simp only [sq_abs] at hb
  apply le_trans ?_ hb
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpS, hpU⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
    rw [abs_le] at hpU ⊢
    constructor <;> linarith [hu]
  · intro p hp _
    positivity

/-- The signed-index near sum is the two near contributions of each
positive pair, exactly with the source cutoff `a_j ≤ 2u`. -/
theorem denseSigned_near_sum_eq {a : ℕ → ℝ} (ha : PositiveRootSequence a) (N : ℕ) (u v : ℝ) :
    (∑ p ∈ (denseSignedIndices N).filter (fun p => |denseSignedRoot a p| ≤ 2 * u),
      |u - denseSignedRoot a p| / ((u - denseSignedRoot a p) ^ 2 + v ^ 2)) =
      ∑ j ∈ (Finset.range N).filter (fun j => a (j + 1) ≤ 2 * u),
        (|u - a (j + 1)| / ((u - a (j + 1)) ^ 2 + v ^ 2) +
          |u + a (j + 1)| / ((u + a (j + 1)) ^ 2 + v ^ 2)) := by
  classical
  rw [Finset.sum_filter]
  change (∑ p ∈ denseSignedIndices N, (fun r : ℝ =>
    if |r| ≤ 2 * u then |u - r| / ((u - r) ^ 2 + v ^ 2) else 0) (denseSignedRoot a p)) = _
  rw [sum_denseSignedRoot a N (fun r : ℝ =>
    if |r| ≤ 2 * u then |u - r| / ((u - r) ^ 2 + v ^ 2) else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [abs_neg, abs_of_pos (ha.1 _ (Nat.succ_pos j)), sub_neg_eq_add]
  split_ifs <;> simp

end InfiniteDyson
