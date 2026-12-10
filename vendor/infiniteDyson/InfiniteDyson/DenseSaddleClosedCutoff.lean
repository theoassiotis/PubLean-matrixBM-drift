module

public import InfiniteDyson.DenseSaddleTruncations
public import InfiniteDyson.RestartSymmetricData

/-! The finite pair truncations in §5 agree with the literal closed
spatial restrictions in §6, including the optional origin atom and the
case of no positive roots in the window. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology

namespace InfiniteDyson

noncomputable def denseRootsWithOrigin (a : ℕ → ℝ) (origin : Bool) (N : ℕ) : Measure ℝ :=
  (if origin then Measure.dirac 0 else 0) + densePairRoots a N

theorem restrict_symmetricRootMeasure_eq_denseRootsWithOrigin {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) (origin : Bool) {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hIn : ∀ n, 1 ≤ n → n ≤ N → a n ≤ L)
    (hOut : ∀ n, N < n → L < a n) :
    (symmetricRootMeasure origin a).restrict (Icc (-L) L) = denseRootsWithOrigin a origin N := by
  classical
  let W := Icc (-L) L
  have hW : MeasurableSet W := measurableSet_Icc
  have h0 : (0 : ℝ) ∈ W := ⟨by linarith, hL⟩
  have hDirac (A : Set ℝ) (hA : MeasurableSet A) (x : ℝ) (hx : x ∈ W) :
      Measure.dirac x (A ∩ W) = Measure.dirac x A := by
    rw [Measure.dirac_apply' _ (hA.inter hW), Measure.dirac_apply' _ hA]
    by_cases h : x ∈ A
    · rw [indicator_of_mem (show x ∈ A ∩ W from ⟨h, hx⟩), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hh : x ∈ A ∩ W => h hh.1), indicator_of_notMem h]
  have hEq (A : Set ℝ) (hA : MeasurableSet A) :
      (symmetricRootMeasure origin a).restrict W A = denseRootsWithOrigin a origin N A := by
    rw [Measure.restrict_apply hA, symmetricRootMeasure, denseRootsWithOrigin,
      Measure.add_apply, Measure.sum_apply _ (hA.inter hW), Measure.add_apply]
    have hPart (j : ℕ) (hj : j ∈ Finset.range N) :
        (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) (A ∩ W) =
        (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) A := by
      have hp := ha.1 (j + 1) (by omega)
      have hi := hIn (j + 1) (by omega) (Finset.mem_range.mp hj)
      have hPlus : a (j + 1) ∈ W := ⟨by linarith, hi⟩
      have hMinus : -a (j + 1) ∈ W := ⟨by linarith, by linarith⟩
      simp only [Measure.add_apply, hDirac A hA _ hPlus, hDirac A hA _ hMinus]
    have hTail (j : ℕ) (hj : j ∉ Finset.range N) :
        (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) (A ∩ W) = 0 := by
      have hjN : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
      have ho := hOut (j + 1) (by omega)
      have hPlus : a (j + 1) ∉ W := fun h => (not_le_of_gt ho) h.2
      have hMinus : -a (j + 1) ∉ W := fun h => (not_le_of_gt (neg_lt_neg ho)) h.1
      simp [Measure.add_apply, Measure.dirac_apply, hPlus, hMinus]
    rw [tsum_eq_sum (s := Finset.range N) hTail, densePairRoots, Measure.finsetSum_apply]
    rw [Finset.sum_congr rfl hPart]
    cases origin <;> simp [hDirac A hA 0 h0]
  exact Measure.ext hEq

/-- Every finite closed symmetric window is precisely a rank truncation,
and conversely ending at a positive root gives its full first `N` pairs. -/
theorem exists_denseRootsWithOrigin_eq_closed_cutoff {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) (origin : Bool) {L : ℝ} (hL : 0 ≤ L) :
    ∃ N : ℕ, (symmetricRootMeasure origin a).restrict (Icc (-L) L) =
        denseRootsWithOrigin a origin N ∧
      (∀ n, 1 ≤ n → n ≤ N → a n ≤ L) ∧ (∀ n, N < n → L < a n) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ha.2.2.eventually_gt_atTop L)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ L < a n := ⟨max m 1, le_max_right _ _, hm _ (le_max_left _ _)⟩
  let g := Nat.find hex
  have hg : 1 ≤ g ∧ L < a g := Nat.find_spec hex
  let N := g - 1
  have hIn (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : a n ≤ L := by
    by_contra! h
    exact Nat.find_min hex (m := n) (by omega) ⟨hn, h⟩
  have hOut (n : ℕ) (hnN : N < n) : L < a n :=
    hg.2.trans_le (ha.2.1.monotoneOn hg.1 (by omega : 1 ≤ n) (by omega : g ≤ n))
  exact ⟨N, restrict_symmetricRootMeasure_eq_denseRootsWithOrigin ha origin hL hIn hOut, hIn, hOut⟩

theorem restrict_symmetricRootMeasure_at_root {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    (origin : Bool) {N : ℕ} (hN : 1 ≤ N) :
    (symmetricRootMeasure origin a).restrict (Icc (-a N) (a N)) =
      denseRootsWithOrigin a origin N := by
  apply restrict_symmetricRootMeasure_eq_denseRootsWithOrigin ha origin (ha.1 N hN).le
  · exact fun n hn hnN => ha.2.1.monotoneOn hn hN hnN
  · exact fun n hn => ha.2.1 hN (by omega : 1 ≤ n) hn

theorem denseRootsWithOrigin_apply_univ (a : ℕ → ℝ) (origin : Bool) (N : ℕ) :
    denseRootsWithOrigin a origin N univ = (2 * (N : ℝ≥0∞)) + (if origin then 1 else 0) := by
  have hMass : densePairRoots a N univ = (2 * (N : ℝ≥0∞)) := by
    simp [densePairRoots, Measure.finsetSum_apply, Measure.add_apply, nsmul_eq_mul, mul_comm]
    rw [mul_two]
  cases origin <;> simp [denseRootsWithOrigin, Measure.add_apply, hMass, add_comm]

/-- The upper count at the origin controls the actual rank of the row
through its rightmost positive source, as in (5.8). -/
theorem denseRootRank_le_of_upper_count {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hUpper : ∀ u s : ℝ, 0 ≤ u → 0 < s → (ξ.mass (Icc (u - s) (u + s))).toReal ≤
      C * (1 + s * (1 + u) ^ (q - 1) + s ^ q)) {N : ℕ} (hN : 1 ≤ N) :
    2 * (N : ℝ) + (if origin then 1 else 0) ≤ C * (1 + a N + a N ^ q) := by
  have hMass : ξ.mass (Icc (-a N) (a N)) = (2 * (N : ℝ≥0∞)) + (if origin then 1 else 0) := by
    rw [hξ, ← Measure.restrict_apply_univ, restrict_symmetricRootMeasure_at_root ha origin hN,
      denseRootsWithOrigin_apply_univ]
  have h := hUpper 0 (a N) le_rfl (ha.1 N hN)
  rw [zero_sub, zero_add, hMass] at h
  cases origin
  · simpa [ENNReal.toReal_mul] using h
  · change (2 * (N : ℝ≥0∞) + 1).toReal ≤ _ at h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (by simp)) (by simp),
      ENNReal.toReal_mul] at h
    simpa using h

theorem Configuration.simple_of_symmetric_positive_roots {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} (ha : PositiveRootSequence a) (hξ : ξ.mass = symmetricRootMeasure origin a) :
    ξ.Simple := by
  intro x
  classical
  let p (j : ℕ) := (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) {x}
  have hPart (j : ℕ) : p j = (if a (j + 1) = x then 1 else 0) +
      (if -a (j + 1) = x then 1 else 0) := by
    simp [p, Measure.add_apply, Measure.dirac_apply, Set.indicator_apply]
  have hPos (j : ℕ) : 0 < a (j + 1) := ha.1 _ (by omega)
  have hSingle (j : ℕ) : p j ≤ 1 := by
    rw [hPart]
    split_ifs with hp hm hm <;> try simp
    linarith only [hPos j, hp, hm]
  have hOff (j : ℕ) (hj : a (j + 1) ≠ |x|) : p j = 0 := by
    rw [hPart]
    have hp : a (j + 1) ≠ x := fun h => hj (by rw [← h, abs_of_pos (hPos j)])
    have hm : -a (j + 1) ≠ x := fun h => hj (by rw [← h, abs_neg, abs_of_pos (hPos j)])
    simp only [hp, hm, ↓reduceIte, add_zero]
  rw [hξ, symmetricRootMeasure, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton x)]
  change (if origin then Measure.dirac 0 else 0) {x} + ∑' j, p j ≤ 1
  by_cases hzero : x = 0
  · subst x
    have hp : ∀ j, p j = 0 := fun j => hOff j (by rw [abs_zero]; exact (hPos j).ne')
    simp only [hp, tsum_zero, add_zero]
    cases origin <;> simp [Measure.dirac_apply]
  · have ho : (if origin then Measure.dirac 0 else 0) {x} = 0 := by
      cases origin <;> simp [Measure.dirac_apply, Set.indicator_apply, Ne.symm hzero]
    rw [ho, zero_add]
    by_cases he : ∃ j : ℕ, a (j + 1) = |x|
    · obtain ⟨j, hj⟩ := he
      rw [tsum_eq_single j (fun k hk => hOff k (fun h => hk (by
        have haEq := ha.2.1.injOn (by omega : 1 ≤ k + 1) (by omega : 1 ≤ j + 1) (h.trans hj.symm)
        omega)))]
      exact hSingle j
    · push Not at he
      simp only [fun j => hOff j (he j), tsum_zero, zero_le]

end InfiniteDyson
