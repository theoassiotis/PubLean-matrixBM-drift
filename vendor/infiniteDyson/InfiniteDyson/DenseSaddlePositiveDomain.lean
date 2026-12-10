module

public import InfiniteDyson.DenseSaddleTailGaps

/-! The real trace of the finite saddle superlevel domain in §5.5.
Testing at positive heights represents the infinite value at a real
source without introducing a totalized real division by zero. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace InfiniteDyson

def denseSaddlePositiveDomain (a : ℕ → ℝ) (N : ℕ) (t : ℝ) : Set ℝ :=
  {u | ∃ v : ℝ, 0 < v ∧ 1 < t * denseSaddleResolvent a N 2 u v}

theorem continuous_denseSaddleResolvent_two_abscissa (a : ℕ → ℝ) (N : ℕ)
    {v : ℝ} (hv : 0 < v) : Continuous (fun u => denseSaddleResolvent a N 2 u v) := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  apply continuous_finsetSum
  intro j _
  have hTerm (b : ℝ) : Continuous (fun u : ℝ => ((u - b) ^ 2 + v ^ 2)⁻¹) := by
    have hc : Continuous (fun u : ℝ => (u - b) ^ 2 + v ^ 2) := by fun_prop
    exact hc.inv₀ fun u => (add_pos_of_nonneg_of_pos (sq_nonneg (u - b)) (sq_pos_of_pos hv)).ne'
  exact (hTerm _).add (by simpa only [sub_neg_eq_add] using hTerm (-a (j + 1)))

theorem isOpen_denseSaddlePositiveDomain (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    IsOpen (denseSaddlePositiveDomain a N t) := by
  rw [show denseSaddlePositiveDomain a N t =
      ⋃ v : Ioi (0 : ℝ), {u | 1 < t * denseSaddleResolvent a N 2 u v} by
      ext u
      simp only [denseSaddlePositiveDomain, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨v, hv, hh⟩ => ⟨⟨v, hv⟩, hh⟩, fun ⟨v, hh⟩ => ⟨v, v.property, hh⟩⟩]
  exact isOpen_iUnion fun v => isOpen_lt continuous_const
    ((continuous_denseSaddleResolvent_two_abscissa a N v.property).const_mul t)

theorem denseSaddleResolvent_two_le_card (a : ℕ → ℝ) (N : ℕ) (u : ℝ)
    {v : ℝ} (hv : 0 < v) : denseSaddleResolvent a N 2 u v ≤ (2 * (N : ℝ)) * (v ^ 2)⁻¹ := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  have hterm (b : ℝ) : (b ^ 2 + v ^ 2)⁻¹ ≤ (v ^ 2)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    linarith only [sq_nonneg b]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((v ^ 2)⁻¹ + (v ^ 2)⁻¹) :=
      Finset.sum_le_sum fun j _ => add_le_add (hterm _) (hterm _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem existsUnique_denseSaddleHeight_of_positiveDomain {a : ℕ → ℝ} {N : ℕ} {t u : ℝ}
    (hN : 1 ≤ N) (ht : 0 < t) (hu : u ∈ denseSaddlePositiveDomain a N t) :
    ∃! v : ℝ, 0 < v ∧ t * denseSaddleResolvent a N 2 u v = 1 := by
  obtain ⟨l, hl, hLower⟩ := hu
  let r := max (l + 1) (Real.sqrt (t * (2 * (N : ℝ))) + 1)
  have hlr : l ≤ r := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hr : 0 < r := hl.trans_le hlr
  have hs : Real.sqrt (t * (2 * (N : ℝ))) < r :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hR : t * denseSaddleResolvent a N 2 u r < 1 := by
    have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_two_le_card a N u hr) ht.le
    have hSq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hSq
    have hI : t * ((2 * (N : ℝ)) * (r ^ 2)⁻¹) < 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < r ^ 2), one_mul]
      exact hSq
    exact h.trans_lt hI
  let f := fun v => t * denseSaddleResolvent a N 2 u v
  have hCont : ContinuousOn f (Icc l r) :=
    ((continuousOn_denseSaddleResolvent_two a N u).const_mul t).mono
      (fun v hv => hl.trans_le hv.1)
  have hBetween : (1 : ℝ) ∈ Icc (f r) (f l) := ⟨hR.le, hLower.le⟩
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hlr hCont hBetween
  have hvPos : 0 < v := hl.trans_le hv.1
  have hAnti : StrictAntiOn f (Ioi 0) := fun v hv w hw hvw =>
    mul_lt_mul_of_pos_left (strictAntiOn_denseSaddleResolvent_two a hN u hv hw hvw) ht
  exact ⟨v, ⟨hvPos, he⟩, fun w hw => hAnti.injOn hw.1 hvPos (hw.2.trans he.symm)⟩

theorem denseSaddleResolvent_two_ge_root {a : ℕ → ℝ} {N j : ℕ}
    (hj : j ∈ Finset.range N) (u v : ℝ) :
    ((u - a (j + 1)) ^ 2 + v ^ 2)⁻¹ ≤ denseSaddleResolvent a N 2 u v := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((u + a (j + 1)) ^ 2 + v ^ 2)⁻¹)).trans
    (Finset.single_le_sum (f := fun k => ((u - a (k + 1)) ^ 2 + v ^ 2)⁻¹ +
      ((u + a (k + 1)) ^ 2 + v ^ 2)⁻¹) (fun _ _ => by positivity) hj)

/-- A real point within distance `sqrt t` of a root is in the real
trace. This is also valid at a source, through a positive test height. -/
theorem mem_denseSaddlePositiveDomain_of_near_root {a : ℕ → ℝ} {N j : ℕ} {t u : ℝ}
    (hj : j ∈ Finset.range N) (ht : 0 < t) (hu : |u - a (j + 1)| < Real.sqrt t) :
    u ∈ denseSaddlePositiveDomain a N t := by
  have hgap := pow_lt_pow_left₀ hu (abs_nonneg _) two_ne_zero
  rw [sq_abs, Real.sq_sqrt ht.le] at hgap
  let v := Real.sqrt ((t - (u - a (j + 1)) ^ 2) / 2)
  have hArg : 0 < (t - (u - a (j + 1)) ^ 2) / 2 := by linarith
  have hv : 0 < v := Real.sqrt_pos.2 hArg
  have hSq : v ^ 2 = (t - (u - a (j + 1)) ^ 2) / 2 := Real.sq_sqrt hArg.le
  refine ⟨v, hv, ?_⟩
  have hTerm := denseSaddleResolvent_two_ge_root (a := a) hj u v
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hTerm ht.le)
  rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity), one_mul, hSq]
  linarith only [hgap]

theorem exists_dense_positive_gap_of_mem_Icc {a : ℕ → ℝ}
    {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) {u : ℝ} (hu : u ∈ Icc (a m) (a N)) :
    ∃ n : ℕ, m ≤ n ∧ n < N ∧ u ∈ Icc (a n) (a (n + 1)) := by
  have hExists : ∃ n : ℕ, m ≤ n ∧ u ≤ a (n + 1) := by
    use N - 1
    have hEq : N - 1 + 1 = N := by omega
    exact ⟨by omega, hEq ▸ hu.2⟩
  let n := Nat.find hExists
  have hn := Nat.find_spec hExists
  have hnN : n ≤ N - 1 := Nat.find_min' hExists (by
    have hEq : N - 1 + 1 = N := by omega
    exact ⟨by omega, by rw [hEq]; exact hu.2⟩)
  have hleft : a n ≤ u := by
    by_cases he : n = m
    · simpa only [he] using hu.1
    · by_contra! hlt
      have hEq : n - 1 + 1 = n := by omega
      apply (Nat.find_min hExists (m := n - 1) (by omega))
      exact ⟨by omega, by rw [hEq]; exact hlt.le⟩
  exact ⟨n, hn.1, by omega, hleft, hn.2⟩

theorem exists_near_finite_root_of_small_gaps {a : ℕ → ℝ}
    {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    {r : ℝ} (hGap : ∀ n ≥ m, a (n + 1) - a n < 2 * r)
    {u : ℝ} (hu : u ∈ Icc (a m) (a N)) :
    ∃ j ∈ Finset.range N, |u - a (j + 1)| < r := by
  obtain ⟨n, hn, hnN, hu⟩ := exists_dense_positive_gap_of_mem_Icc hm hN hu
  have hwidth := hGap n hn
  by_cases h : u - a n < r
  · refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show n - 1 + 1 = n by omega, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact h
  · refine ⟨n, Finset.mem_range.mpr hnN, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith only [h, hwidth]

/-- The entire late positive real interval lies inside the saddle
domain. The closest endpoint has distance below `sqrt t` on each
gap of width less than `2 sqrt t`, as in (5.11). -/
theorem Icc_subset_denseSaddlePositiveDomain_of_small_gaps {a : ℕ → ℝ}
    {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    {t : ℝ} (ht : 0 < t)
    (hGap : ∀ n ≥ m, a (n + 1) - a n < 2 * Real.sqrt t) :
    Icc (a m) (a N) ⊆ denseSaddlePositiveDomain a N t := by
  intro u hu
  obtain ⟨j, hj, hnear⟩ := exists_near_finite_root_of_small_gaps hm hN hGap hu
  exact mem_denseSaddlePositiveDomain_of_near_root hj ht hnear

end InfiniteDyson
