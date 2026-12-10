module

public import InfiniteDyson.DenseSaddlePositiveDomain

/-! The right endpoint of the positive tail contour in Assiotis–Li v1,
§5.5. Above the last root the real resolvent has no poles. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace InfiniteDyson

private theorem densePair_dist_pos_of_above {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N j : ℕ} (hj : j ∈ Finset.range N) {u : ℝ} (hu : a N < u) :
    0 < u - a (j + 1) ∧ 0 < u + a (j + 1) := by
  have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
  have hjPos := ha.1 (j + 1) (by omega)
  have hBound := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1) (by omega : 1 ≤ N) hjN
  exact ⟨by linarith, by linarith⟩

theorem continuousOn_denseSaddleResolvent_two_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) (N : ℕ) (v : ℝ) :
    ContinuousOn (fun u => denseSaddleResolvent a N 2 u v) (Ioi (a N)) := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  apply continuousOn_finsetSum
  intro j hj
  have hTerm (b : ℝ) (hb : ∀ u ∈ Ioi (a N), 0 < u - b) :
      ContinuousOn (fun u : ℝ => ((u - b) ^ 2 + v ^ 2)⁻¹) (Ioi (a N)) := by
    have hc : Continuous (fun u : ℝ => (u - b) ^ 2 + v ^ 2) := by fun_prop
    apply hc.continuousOn.inv₀
    intro u hu
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hb u hu)) (sq_nonneg _)).ne'
  apply (hTerm _ (fun _ hu => (densePair_dist_pos_of_above ha hj hu).1)).add
  simpa only [sub_neg_eq_add] using hTerm (-a (j + 1)) (fun u hu => by
    rw [sub_neg_eq_add]
    exact (densePair_dist_pos_of_above ha hj hu).2)

theorem strictAntiOn_denseSaddleResolvent_two_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {N : ℕ} (hN : 1 ≤ N) (v : ℝ) :
    StrictAntiOn (fun u => denseSaddleResolvent a N 2 u v) (Ioi (a N)) := by
  intro u hu w hw huw
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ (fun j hj => ?_)
  have hp := densePair_dist_pos_of_above ha hj hu
  have hq := densePair_dist_pos_of_above ha hj hw
  have hTerm {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : b < c) :
      (c ^ 2 + v ^ 2)⁻¹ < (b ^ 2 + v ^ 2)⁻¹ := by
    apply (inv_lt_inv₀ (by positivity) (by positivity)).2
    exact add_lt_add_left (pow_lt_pow_left₀ hbc hb.le two_ne_zero) _
  exact add_lt_add (hTerm hp.1 hq.1 (sub_lt_sub_right huw _))
    (hTerm hp.2 hq.2 (add_lt_add_left huw _))

theorem denseSaddleResolvent_zero_rightEdge_le {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} {u : ℝ} (hu : a N < u) :
    denseSaddleResolvent a N 2 u 0 ≤ (2 * (N : ℝ)) * ((u - a N) ^ 2)⁻¹ := by
  have hPos : 0 < u - a N := sub_pos.mpr hu
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hterm (b : ℝ) (hb : u - a N ≤ b) : (b ^ 2)⁻¹ ≤ ((u - a N) ^ 2)⁻¹ := by
    have hB := hPos.trans_le hb
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ hPos.le hb 2)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (((u - a N) ^ 2)⁻¹ + ((u - a N) ^ 2)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
      have haN := ha.1 N (by omega)
      have haj := ha.1 (j + 1) (by omega)
      have hjLe := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1) (by omega : 1 ≤ N) hjN
      exact add_le_add (hterm _ (by linarith)) (hterm _ (by linarith))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem denseSaddleResolvent_zero_rightEdge_ge {a : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (u : ℝ) :
    ((u - a N) ^ 2)⁻¹ ≤ denseSaddleResolvent a N 2 u 0 := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have h := Finset.single_le_sum (f := fun j => (((u - a (j + 1)) ^ 2)⁻¹ +
    ((u + a (j + 1)) ^ 2)⁻¹)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (by omega) : N - 1 ∈ Finset.range N)
  rw [show N - 1 + 1 = N by omega] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h

/-- The positive real tail ends at the unique solution of the zero
height equation strictly to the right of the last positive source. -/
theorem existsUnique_denseSaddleRightEdge {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ∃! R : ℝ, a N < R ∧ t * denseSaddleResolvent a N 2 R 0 = 1 := by
  let l := a N + Real.sqrt t / 2
  let r := max (l + 1) (a N + Real.sqrt (t * (2 * (N : ℝ))) + 1)
  have haL : a N < l := by dsimp only [l]; linarith only [Real.sqrt_pos.2 ht]
  have hlr : l ≤ r := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hr : a N < r := haL.trans_le hlr
  have hLip : (l - a N) ^ 2 = t / 4 := by
    have hEq : l - a N = Real.sqrt t / 2 := by dsimp only [l]; ring
    rw [hEq, div_pow, Real.sq_sqrt ht.le]
    norm_num
  have hL : 1 < t * denseSaddleResolvent a N 2 l 0 := by
    have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_zero_rightEdge_ge (a := a) hN l) ht.le
    apply lt_of_lt_of_le _ h
    rw [hLip, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    linarith
  have hRight : Real.sqrt (t * (2 * (N : ℝ))) < r - a N := by
    have h := (le_max_right (l + 1) (a N + Real.sqrt (t * (2 * (N : ℝ))) + 1))
    change a N + Real.sqrt (t * (2 * (N : ℝ))) + 1 ≤ r at h
    linarith
  have hR : t * denseSaddleResolvent a N 2 r 0 < 1 := by
    have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_zero_rightEdge_le ha hr) ht.le
    have hSq := pow_lt_pow_left₀ hRight (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hSq
    apply h.trans_lt
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < (r - a N) ^ 2), one_mul]
    exact hSq
  let f := fun u => t * denseSaddleResolvent a N 2 u 0
  have hF : ContinuousOn f (Icc l r) :=
    ((continuousOn_denseSaddleResolvent_two_rightEdge ha N 0).const_mul t).mono
      (fun x hx => haL.trans_le hx.1)
  have hBetween : (1 : ℝ) ∈ Icc (f r) (f l) := ⟨hR.le, hL.le⟩
  obtain ⟨R, hR, he⟩ := intermediate_value_Icc' hlr hF hBetween
  have hPos : a N < R := haL.trans_le hR.1
  have hAnti : StrictAntiOn f (Ioi (a N)) := fun _ hu _ hw huw =>
    mul_lt_mul_of_pos_left (strictAntiOn_denseSaddleResolvent_two_rightEdge ha hN 0 hu hw huw) ht
  exact ⟨R, ⟨hPos, he⟩, fun x hx => hAnti.injOn hx.1 hPos (hx.2.trans he.symm)⟩

end InfiniteDyson
