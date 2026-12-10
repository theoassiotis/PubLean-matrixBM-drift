module

public import InfiniteDyson.DenseSaddleRightEdge

/-! The connected positive real trace used in the contour deformation
of Assiotis–Li v1, §5.5. The cut is fixed before the finite cutoff. -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace InfiniteDyson

theorem continuous_denseSaddleResolvent_two_height_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {N : ℕ} {u : ℝ} (hu : a N < u) :
    Continuous (denseSaddleResolvent a N 2 u) := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  apply continuous_finsetSum
  intro j hj
  have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
  have hjPos := ha.1 (j + 1) (by omega)
  have hBound := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1) (by omega : 1 ≤ N) hjN
  have hTerm (b : ℝ) (hb : 0 < b) : Continuous (fun v : ℝ => (b ^ 2 + v ^ 2)⁻¹) := by
    have hc : Continuous (fun v : ℝ => b ^ 2 + v ^ 2) := by fun_prop
    exact hc.inv₀ fun v => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (sq_nonneg v)).ne'
  exact (hTerm _ (by linarith)).add (hTerm _ (by linarith))

theorem denseSaddleResolvent_two_height_lt_zero_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {N : ℕ} (hN : 1 ≤ N) {u v : ℝ}
    (hu : a N < u) (hv : 0 < v) :
    denseSaddleResolvent a N 2 u v < denseSaddleResolvent a N 2 u 0 := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ (fun j hj => ?_)
  have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
  have hjPos := ha.1 (j + 1) (by omega)
  have hBound := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1) (by omega : 1 ≤ N) hjN
  have hTerm (b : ℝ) (hb : 0 < b) : (b ^ 2 + v ^ 2)⁻¹ < (b ^ 2)⁻¹ := by
    exact (inv_lt_inv₀ (by positivity) (by positivity)).2
      (lt_add_of_pos_right _ (sq_pos_of_pos hv))
  exact add_lt_add (hTerm _ (by linarith)) (hTerm _ (by linarith))

theorem mem_denseSaddlePositiveDomain_iff_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {N : ℕ} (hN : 1 ≤ N) {t u : ℝ}
    (ht : 0 < t) (hu : a N < u) : u ∈ denseSaddlePositiveDomain a N t ↔
      1 < t * denseSaddleResolvent a N 2 u 0 := by
  refine ⟨fun ⟨v, hv, h⟩ => h.trans ?_, fun h => ?_⟩
  · exact mul_lt_mul_of_pos_left (denseSaddleResolvent_two_height_lt_zero_rightEdge ha hN hu hv) ht
  · have hCont : ContinuousAt (fun v => t * denseSaddleResolvent a N 2 u v) 0 :=
      ((continuous_denseSaddleResolvent_two_height_rightEdge ha hu).const_mul t).continuousAt
    have hNear : ∀ᶠ v in 𝓝 (0 : ℝ), 1 < t * denseSaddleResolvent a N 2 u v :=
      hCont.eventually (lt_mem_nhds h)
    have hP : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioi 0 := self_mem_nhdsWithin
    have he : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioi 0 ∧ 1 < t * denseSaddleResolvent a N 2 u v :=
      hP.and (hNear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨v, hv, h⟩ := he.exists
    exact ⟨v, hv, h⟩

/-- On the real line the positive tail is exactly `[U,R)`, with no
gaps and no further components. -/
theorem denseSaddlePositiveDomain_tail_eq {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) {t U R : ℝ} (ht : 0 < t)
    (hGap : ∀ n ≥ m, a (n + 1) - a n < 2 * Real.sqrt t)
    (hU : a m ≤ U) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1) :
    denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R := by
  have hNN : 1 ≤ N := by omega
  have hGapCover := Icc_subset_denseSaddlePositiveDomain_of_small_gaps hm hN ht hGap
  have hRight (u : ℝ) (hu : a N < u) : u ∈ denseSaddlePositiveDomain a N t ↔ u < R := by
    rw [mem_denseSaddlePositiveDomain_iff_rightEdge ha hNN ht hu, ← hEq]
    have hAnti := strictAntiOn_denseSaddleResolvent_two_rightEdge ha hNN 0
    constructor
    · intro h
      by_contra! he
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hAnti.antitoneOn hR hu he) ht.le)) h
    · intro h
      exact mul_lt_mul_of_pos_left (hAnti hu hR h) ht
  ext u
  constructor
  · rintro ⟨hu, hUu⟩
    refine ⟨hUu, ?_⟩
    by_cases h : u ≤ a N
    · exact h.trans_lt hR
    · exact (hRight u (lt_of_not_ge h)).mp hu
  · rintro ⟨hUu, huR⟩
    refine ⟨?_, hUu⟩
    by_cases h : u ≤ a N
    · exact hGapCover ⟨hU.trans hUu, h⟩
    · exact (hRight u (lt_of_not_ge h)).mpr huR

/-- The non-source cut and late index in §5.5 can be fixed independently
of the finite pair cutoff. -/
theorem exists_denseSaddleTailDomain {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hC : 0 < C₀)
    (hc : 0 < c₀) (ht : 0 < t) (Uₜ : ℝ)
    (hLower : ∀ u s : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ s → s ≤ u / 4 →
      c₀ * s * u ^ (q - 1) ≤ (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal) :
    ∃ (m : ℕ) (U : ℝ), 1 ≤ m ∧ Uₜ ≤ a m ∧ a m < U ∧ U < a (m + 1) ∧
      (∀ n : ℕ, 1 ≤ n → U ≠ a n) ∧
      (∀ n ≥ m, a (n + 1) - a n < 2 * Real.sqrt (t / 2)) ∧
      ∀ N ≥ m + 1, ∃ R : ℝ, a N < R ∧ t * denseSaddleResolvent a N 2 R 0 = 1 ∧
        denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R := by
  have hGap := (eventually_dense_positive_gap_le_and_tendsto_zero ha hξ hq hC hc hLower).2
  have hEvtGap := hGap.eventually_lt_const (show 0 < 2 * Real.sqrt (t / 2) by positivity)
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℕ)).and ((ha.2.2.eventually_ge_atTop Uₜ).and hEvtGap))
  have hmOne := (hm m le_rfl).1
  have hAm := (hm m le_rfl).2.1
  have hStrict := ha.2.1 hmOne (by omega : 1 ≤ m + 1) (by omega : m < m + 1)
  let U := (a m + a (m + 1)) / 2
  have hLeft : a m < U := by dsimp only [U]; linarith only [hStrict]
  have hRight : U < a (m + 1) := by dsimp only [U]; linarith only [hStrict]
  refine ⟨m, U, hmOne, hAm, hLeft, hRight, ?_, fun n hn => (hm n hn).2.2, ?_⟩
  · intro n hn
    by_cases he : n ≤ m
    · exact (lt_of_le_of_lt (ha.2.1.monotoneOn hn hmOne he) hLeft).ne'
    · exact (hRight.trans_le (ha.2.1.monotoneOn (by omega : 1 ≤ m + 1) hn (by omega))).ne
  · intro N hN
    obtain ⟨R, ⟨hR, he⟩, _⟩ := existsUnique_denseSaddleRightEdge ha (by omega : 1 ≤ N) ht
    refine ⟨R, hR, he, ?_⟩
    apply denseSaddlePositiveDomain_tail_eq ha hmOne hN ht _ hLeft.le hR he
    have hs := Real.sqrt_le_sqrt (show t / 2 ≤ t by linarith)
    exact fun n hn => ((hm n hn).2.2).trans_le (by linarith only [hs])

end InfiniteDyson
