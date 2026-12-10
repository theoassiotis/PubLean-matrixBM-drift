module

public import InfiniteDyson.DenseSaddleTailDomain
public import InfiniteDyson.DenseSaddleCurvePairs

/-! The chosen saddle curve extends continuously to the finite right
edge, and its real trace gives the exact closed tail domain of §5.5. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

theorem denseSaddleHeight_nonneg (a : ℕ → ℝ) (N : ℕ) (t u : ℝ) :
    0 ≤ denseSaddleHeight a N t u := by
  unfold denseSaddleHeight finiteDenseSaddleHeight
  split
  · exact (Classical.choose_spec ‹∃ v : ℝ, 0 < v ∧ _›).1.le
  · exact le_rfl

theorem denseSaddleHeight_pos_iff_positiveDomain (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < denseSaddleHeight a N t u ↔
      u ∈ denseSaddlePositiveDomain a N t := by
  constructor
  · intro hv
    let v := denseSaddleHeight a N t u
    refine ⟨v / 2, half_pos hv, ?_⟩
    rw [← denseSaddleHeight_spec a N t u hv]
    exact mul_lt_mul_of_pos_left
      (strictAntiOn_denseSaddleResolvent_two a hN u (half_pos hv) hv (half_lt_self hv)) ht
  · intro hu
    obtain ⟨v, hv, _⟩ := existsUnique_denseSaddleHeight_of_positiveDomain hN ht hu
    exact denseSaddleHeight_pos_of_exists a N t u ⟨v, hv⟩

theorem denseSaddleHeight_rightEdge_eq_zero {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t R : ℝ} (ht : 0 < t) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1) : denseSaddleHeight a N t R = 0 := by
  apply le_antisymm _ (denseSaddleHeight_nonneg a N t R)
  rw [← not_lt, denseSaddleHeight_pos_iff_positiveDomain a hN ht,
    mem_denseSaddlePositiveDomain_iff_rightEdge ha hN ht hR, hEq]
  exact lt_irrefl 1

theorem continuousAt_denseSaddleHeight_of_zero (a : ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {t R : ℝ} (ht : 0 < t)
    (hZero : denseSaddleHeight a N t R = 0) : ContinuousAt (denseSaddleHeight a N t) R := by
  change Tendsto (denseSaddleHeight a N t) (𝓝 R) (𝓝 (denseSaddleHeight a N t R))
  rw [hZero, tendsto_order]
  refine ⟨fun r hr => Eventually.of_forall fun u => hr.trans_le (denseSaddleHeight_nonneg a N t u), ?_⟩
  intro r hr
  have hUpper : t * denseSaddleResolvent a N 2 R r < 1 := by
    have hHalf : t * denseSaddleResolvent a N 2 R (r / 2) ≤ 1 := by
      by_contra! hh
      have h := (denseSaddleHeight_pos_iff_positiveDomain a hN ht R).mpr ⟨r / 2, half_pos hr, hh⟩
      rw [hZero] at h
      exact (lt_irrefl 0) h
    exact (mul_lt_mul_of_pos_left (strictAntiOn_denseSaddleResolvent_two a hN R
      (half_pos hr) hr (half_lt_self hr)) ht).trans_le hHalf
  have hCont : ContinuousAt (fun u => t * denseSaddleResolvent a N 2 u r) R :=
    ((continuous_denseSaddleResolvent_two_abscissa a N hr).const_mul t).continuousAt
  filter_upwards [hCont.eventually (gt_mem_nhds hUpper)] with u hu
  by_contra! hNot
  have hv := hr.trans_le hNot
  have hAnti := (strictAntiOn_denseSaddleResolvent_two a hN u).antitoneOn hr hv hNot
  have h := mul_le_mul_of_nonneg_left hAnti ht.le
  rw [denseSaddleHeight_spec a N t u hv] at h
  exact (not_le_of_gt hu) h

theorem continuous_denseSaddleHeight (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) : Continuous (denseSaddleHeight a N t) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  rcases lt_or_eq_of_le (denseSaddleHeight_nonneg a N t u) with hp | hz
  · exact (differentiableAt_denseSaddleHeight a hN ht hp).continuousAt
  · exact continuousAt_denseSaddleHeight_of_zero a hN ht hz.symm

theorem continuousAt_denseSaddleHeight_rightEdge {a : ℕ → ℝ} (_ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t R : ℝ} (ht : 0 < t) (_hR : a N < R)
    (_hEq : t * denseSaddleResolvent a N 2 R 0 = 1) :
    ContinuousAt (denseSaddleHeight a N t) R :=
  (continuous_denseSaddleHeight a hN ht).continuousAt

/-- Finite superlevel set with the source pole convention encoded by
testing at a strictly larger positive height. -/
def denseSaddleSuperlevel (a : ℕ → ℝ) (N : ℕ) (t : ℝ) : Set ℂ :=
  {z | ∃ v : ℝ, |z.im| < v ∧ 1 < t * denseSaddleResolvent a N 2 z.re v}

theorem mem_denseSaddleSuperlevel_iff {a : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 < t) (z : ℂ) : z ∈ denseSaddleSuperlevel a N t ↔
      |z.im| < denseSaddleHeight a N t z.re := by
  let H := denseSaddleHeight a N t z.re
  constructor
  · rintro ⟨v, hv, hBound⟩
    have hvPos := (abs_nonneg _).trans_lt hv
    have hH : 0 < H := (denseSaddleHeight_pos_iff_positiveDomain a hN ht z.re).mpr ⟨v, hvPos, hBound⟩
    have hOrd : v < H := by
      by_contra! h
      have hAnti := (strictAntiOn_denseSaddleResolvent_two a hN z.re).antitoneOn hH hvPos h
      have hle := mul_le_mul_of_nonneg_left hAnti ht.le
      change _ ≤ t * denseSaddleResolvent a N 2 z.re H at hle
      rw [denseSaddleHeight_spec a N t z.re hH] at hle
      exact (not_le_of_gt hBound) hle
    exact hv.trans hOrd
  · intro h
    let v := (|z.im| + H) / 2
    have hH : 0 < H := (abs_nonneg _).trans_lt h
    have hLeft : |z.im| < v := by dsimp only [v]; linarith
    have hRight : v < H := by dsimp only [v]; linarith
    refine ⟨v, hLeft, ?_⟩
    rw [← denseSaddleHeight_spec a N t z.re hH]
    exact mul_lt_mul_of_pos_left (strictAntiOn_denseSaddleResolvent_two a hN z.re
      ((abs_nonneg _).trans_lt hLeft) hH hRight) ht

theorem continuousOn_denseSaddleHeight_tail {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t U R : ℝ} (ht : 0 < t) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1)
    (hTail : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R) :
    ContinuousOn (denseSaddleHeight a N t) (Icc U R) :=
  (continuous_denseSaddleHeight a hN ht).continuousOn

/-- The literal complex domain (5.15)–(5.23) in the truncated positive
tail. Both graph endpoints and the vertical chord belong to the closure. -/
theorem closure_denseSaddleSuperlevel_posTail {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t U R : ℝ} (ht : 0 < t) (hUR : U < R) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1)
    (hTail : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R) :
    closure (denseSaddleSuperlevel a N t ∩ {z : ℂ | U < z.re}) =
      {z : ℂ | z.re ∈ Icc U R ∧ |z.im| ≤ denseSaddleHeight a N t z.re} := by
  let H := denseSaddleHeight a N t
  let E := denseSaddleSuperlevel a N t ∩ {z : ℂ | U < z.re}
  let O := Ioo U R ×ˢ Ioo (-1 : ℝ) 1
  let W := Icc U R ×ˢ Icc (-1 : ℝ) 1
  let f := fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * ((p.2 * H p.1 : ℝ) : ℂ)
  have hW : closure O = W := by
    dsimp only [O, W]
    rw [closure_prod_eq, closure_Ioo hUR.ne, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hHCont := continuousOn_denseSaddleHeight_tail ha hN ht hR hEq hTail
  have hf : ContinuousOn f W := by
    have hFirst : ContinuousOn (fun p : ℝ × ℝ => H p.1) W :=
      hHCont.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.continuousOn.mul hFirst)))
  have hfRe (p : ℝ × ℝ) : (f p).re = p.1 := by simp [f, Complex.mul_re]
  have hfIm (p : ℝ × ℝ) : (f p).im = p.2 * H p.1 := by simp [f, Complex.mul_im]
  have hPos {r : ℝ} (h₁ : U ≤ r) (h₂ : r < R) : 0 < H r := by
    have hm : r ∈ Ico U R := ⟨h₁, h₂⟩
    rw [← hTail] at hm
    exact (denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hm.1
  have hEO : f '' O = E := by
    ext z
    constructor
    · rintro ⟨⟨r, b⟩, hp, rfl⟩
      have hr : r ∈ Ioo U R := hp.1
      have hb : b ∈ Ioo (-1 : ℝ) 1 := hp.2
      refine ⟨(mem_denseSaddleSuperlevel_iff hN ht _).mpr ?_, ?_⟩
      swap
      · change U < (f (r, b)).re
        rw [hfRe]
        exact hr.1
      rw [hfIm, hfRe, abs_mul, abs_of_pos (hPos hr.1.le hr.2)]
      simpa only [one_mul] using mul_lt_mul_of_pos_right (abs_lt.mpr hb) (hPos hr.1.le hr.2)
    · rintro ⟨hz, hU⟩
      have h := (mem_denseSaddleSuperlevel_iff hN ht z).mp hz
      have hp : 0 < H z.re := (abs_nonneg _).trans_lt h
      have hx : z.re ∈ Ico U R := by
        rw [← hTail]
        exact ⟨(denseSaddleHeight_pos_iff_positiveDomain a hN ht z.re).mp hp, hU.le⟩
      refine ⟨(z.re, z.im / H z.re), ⟨⟨hU, hx.2⟩, ?_⟩, ?_⟩
      · apply abs_lt.mp
        rwa [abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul]
      · apply Complex.ext
        · exact hfRe _
        · rw [hfIm]
          exact div_mul_cancel₀ _ hp.ne'
  have hWC : f '' W = {z : ℂ | z.re ∈ Icc U R ∧ |z.im| ≤ H z.re} := by
    ext z
    constructor
    · rintro ⟨⟨r, b⟩, hp, rfl⟩
      have hr : r ∈ Icc U R := hp.1
      have hb : b ∈ Icc (-1 : ℝ) 1 := hp.2
      refine ⟨by rw [hfRe]; exact hr, ?_⟩
      rw [hfIm, hfRe, abs_mul, abs_of_nonneg (denseSaddleHeight_nonneg a N t r)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr hb)
        (denseSaddleHeight_nonneg a N t r)
    · rintro ⟨hr, hbound⟩
      by_cases hp : 0 < H z.re
      · refine ⟨(z.re, z.im / H z.re), ⟨hr, ?_⟩, ?_⟩
        · apply abs_le.mp
          rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
        · apply Complex.ext
          · exact hfRe _
          · rw [hfIm]
            exact div_mul_cancel₀ _ hp.ne'
      · have hz : z.im = 0 := abs_eq_zero.mp (le_antisymm
          (hbound.trans (le_of_not_gt hp)) (abs_nonneg _))
        refine ⟨(z.re, 0), ⟨hr, by exact ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        exact Complex.ext (hfRe _) (by rw [hfIm, hz]; exact zero_mul _)
  change closure E = _
  rw [← hWC, ← hEO]
  have hSub : O ⊆ W := by rw [← hW]; exact subset_closure
  have hCompact : IsCompact W := isCompact_Icc.prod isCompact_Icc
  refine (closure_minimal (Set.image_mono hSub) (hCompact.image_of_continuousOn hf).isClosed).antisymm ?_
  have hc : ContinuousOn f (closure O) := hW.symm ▸ hf
  exact hW ▸ hc.image_closure

end InfiniteDyson
