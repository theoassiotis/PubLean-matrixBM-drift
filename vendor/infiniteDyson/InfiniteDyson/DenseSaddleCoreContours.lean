module

public import InfiniteDyson.DenseSaddleTailDomain
public import InfiniteDyson.DenseSaddleZContourCover

/-! Fixed finite core loops for the contour decomposition in §5.6 of
Assiotis–Li arXiv:2609.26386v1. The core centers include zero regardless
of whether the optional origin atom is present. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson
noncomputable section

/-- The finite core centers, including the optional origin location. -/
def denseCoreCenters (a : ℕ → ℝ) (m : ℕ) : Finset ℝ :=
  insert 0 (((Finset.range m).image (fun j => a (j+1))) ∪
    ((Finset.range m).image (fun j => -a (j+1))))

theorem mem_denseCoreCenters_iff {a : ℕ → ℝ} {m : ℕ} {c : ℝ} :
    c ∈ denseCoreCenters a m ↔ c=0 ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (c=a j ∨ c= -a j) := by
  classical
  simp only [denseCoreCenters, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (h | ⟨j,hj,h⟩ | ⟨j,hj,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j+1, by omega, by omega, Or.inl h.symm⟩
    · exact Or.inr ⟨j+1, by omega, by omega, Or.inr h.symm⟩
  · rintro (h | ⟨j,hj,hjm,h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j-1, by omega, by simpa [Nat.sub_add_cancel hj] using h.symm⟩)
    · exact Or.inr (Or.inr ⟨j-1, by omega, by simpa [Nat.sub_add_cancel hj] using h.symm⟩)

theorem abs_le_of_mem_denseCoreCenters {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : c ∈ denseCoreCenters a m) : |c| ≤ a m := by
  rcases mem_denseCoreCenters_iff.mp hc with rfl | ⟨j,hj,hjm,h | h⟩
  · simpa using (ha.1 m hm).le
  · rw [h, abs_of_pos (ha.1 j hj)]
    exact ha.2.1.monotoneOn hj hm hjm
  · rw [h, abs_neg, abs_of_pos (ha.1 j hj)]
    exact ha.2.1.monotoneOn hj hm hjm

private theorem exists_pos_lt_finset (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ < x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨δ,hδ,hlt⟩ := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    have hxpos := hS x (Finset.mem_insert_self _ _)
    refine ⟨min δ (x/2), lt_min hδ (by positivity), ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hlt y hy)

/-- One simultaneous radius gives strict containment and separated closed
intervals for every core center. The radius is independent of the finite row. -/
theorem exists_denseCore_radius {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {m : ℕ} (hm : 1 ≤ m) {U : ℝ} (hU : a m < U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ c ∈ denseCoreCenters a m, |c|+δ < U) ∧
      (∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|) := by
  classical
  let S := denseCoreCenters a m
  let margins := (S.image (fun c => U-|c|)) ∪
    (S.offDiag.image (fun p : ℝ × ℝ => |p.1-p.2|/3))
  have hMargins : ∀ x ∈ margins, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr ((abs_le_of_mem_denseCoreCenters ha hm hc).trans_lt hU)
    · obtain ⟨⟨c,d⟩,hcd,rfl⟩ := Finset.mem_image.mp hx
      have hne := (Finset.mem_offDiag.mp hcd).2.2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_lt_finset margins hMargins
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_, ?_⟩
  · intro c hc
    have hh := hlt (U-|c|) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,hc,rfl⟩))
    linarith [min_le_left δ 1]
  · intro c hc d hd hne
    have hh := hlt (|c-d|/3) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(c,d), Finset.mem_offDiag.mpr ⟨hc,hd,hne⟩,rfl⟩))
    have hp : 0 < min δ 1 := lt_min hδ zero_lt_one
    nlinarith [min_le_left δ 1]

/-- Any positive or negative source root inside the cut is one of the
finite core centers. -/
theorem paired_root_mem_denseCoreCenters_of_abs_lt_cut
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} {U : ℝ}
    (hU : U < a (m+1)) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : r=a j ∨ r= -a j) (habs : |r| < U) : r ∈ denseCoreCenters a m := by
  have hjm : j ≤ m := by
    by_contra h
    have hh := ha.2.1.monotoneOn (by omega : 1 ≤ m+1) hj (by omega : m+1 ≤ j)
    rcases hr with rfl | rfl <;> simp only [abs_neg, abs_of_pos (ha.1 j hj)] at habs <;> linarith
  exact mem_denseCoreCenters_iff.mpr (Or.inr ⟨j,hj,hjm,hr⟩)

/-- Exact root isolation, including zero, for the simultaneous intervals. -/
theorem denseCore_interval_isolates_root
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} {U δ c r : ℝ}
    (hU : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (hc : c ∈ denseCoreCenters a m)
    (hr : r=0 ∨ ∃ j : ℕ, 1 ≤ j ∧ (r=a j ∨ r= -a j)) :
    r ∈ Icc (c-δ) (c+δ) ↔ r=c := by
  constructor
  · intro hrc
    have habs : |r| < U := by
      have hh := hinside c hc
      rw [abs_lt]
      constructor <;> linarith [hrc.1,hrc.2, neg_abs_le c, le_abs_self c]
    have hrmem : r ∈ denseCoreCenters a m := by
      rcases hr with rfl | ⟨j,hj,hr⟩
      · simp [denseCoreCenters]
      · exact paired_root_mem_denseCoreCenters_of_abs_lt_cut ha hU hj hr habs
    by_contra hne
    have hh := hsep c hc r hrmem (Ne.symm hne)
    have hb : |c-r| ≤ δ := abs_le.mpr ⟨by linarith [hrc.2],by linarith [hrc.1]⟩
    linarith
  · rintro rfl
    exact ⟨by linarith,by linarith⟩

/-- The closed core intervals are pairwise disjoint. -/
theorem denseCore_intervals_disjoint
    {a : ℕ → ℝ} {m : ℕ} {δ c d : ℝ}
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (hc : c ∈ denseCoreCenters a m) (hd : d ∈ denseCoreCenters a m) (hne : c ≠ d) :
    Disjoint (Icc (c-δ) (c+δ)) (Icc (d-δ) (d+δ)) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  have habs : |c-d| ≤ 2*δ := abs_le.mpr
    ⟨by linarith [hr.2,hs.1],by linarith [hr.1,hs.2]⟩
  exact (not_lt_of_ge habs) (hsep c hc d hd hne)

/-- Core loops cover each core source exactly once and every other source
zero times, in the literal open-interval form used by finite contour sums. -/
theorem denseCore_intervals_cover_sources
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) {m : ℕ} {U δ r : ℝ}
    (hU : U < a (m+1)) (hδ : 0 < δ)
    (hinside : ∀ c ∈ denseCoreCenters a m, |c|+δ < U)
    (hsep : ∀ c ∈ denseCoreCenters a m, ∀ d ∈ denseCoreCenters a m, c ≠ d → 2*δ < |c-d|)
    (hr : r=0 ∨ ∃ j : ℕ, 1 ≤ j ∧ (r=a j ∨ r= -a j)) :
    (∃ c ∈ denseCoreCenters a m, c-δ < r ∧ r < c+δ) ↔ r ∈ denseCoreCenters a m := by
  constructor
  · rintro ⟨c,hc,hl,hright⟩
    have he := (denseCore_interval_isolates_root ha hU hδ hinside hsep hc hr).mp
      ⟨hl.le,hright.le⟩
    simpa only [he] using hc
  · intro h
    exact ⟨r,h,by linarith,by linarith⟩

end
end InfiniteDyson
