module

public import InfiniteDyson.TsaiBlockAnchors

/-! Measurable least admissible labels for the source's one-sided block
selections (8.35). -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace InfiniteDyson

/-- The least label in a nonempty finite set, with a value for the empty set. -/
def leastLabel (I : Finset ℤ) (fallback : ℤ) : ℤ := by
  classical
  exact if h : I.Nonempty then I.min' h else fallback

/-- The least member of a finite block satisfying the required tests. -/
def leastAdmissibleLabel {Ω : Type*} (I : Finset ℤ) (A : ℤ → Set Ω)
    (fallback : ℤ) (ω : Ω) : ℤ := by
  classical
  exact leastLabel (I.filter fun i => ω ∈ A i) fallback

theorem leastAdmissibleLabel_spec {Ω : Type*} {I : Finset ℤ} {A : ℤ → Set Ω}
    (fallback : ℤ) {ω : Ω} (h : ∃ i ∈ I, ω ∈ A i) :
    leastAdmissibleLabel I A fallback ω ∈ I ∧ ω ∈ A (leastAdmissibleLabel I A fallback ω) ∧
      ∀ i ∈ I, ω ∈ A i → leastAdmissibleLabel I A fallback ω ≤ i := by
  classical
  have hn : (I.filter fun i => ω ∈ A i).Nonempty := by
    obtain ⟨i, hi, hai⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
  rw [leastAdmissibleLabel, leastLabel, dite_eq_left hn]
  have hi := Finset.mem_filter.mp (Finset.min'_mem _ hn)
  exact ⟨hi.1, hi.2, fun i hI hA => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hI, hA⟩)⟩

theorem measurable_leastAdmissibleLabel {Ω : Type*} [MeasurableSpace Ω]
    (I : Finset ℤ) (A : ℤ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (fallback : ℤ) :
    Measurable (leastAdmissibleLabel I A fallback) := by
  classical
  let flags (ω : Ω) (i : I) : Bool := if ω ∈ A i.val then true else false
  have hflags : Measurable flags := Measurable.of_eval fun i => by
    change Measurable ((A i.val).piecewise (fun _ => true) (fun _ => false))
    exact measurable_const.piecewise (hA i.val) measurable_const
  let tests (i : ℤ) : Set (I → Bool) := {v | ∃ hi : i ∈ I, v ⟨i, hi⟩ = true}
  have hchoose : Measurable (leastAdmissibleLabel I tests fallback) := measurable_of_countable _
  have he : (leastAdmissibleLabel I tests fallback) ∘ flags = leastAdmissibleLabel I A fallback := by
    funext ω
    change leastAdmissibleLabel I tests fallback (flags ω) = leastAdmissibleLabel I A fallback ω
    unfold leastAdmissibleLabel
    apply congrArg (fun s : Finset ℤ => leastLabel s fallback)
    ext i
    simp [tests, flags]
  rw [← he]
  exact hchoose.comp hflags

private theorem measurable_intervalGapMass {Ω : Type*} [MeasurableSpace Ω]
    {l : Ω → ℤ → ℝ} (hl : ∀ i, Measurable (fun ω => l ω i)) (a b : ℤ) :
    Measurable fun ω => intervalGapMass (l ω) a b :=
  Finset.measurable_sum _ (fun i _ => hl i)

/-- The least admissible, right-directed label in a finite block is a
measurable function of the countable gap row. -/
theorem measurable_rightBlockAnchor {Ω : Type*} [MeasurableSpace Ω]
    {l : Ω → ℤ → ℝ} (hl : ∀ i, Measurable (fun ω => l ω i)) (a b : ℤ) (c : ℝ) :
    Measurable (leastAdmissibleLabel (Finset.Ico a b)
      (fun i => {ω | ∀ r > i, c * (r-i : ℤ) ≤ intervalGapMass (l ω) i r}) a) := by
  apply measurable_leastAdmissibleLabel
  intro i
  have h : {ω | ∀ r > i, c * (r-i : ℤ) ≤ intervalGapMass (l ω) i r} =
      ⋂ r : {r : ℤ // i < r}, {ω | c * (r.val-i : ℤ) ≤ intervalGapMass (l ω) i r.val} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun r => measurableSet_le measurable_const (measurable_intervalGapMass hl _ _)

/-- The left-directed selection uses the correspondingly half-open block. -/
theorem measurable_leftBlockAnchor {Ω : Type*} [MeasurableSpace Ω]
    {l : Ω → ℤ → ℝ} (hl : ∀ i, Measurable (fun ω => l ω i)) (a b : ℤ) (c : ℝ) :
    Measurable (leastAdmissibleLabel (Finset.Ioc a b)
      (fun i => {ω | ∀ r < i, c * (i-r : ℤ) ≤ intervalGapMass (l ω) r i}) b) := by
  apply measurable_leastAdmissibleLabel
  intro i
  have h : {ω | ∀ r < i, c * (i-r : ℤ) ≤ intervalGapMass (l ω) r i} =
      ⋂ r : {r : ℤ // r < i}, {ω | c * (i-r.val : ℤ) ≤ intervalGapMass (l ω) r.val i} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun r => measurableSet_le measurable_const (measurable_intervalGapMass hl _ _)

end InfiniteDyson
