module

public import InfiniteDyson.TsaiPaddedGapLimit
public import InfiniteDyson.FiniteGapComparison

/-! Deterministic compact-time positivity step in Tsai,
arXiv:1405.6692v3, Proposition 5.6, (5.13)--(5.16).
The finite positive comparison process is an explicit input here; its
existence is a separate stochastic assertion. -/

@[expose] public section

open Set Filter
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- A finite positive barrier, valid for every row of a padded sequence,
passes to the pointwise infimum without requiring continuity of that infimum. -/
theorem tsaiGapArrayLimit_compact_lower_of_finite_barrier
    {Q : ℕ → ℤ → Time → ℝ} {J : Finset ℤ} {V : ℤ → Time → ℝ}
    (hVc : ∀ j ∈ J, Continuous (V j))
    (hVp : ∀ j ∈ J, ∀ t, 0 < V j t)
    (hVQ : ∀ n j, j ∈ J → ∀ t, V j t ≤ Q n j t) (T : Time) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ J, ∀ t ≤ T, ε ≤ tsaiGapArrayLimit Q j t := by
  obtain ⟨ε, hε, hbound⟩ := exists_uniform_positive_lower_bound
    (fun j : J => V j) (fun j => hVc j j.property) (fun j => hVp j j.property) T
  refine ⟨ε, hε, fun j hj t ht => ?_⟩
  apply (hbound ⟨j, hj⟩ t ht).trans
  exact le_ciInf (fun n => hVQ n j hj t)

/-- The local positivity input used in dominated passage is discharged by
finite-window barriers around each fixed label. The windows and barriers
may depend on the label and on the compact horizon. -/
theorem tsaiGapArrayLimit_local_lower_of_window_barriers
    {Q : ℕ → ℤ → Time → ℝ}
    (hBarrier : ∀ i (T : Time), ∃ (J : Finset ℤ) (V : ℤ → Time → ℝ),
      i ∈ J ∧ (∀ j ∈ J, Continuous (V j)) ∧ (∀ j ∈ J, ∀ t, 0 < V j t) ∧
      ∀ n j, j ∈ J → ∀ t ≤ T, V j t ≤ Q n j t) :
    ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit Q i t := by
  intro i T
  obtain ⟨J, V, hi, hc, hp, hVQ⟩ := hBarrier i T
  obtain ⟨ε, hε, hbound⟩ := exists_uniform_positive_lower_bound
    (fun j : J => V j) (fun j => hc j j.property) (fun j => hp j j.property) T
  refine ⟨ε, hε, fun t ht => (hbound ⟨i, hi⟩ t ht).trans ?_⟩
  exact le_ciInf (fun n => hVQ n i hi t ht)

/-- A lower bound on interval masses beyond some right cutoff yields a
single anchor controlling every right interval. This is the tilted-primitive
minimum argument of Tsai Lemma 4.4. No gap positivity is needed. -/
theorem exists_tsai_right_anchor_of_eventual_mass
    (z : ℤ → ℝ) (c : ℝ) (a : ℤ)
    (hMass : ∃ b : ℤ, a ≤ b ∧ ∀ r ≥ b,
      c * ((r - a : ℤ) : ℝ) ≤ intervalGapMass z a r) :
    ∃ i : ℤ, a ≤ i ∧ ∀ r ≥ i,
      c * ((r - i : ℤ) : ℝ) ≤ intervalGapMass z i r := by
  classical
  obtain ⟨b, hab, hb⟩ := hMass
  let p (i : ℤ) : ℝ := gapPrimitive z i - c * (i : ℝ)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc a b) p
    ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).1, fun r hir => ?_⟩
  have hp : p i ≤ p r := by
    by_cases hrb : r ≤ b
    · exact hmin r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans hir, hrb⟩)
    · have h := hb r (le_of_not_ge hrb)
      rw [intervalGapMass_eq_primitive_sub z (hab.trans (le_of_not_ge hrb))] at h
      have ha := hmin a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
      dsimp [p] at ha ⊢
      push_cast at h
      linarith
  rw [intervalGapMass_eq_primitive_sub z hir]
  dsimp [p] at hp
  push_cast
  linarith

/-- The left-anchor version uses the maximum of the tilted primitive.
The interval conventions agree with particle endpoints of the finite gap window. -/
theorem exists_tsai_left_anchor_of_eventual_mass
    (z : ℤ → ℝ) (c : ℝ) (a : ℤ)
    (hMass : ∃ b : ℤ, b ≤ a ∧ ∀ r ≤ b,
      c * ((a - r : ℤ) : ℝ) ≤ intervalGapMass z r a) :
    ∃ i : ℤ, i ≤ a ∧ ∀ r ≤ i,
      c * ((i - r : ℤ) : ℝ) ≤ intervalGapMass z r i := by
  classical
  obtain ⟨b, hba, hb⟩ := hMass
  let p (i : ℤ) : ℝ := gapPrimitive z i - c * (i : ℝ)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc b a) p
    ⟨a, Finset.mem_Icc.mpr ⟨hba, le_rfl⟩⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).2, fun r hri => ?_⟩
  have hp : p r ≤ p i := by
    by_cases hbr : b ≤ r
    · exact hmax r (Finset.mem_Icc.mpr ⟨hbr, hri.trans (Finset.mem_Icc.mp hi).2⟩)
    · have h := hb r (le_of_not_ge hbr)
      rw [intervalGapMass_eq_primitive_sub z ((le_of_not_ge hbr).trans hba)] at h
      have ha := hmax a (Finset.mem_Icc.mpr ⟨hba, le_rfl⟩)
      dsimp [p] at ha ⊢
      push_cast at h
      linarith
  rw [intervalGapMass_eq_primitive_sub z hri]
  dsimp [p] at hp
  push_cast
  linarith

end
end InfiniteDyson
