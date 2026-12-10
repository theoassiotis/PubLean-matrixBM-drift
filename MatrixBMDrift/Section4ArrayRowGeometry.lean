module

public import MatrixBMDrift.HalfArrayGibbsIdentification
public import InterlacingDiffusions.Stochastic.TwoLevelSourceWallIndices

/-! Exact finite-array readouts for the alternating reflected equations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- A row of the original array, with only its finite coordinate type changed. -/
def section4Row {Ω : Type*} {n : ℕ} (X : Time → Ω → HalfArray n)
    (k : ℕ) {r : ℕ} (h : (k + 2) / 2 = r) (t : Time) (ω : Ω) : Row r :=
  halfArrayRowEquiv h (halfArrayRowProcess X k t ω)

/-- The original particle corresponding to a reindexed row coordinate. -/
def section4Particle {n k r : ℕ} (hk : k < 2 * n - 1)
    (h : (k + 2) / 2 = r) (i : Fin r) : Particle n :=
  ⟨⟨k, hk⟩, ⟨i.val, by change i.val < (k + 2) / 2; rw [h]; exact i.isLt⟩⟩

@[simp] theorem section4Row_apply {Ω : Type*} {n k r : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2 * n - 1)
    (h : (k + 2) / 2 = r) (t : Time) (ω : Ω) (i : Fin r) :
    section4Row X k h t ω i =
      X t ω (section4Particle hk h i).1 (section4Particle hk h i).2 := by
  simp [section4Row, halfArrayRowProcess, halfArrayRow_of_lt _ _ hk,
    halfArrayRowEquiv, section4Particle]
  rfl

theorem section4Row_eq_arrayAt {Ω : Type*} {n k r : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2 * n - 1)
    (h : (k + 2) / 2 = r) (t : Time) (ω : Ω) (i : Fin r) :
    section4Row X k h t ω i = arrayAt (X t ω) k i.val := by
  rw [section4Row_apply X hk]
  have hi : i.val < rowWidth (⟨k, hk⟩ : Level n) := by
    change i.val < (k+2)/2
    rw [h]
    exact i.isLt
  simp [arrayAt, hk, hi, section4Particle]

theorem section4Row_positiveChamber {Ω : Type*} {n k r : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2 * n - 1)
    (h : (k + 2) / 2 = r) (t : Time) (ω : Ω)
    (hX : InHalfArray (X t ω)) : section4Row X k h t ω ∈ positiveChamber r := by
  have hp := hX.1 (⟨k, hk⟩ : Level n)
  constructor
  · intro i
    rw [section4Row_apply X hk]
    exact hp.1 _
  · intro i j hij
    rw [section4Row_apply X hk, section4Row_apply X hk]
    exact hp.2 (show (section4Particle hk h i).2 < (section4Particle hk h j).2 from hij)

theorem section4_equal_lowerNeighbor {n m : ℕ} (hm : m + 1 < n) (i : Fin (m + 1)) :
    lowerNeighbor (section4Particle (by omega : 2*m+1 < 2*n-1)
      (halfArrayRow_width_odd m) i) =
      ((InterlacingWallIndices.equal (m+1)).lower i).map (fun j => (2*m, j.val)) := by
  simp [lowerNeighbor, section4Particle, InterlacingWallIndices.equal]

theorem section4_equal_upperNeighbor {n m : ℕ} (hm : m + 1 < n) (i : Fin (m + 1)) :
    upperNeighbor (section4Particle (by omega : 2*m+1 < 2*n-1)
      (halfArrayRow_width_odd m) i) =
      ((InterlacingWallIndices.equal (m+1)).upper i).map (fun j => (2*m, j.val)) := by
  simp [upperNeighbor, section4Particle, rowWidth, InterlacingWallIndices.equal,
    InterlacingWallIndices.equalUpper, halfArrayRow_width_odd]

theorem section4_unequal_lowerNeighbor {n m : ℕ} (hm : m + 1 < n) (i : Fin (m + 2)) :
    lowerNeighbor (section4Particle (by omega : 2*m+2 < 2*n-1)
      (halfArrayRow_width_even (m+1)) i) =
      ((InterlacingWallIndices.unequal (m+1)).lower i).map (fun j => (2*m+1, j.val)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lowerNeighbor, section4Particle]
  · simp [lowerNeighbor, section4Particle, InterlacingWallIndices.unequal,
      InterlacingWallIndices.unequalLower]

theorem section4_unequal_upperNeighbor {n m : ℕ} (hm : m + 1 < n) (i : Fin (m + 2)) :
    upperNeighbor (section4Particle (by omega : 2*m+2 < 2*n-1)
      (halfArrayRow_width_even (m+1)) i) =
      ((InterlacingWallIndices.unequal (m+1)).upper i).map (fun j => (2*m+1, j.val)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [upperNeighbor, section4Particle, rowWidth, InterlacingWallIndices.unequal,
      InterlacingWallIndices.unequalUpper]
  · have hj := j.isLt
    simp [upperNeighbor, section4Particle, rowWidth, InterlacingWallIndices.unequal,
      InterlacingWallIndices.unequalUpper]
    omega

/-- Transport a genuine finite neighbor to the corresponding indexed row wall. -/
theorem section4_neighbor_wall {Ω : Type*} {n l s : ℕ}
    (X : Time → Ω → HalfArray n) (hl : l < 2*n-1)
    (hs : (l+2)/2 = s) (ω : Ω) (neighbor : Option (ℕ × ℕ))
    (wall : Option (Fin s)) (he : neighbor = wall.map (fun j => (l,j.val))) :
    (neighbor.map fun v t => arrayAt (X t ω) v.1 v.2) =
      (wall.map fun j t => section4Row X l hs t ω j) := by
  rw [he, Option.map_map]
  congr 1
  funext j t
  exact (section4Row_eq_arrayAt X hl hs t ω j).symm

theorem section4_lower_bound {Ω : Type*} {n k r l s : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hr : (k+2)/2 = r) (hs : (l+2)/2 = s) (t : Time) (ω : Ω)
    (hX : InHalfArray (X t ω)) (i : Fin r) (wall : Option (Fin s))
    (he : lowerNeighbor (section4Particle hk hr i) = wall.map (fun j => (l,j.val)))
    (j : Fin s) (hj : wall = some j) :
    section4Row X l hs t ω j ≤ section4Row X k hr t ω i := by
  rw [section4Row_apply X hk, section4Row_eq_arrayAt X hl]
  apply (hX.2 (section4Particle hk hr i)).1 (l,j.val)
  simp [he, hj]

theorem section4_upper_bound {Ω : Type*} {n k r l s : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hr : (k+2)/2 = r) (hs : (l+2)/2 = s) (t : Time) (ω : Ω)
    (hX : InHalfArray (X t ω)) (i : Fin r) (wall : Option (Fin s))
    (he : upperNeighbor (section4Particle hk hr i) = wall.map (fun j => (l,j.val)))
    (j : Fin s) (hj : wall = some j) :
    section4Row X k hr t ω i ≤ section4Row X l hs t ω j := by
  rw [section4Row_apply X hk, section4Row_eq_arrayAt X hl]
  apply (hX.2 (section4Particle hk hr i)).2 (l,j.val)
  simp [he, hj]

/-- The interval-contact condition uses the original array regulator path. -/
theorem section4_regulator {Ω : Type*} {n k r l s : ℕ}
    (X : Time → Ω → HalfArray n) (hk : k < 2*n-1) (hl : l < 2*n-1)
    (hr : (k+2)/2 = r) (hs : (l+2)/2 = s) (ω : Ω)
    (i : Fin r) (neighbor : Option (ℕ × ℕ)) (wall : Option (Fin s))
    (he : neighbor = wall.map (fun j => (l,j.val))) (K : Time → ℝ)
    (hK : IsRegulator (section4Particle hk hr i) neighbor (fun t => X t ω) K) :
    IsWallRegulator (fun t => section4Row X k hr t ω i)
      (wall.map fun j t => section4Row X l hs t ω j) K := by
  have hpos : (fun t => section4Row X k hr t ω i) =
      (fun t => X t ω (section4Particle hk hr i).1 (section4Particle hk hr i).2) := by
    funext t
    exact section4Row_apply X hk hr t ω i
  rw [hpos, ← section4_neighbor_wall X hl hs ω neighbor wall he]
  exact hK

/-- Literal equal-width incidence bounds from membership in the finite array. -/
theorem section4_equal_geometry {Ω : Type*} {n m : ℕ}
    (X : Time → Ω → HalfArray n) (hm : m+1 < n) (t : Time) (ω : Ω)
    (hX : InHalfArray (X t ω)) :
    section4Row X (2*m) (halfArrayRow_width_even m) t ω ∈ positiveChamber (m+1) ∧
    section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω ∈ positiveChamber (m+1) ∧
    (∀ i j, (InterlacingWallIndices.equal (m+1)).lower i = some j →
      section4Row X (2*m) (halfArrayRow_width_even m) t ω j ≤
        section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω i) ∧
    (∀ i j, (InterlacingWallIndices.equal (m+1)).upper i = some j →
      section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω i ≤
        section4Row X (2*m) (halfArrayRow_width_even m) t ω j) := by
  refine ⟨section4Row_positiveChamber X (by omega) _ t ω hX,
    section4Row_positiveChamber X (by omega) _ t ω hX, ?_, ?_⟩
  · intro i j hj
    exact section4_lower_bound X (by omega) (by omega) _ _ t ω hX i _
      (section4_equal_lowerNeighbor hm i) j hj
  · intro i j hj
    exact section4_upper_bound X (by omega) (by omega) _ _ t ω hX i _
      (section4_equal_upperNeighbor hm i) j hj

/-- Literal unequal-width incidence bounds from membership in the finite array. -/
theorem section4_unequal_geometry {Ω : Type*} {n m : ℕ}
    (X : Time → Ω → HalfArray n) (hm : m+1 < n) (t : Time) (ω : Ω)
    (hX : InHalfArray (X t ω)) :
    section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω ∈ positiveChamber (m+1) ∧
    section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) t ω ∈ positiveChamber (m+2) ∧
    (∀ i j, (InterlacingWallIndices.unequal (m+1)).lower i = some j →
      section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω j ≤
        section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) t ω i) ∧
    (∀ i j, (InterlacingWallIndices.unequal (m+1)).upper i = some j →
      section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) t ω i ≤
        section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω j) := by
  refine ⟨section4Row_positiveChamber X (by omega) _ t ω hX,
    section4Row_positiveChamber X (by omega) _ t ω hX, ?_, ?_⟩
  · intro i j hj
    exact section4_lower_bound X (by omega) (by omega) _ _ t ω hX i _
      (section4_unequal_lowerNeighbor hm i) j hj
  · intro i j hj
    exact section4_upper_bound X (by omega) (by omega) _ _ t ω hX i _
      (section4_unequal_upperNeighbor hm i) j hj

/-- Both regulators of the odd row, with the literal equal-width walls. -/
theorem section4_equal_regulators {Ω : Type*} {n m : ℕ}
    (X Kplus Kminus : Time → Ω → HalfArray n) (hm : m+1 < n) (ω : Ω)
    (hK : ∀ j : Particle n,
      IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => Kplus t ω j.1 j.2) ∧
      IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => Kminus t ω j.1 j.2)) :
    ∀ i : Fin (m+1),
      IsWallRegulator (fun t => section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω i)
        (((InterlacingWallIndices.equal (m+1)).lower i).map fun j t =>
          section4Row X (2*m) (halfArrayRow_width_even m) t ω j)
        (fun t => section4Row Kplus (2*m+1) (halfArrayRow_width_odd m) t ω i) ∧
      IsWallRegulator (fun t => section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω i)
        (((InterlacingWallIndices.equal (m+1)).upper i).map fun j t =>
          section4Row X (2*m) (halfArrayRow_width_even m) t ω j)
        (fun t => section4Row Kminus (2*m+1) (halfArrayRow_width_odd m) t ω i) := by
  intro i
  have hk : 2*m+1 < 2*n-1 := by omega
  constructor
  · apply section4_regulator X hk (by omega) _ _ ω i _ _
      (section4_equal_lowerNeighbor hm i)
    simpa only [section4Row_apply Kplus hk] using
      (hK (section4Particle hk (halfArrayRow_width_odd m) i)).1
  · apply section4_regulator X hk (by omega) _ _ ω i _ _
      (section4_equal_upperNeighbor hm i)
    simpa only [section4Row_apply Kminus hk] using
      (hK (section4Particle hk (halfArrayRow_width_odd m) i)).2

/-- Both regulators of the next even row, with the literal unequal-width walls. -/
theorem section4_unequal_regulators {Ω : Type*} {n m : ℕ}
    (X Kplus Kminus : Time → Ω → HalfArray n) (hm : m+1 < n) (ω : Ω)
    (hK : ∀ j : Particle n,
      IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => Kplus t ω j.1 j.2) ∧
      IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => Kminus t ω j.1 j.2)) :
    ∀ i : Fin (m+2),
      IsWallRegulator (fun t => section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) t ω i)
        (((InterlacingWallIndices.unequal (m+1)).lower i).map fun j t =>
          section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω j)
        (fun t => section4Row Kplus (2*m+2) (halfArrayRow_width_even (m+1)) t ω i) ∧
      IsWallRegulator (fun t => section4Row X (2*m+2) (halfArrayRow_width_even (m+1)) t ω i)
        (((InterlacingWallIndices.unequal (m+1)).upper i).map fun j t =>
          section4Row X (2*m+1) (halfArrayRow_width_odd m) t ω j)
        (fun t => section4Row Kminus (2*m+2) (halfArrayRow_width_even (m+1)) t ω i) := by
  intro i
  have hk : 2*m+2 < 2*n-1 := by omega
  constructor
  · apply section4_regulator X hk (by omega) _ _ ω i _ _
      (section4_unequal_lowerNeighbor hm i)
    simpa only [section4Row_apply Kplus hk] using
      (hK (section4Particle hk (halfArrayRow_width_even (m+1)) i)).1
  · apply section4_regulator X hk (by omega) _ _ ω i _ _
      (section4_unequal_upperNeighbor hm i)
    simpa only [section4Row_apply Kminus hk] using
      (hK (section4Particle hk (halfArrayRow_width_even (m+1)) i)).2

/-- Neither side of the scalar bottom row has a genuine neighboring wall. -/
theorem section4_bottom_regulators_zero {Ω : Type*} {n : ℕ}
    (X Kplus Kminus : Time → Ω → HalfArray n) (hn : 0 < n) (ω : Ω)
    (hK : ∀ j : Particle n,
      IsRegulator j (lowerNeighbor j) (fun t => X t ω) (fun t => Kplus t ω j.1 j.2) ∧
      IsRegulator j (upperNeighbor j) (fun t => X t ω) (fun t => Kminus t ω j.1 j.2)) :
    ∀ (t : Time) (i : Fin 1),
      section4Row Kplus 0 (halfArrayRow_width_even 0) t ω i = 0 ∧
      section4Row Kminus 0 (halfArrayRow_width_even 0) t ω i = 0 := by
  intro t i
  have hk : 0 < 2*n-1 := by omega
  let j := section4Particle hk (halfArrayRow_width_even 0) i
  have hl : lowerNeighbor j = none := by simp [j, lowerNeighbor, section4Particle]
  have hu : upperNeighbor j = none := by simp [j, upperNeighbor, section4Particle]
  have hp := (hK j).1
  have hm := (hK j).2
  unfold IsRegulator at hp hm
  rw [hl] at hp
  rw [hu] at hm
  constructor
  · rw [section4Row_apply Kplus hk]
    exact hp.2.2.2.1 rfl t
  · rw [section4Row_apply Kminus hk]
    exact hm.2.2.2.1 rfl t

theorem section4_levelDrift_even {n m : ℕ} (hm : m < n)
    (hk : 2*m < 2*n-1) (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (parameter : ℕ → ℝ) (x : ℝ) :
    levelDrift a b ψ (gibbsRatePrefix parameter n) ⟨2*m, hk⟩ x =
      wideDrift a b (ψ (parameter m)) x := by
  simp [levelDrift, gibbsRatePrefix, hm]

theorem section4_levelDrift_odd {n m : ℕ} (hm : m + 1 < n)
    (hk : 2*m+1 < 2*n-1) (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (parameter : ℕ → ℝ) (x : ℝ) :
    levelDrift a b ψ (gibbsRatePrefix parameter n) ⟨2*m+1, hk⟩ x =
      deriv a x - wideDrift a b (ψ (parameter (m+1))) x := by
  have hd : (2*m+1)/2 = m := by omega
  have hp : (2*m+1)%2 = 1 := by omega
  simp [levelDrift, gibbsRatePrefix, hd, hp, hm]

theorem section4_levelDrift_next_even {n m : ℕ} (hm : m + 1 < n)
    (hk : 2*m+2 < 2*n-1) (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (parameter : ℕ → ℝ) (x : ℝ) :
    levelDrift a b ψ (gibbsRatePrefix parameter n) ⟨2*m+2, hk⟩ x =
      wideDrift a b (ψ (parameter (m+1))) x := by
  exact section4_levelDrift_even hm (by omega) a b ψ parameter x

theorem section4_levelDrift_bottom {n : ℕ} (hn : 0 < n)
    (a b : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (parameter : ℕ → ℝ) (x : ℝ) :
    levelDrift a b ψ (gibbsRatePrefix parameter n) ⟨0, by omega⟩ x =
      wideDrift a b (ψ (parameter 0)) x :=
  section4_levelDrift_even hn (by omega) a b ψ parameter x

end MatrixBMDrift
