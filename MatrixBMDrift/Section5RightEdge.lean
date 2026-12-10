module

public import MatrixBMDrift.Section4ArrayRowGeometry

/-! The actual right edge in §5.3 of arXiv:2107.05028v2. Indices here start
at zero. The regulators retain the normalization of `IsReflectedHalfArray`;
no additional local-time convention or uniqueness assertion is introduced. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace MatrixBMDrift

/-- Last particle at level `k`, whose row has `(k+2)/2` entries. -/
def section5RightEdgeIndex {n : ℕ} (k : Level n) : Fin (rowWidth k) :=
  ⟨k.val / 2, by change k.val / 2 < (k.val+2)/2; omega⟩

def section5RightEdgeParticle {n : ℕ} (k : Level n) : Particle n :=
  ⟨k, section5RightEdgeIndex k⟩

/-- The §5.3 map selecting the rightmost particle at every level. -/
def section5RightEdge {n : ℕ} (x : HalfArray n) : Row (2*n-1) :=
  fun k => x k (section5RightEdgeIndex k)

@[simp] theorem section5RightEdgeIndex_last {n : ℕ} (k : Level n) :
    (section5RightEdgeIndex k).val + 1 = rowWidth k := by
  simp only [section5RightEdgeIndex, rowWidth]
  omega

theorem section5RightEdgeParticle_injective {n : ℕ} :
    Function.Injective (@section5RightEdgeParticle n) := by
  intro k l h
  exact congrArg Sigma.fst h

@[fun_prop] theorem measurable_section5RightEdge {n : ℕ} :
    Measurable (@section5RightEdge n) :=
  Measurable.of_eval fun k =>
    (measurable_pi_apply (section5RightEdgeIndex k)).comp (measurable_pi_apply k)

@[fun_prop] theorem continuous_section5RightEdge {n : ℕ} :
    Continuous (@section5RightEdge n) :=
  continuous_pi fun k =>
    (continuous_apply (section5RightEdgeIndex k)).comp (continuous_apply k)

/-- The preceding level exists at every nonbottom edge particle. -/
def section5RightEdgePrevious {n : ℕ} (k : Level n) (_hk : k.val ≠ 0) : Level n :=
  ⟨k.val-1, by have := k.isLt; omega⟩

@[simp] theorem section5RightEdge_upperNeighbor {n : ℕ} (k : Level n) :
    upperNeighbor (section5RightEdgeParticle k) = none := by
  simp only [upperNeighbor, section5RightEdgeParticle, section5RightEdgeIndex, rowWidth]
  have he : k.val / 2 + 1 = (k.val+2)/2 := by omega
  simp only [he, lt_self_iff_false, ite_self, ite_false]

@[simp] theorem section5RightEdge_lowerNeighbor_zero {n : ℕ} (k : Level n)
    (hk : k.val = 0) : lowerNeighbor (section5RightEdgeParticle k) = none := by
  simp [lowerNeighbor, section5RightEdgeParticle, hk]

theorem section5RightEdge_lowerNeighbor {n : ℕ} (k : Level n) (hk : k.val ≠ 0) :
    lowerNeighbor (section5RightEdgeParticle k) =
      some ((section5RightEdgePrevious k hk).val,
        (section5RightEdgeIndex (section5RightEdgePrevious k hk)).val) := by
  simp only [lowerNeighbor, section5RightEdgeParticle, section5RightEdgeIndex,
    section5RightEdgePrevious, hk, ite_false]
  split_ifs <;> congr 2 <;> omega

@[simp] theorem section5RightEdge_arrayAt {n : ℕ} (x : HalfArray n) (k : Level n) :
    arrayAt x k.val (section5RightEdgeIndex k).val = section5RightEdge x k := by
  simp [arrayAt, k.isLt, (section5RightEdgeIndex k).isLt, section5RightEdge]

/-- The lower wall of a nonbottom edge particle is exactly the preceding
edge particle, including at the alternating equal-width rows. -/
theorem section5RightEdge_lowerWall {n : ℕ} (X : Time → HalfArray n)
    (k : Level n) (hk : k.val ≠ 0) :
    ((lowerNeighbor (section5RightEdgeParticle k)).map
      (fun v t => arrayAt (X t) v.1 v.2)) =
      some (fun t => section5RightEdge (X t) (section5RightEdgePrevious k hk)) := by
  rw [section5RightEdge_lowerNeighbor k hk]
  simp

theorem section5RightEdge_preceding_le {n : ℕ} {x : HalfArray n}
    (hx : InHalfArray x) (k : Level n) (hk : k.val ≠ 0) :
    section5RightEdge x (section5RightEdgePrevious k hk) ≤ section5RightEdge x k := by
  have h := (hx.2 (section5RightEdgeParticle k)).1
    ((section5RightEdgePrevious k hk).val,
      (section5RightEdgeIndex (section5RightEdgePrevious k hk)).val)
    (by rw [section5RightEdge_lowerNeighbor k hk]; simp)
  simpa [section5RightEdgeParticle, section5RightEdge] using h

/-- In the actual half-array the edge lies in the weak ordered chamber.
Adjacent edge particles may touch; strict ordering is not assumed. -/
theorem section5RightEdge_mem_closedChamber {n : ℕ} {x : HalfArray n}
    (hx : InHalfArray x) : section5RightEdge x ∈ closedChamber (2*n-1) := by
  refine ⟨fun k => le_of_lt ((hx.1 k).1 (section5RightEdgeIndex k)), ?_⟩
  have hle : ∀ (m : ℕ) (hm : m < 2*n-1) (j : Level n), j.val ≤ m →
      section5RightEdge x j ≤ section5RightEdge x ⟨m,hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm j hj
      have he : j = ⟨0,hm⟩ := Fin.ext (by change j.val = 0; omega)
      simp [he]
    | succ m ih =>
      intro hm j hj
      by_cases he : j.val = m+1
      · have he' : j = ⟨m+1,hm⟩ := Fin.ext he
        simp [he']
      · have hm' : m < 2*n-1 := by omega
        have hprev := section5RightEdge_preceding_le hx (⟨m+1,hm⟩ : Level n) (by simp)
        have hprev' : section5RightEdgePrevious (⟨m+1,hm⟩ : Level n) (by simp) =
            (⟨m,hm'⟩ : Level n) := Fin.ext (by simp [section5RightEdgePrevious])
        rw [hprev'] at hprev
        exact (ih hm' j (by omega)).trans hprev
  intro i j hij
  exact hle j.val j.isLt i hij

/-- The one permitted lower wall for equation (48). -/
def section5RightEdgeWall {n : ℕ} (X : Time → HalfArray n) (k : Level n) :
    Option (Time → ℝ) :=
  if hk : k.val = 0 then none else
    some (fun t => section5RightEdge (X t) (section5RightEdgePrevious k hk))

theorem section5RightEdge_lowerWall_all {n : ℕ} (X : Time → HalfArray n)
    (k : Level n) :
    ((lowerNeighbor (section5RightEdgeParticle k)).map
      (fun v t => arrayAt (X t) v.1 v.2)) = section5RightEdgeWall X k := by
  by_cases hk : k.val = 0
  · simp [section5RightEdge_lowerNeighbor_zero k hk, section5RightEdgeWall, hk]
  · simp [section5RightEdge_lowerWall X k hk, section5RightEdgeWall, hk]

/-- Exact all-time edge regulators inherited from the original array: no
upper regulator, previous-edge lower wall, and zero bottom regulator. -/
theorem section5RightEdge_regulators {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W Kplus Kminus a b) :
    ∀ᵐ ω ∂P,
      Continuous (fun t => section5RightEdge (X t ω)) ∧
      (∀ t, section5RightEdge (X t ω) ∈ closedChamber (2*n-1)) ∧
      ∀ k : Level n,
        IsWallRegulator (fun t => section5RightEdge (X t ω) k)
          (section5RightEdgeWall (fun t => X t ω) k)
          (fun t => section5RightEdge (Kplus t ω) k) ∧
        (∀ t, section5RightEdge (Kminus t ω) k = 0) ∧
        (k.val = 0 → ∀ t, section5RightEdge (Kplus t ω) k = 0) := by
  rcases h with ⟨hP,hW,hX0,hBrown,hInd,hFresh,hAdapt,hGeom,hSum⟩
  filter_upwards [hGeom] with ω hω
  refine ⟨continuous_section5RightEdge.comp hω.2.1,
    fun t => section5RightEdge_mem_closedChamber (hω.1 t), ?_⟩
  intro k
  have hp := (hω.2.2 (section5RightEdgeParticle k)).1
  have hm := (hω.2.2 (section5RightEdgeParticle k)).2
  change IsWallRegulator _ _ _ at hp hm
  rw [section5RightEdge_lowerWall_all] at hp
  simp only [section5RightEdge_upperNeighbor, Option.map_none] at hm
  refine ⟨hp, hm.2.2.2.1 rfl, ?_⟩
  intro hk
  exact hp.2.2.2.1 (by simp [section5RightEdgeWall, hk])

/-- The selected drivers are the original independent standard Brownian
motions, independent of the selected initial array state. -/
theorem section5RightEdge_drivers {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W Kplus Kminus a b) :
    (∀ k, IsBrownianReal (fun t ω => section5RightEdge (W t ω) k) P) ∧
    iIndepFun (fun (k : Level n) ω t => section5RightEdge (W t ω) k) P ∧
    IndepFun (fun ω => section5RightEdge (X 0 ω))
      (fun ω t => section5RightEdge (W t ω)) P := by
  rcases h with ⟨hP,hW,hX0,hBrown,hInd,hFresh,hAdapt,hGeom,hSum⟩
  refine ⟨fun k => hBrown (section5RightEdgeParticle k), ?_, ?_⟩
  · exact iIndepFun.precomp section5RightEdgeParticle_injective hInd
  · exact hFresh.comp measurable_section5RightEdge
      (Measurable.of_eval fun t => measurable_section5RightEdge.comp (measurable_pi_apply t))






theorem section5RightEdge_equation48 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X W Kplus Kminus : Time → Ω → HalfArray n}
    {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (h : IsReflectedHalfArray P X W Kplus Kminus a b) (k : Level n) (t : Time) :
    TendstoInMeasure P
      (itoSum (fun u ω => Real.sqrt (2*a (section5RightEdge (X u ω) k)))
        (fun u ω => section5RightEdge (W u ω) k) t) atTop
      (fun ω => section5RightEdge (X t ω) k - section5RightEdge (X 0 ω) k -
        (∫ r in (0 : ℝ)..(t : ℝ), b k (section5RightEdge (X r.toNNReal ω) k)) -
        section5RightEdge (Kplus t ω) k) := by
  have hreg := section5RightEdge_regulators h
  rcases h with ⟨hP,hW,hX0,hBrown,hInd,hFresh,hAdapt,hGeom,hSum⟩
  apply (hSum (section5RightEdgeParticle k) t).congr
  · intro m
    exact ae_of_all _ fun ω => rfl
  · filter_upwards [hreg] with ω hω
    change _ + section5RightEdge (Kminus t ω) k = _
    rw [(hω.2.2 k).2.1 t, add_zero]
    rfl

/-- At the final level the edge readout is exactly the last top-row entry. -/
theorem section5RightEdge_top {n : ℕ} (hn : 0 < n) (x : HalfArray n) :
    section5RightEdge x (topLevel hn) = topRow hn x ⟨n-1, by omega⟩ := by
  change x (topLevel hn) _ = x (topLevel hn) _
  congr 1
  apply Fin.ext
  simp only [section5RightEdgeIndex, Fin.val_cast, topLevel]
  omega

/-- Consequently the final edge coordinate really is the top-row maximum. -/
theorem section5RightEdge_top_isGreatest {n : ℕ} (hn : 0 < n)
    {x : HalfArray n} (hx : InHalfArray x) :
    IsGreatest (Set.range (topRow hn x)) (section5RightEdge x (topLevel hn)) := by
  rw [section5RightEdge_top hn]
  refine ⟨⟨⟨n-1,by omega⟩,rfl⟩, ?_⟩
  rintro z ⟨i,rfl⟩
  apply (topRow_mem_positiveChamber hn hx.1).2.monotone
  change i.val ≤ n-1
  have := i.isLt
  omega

/-- The literal maximum of the finite row, defined without any ordering premise. -/
def section5RowMaximum {n : ℕ} (hn : 0 < n) (x : Row n) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ x

@[fun_prop] theorem continuous_section5RowMaximum {n : ℕ} (hn : 0 < n) :
    Continuous (section5RowMaximum hn) :=
  Continuous.finset_sup'_apply _ (fun i _ => continuous_apply i)

@[fun_prop] theorem measurable_section5RowMaximum {n : ℕ} (hn : 0 < n) :
    Measurable (section5RowMaximum hn) := (continuous_section5RowMaximum hn).measurable

theorem section5RowMaximum_eq_last {n : ℕ} (hn : 0 < n) {x : Row n}
    (hx : Monotone x) : section5RowMaximum hn x = x ⟨n-1,by omega⟩ := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => hx (by have := i.isLt; change i.val ≤ n-1; omega)
  · exact Finset.le_sup' _ (Finset.mem_univ _)

theorem section5RightEdge_top_eq_maximum {n : ℕ} (hn : 0 < n)
    {x : HalfArray n} (hx : InHalfArray x) :
    section5RightEdge x (topLevel hn) = section5RowMaximum hn (topRow hn x) := by
  rw [section5RightEdge_top hn,
    section5RowMaximum_eq_last hn (topRow_mem_positiveChamber hn hx.1).2.monotone]

end MatrixBMDrift
