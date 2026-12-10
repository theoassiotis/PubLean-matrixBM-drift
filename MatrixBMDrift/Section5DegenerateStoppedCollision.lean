module
public import MatrixBMDrift.Section5DegenerateStoppedGlobal

/-! The literal equation(40) same-level collision sensor. Actual compact
collision-prefix equations imply global agreement, with no assumed lifetime,
no cofinal agreement premise, and no strict endpoint geometry for competitors. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
namespace MatrixBMDrift

abbrev DegenerateArrayCollisionPair (n : ℕ) :=
  {p : Σ k : Level n, Fin (rowWidth k) × Fin (rowWidth k) // p.2.1<p.2.2}

/-- Minimum of all actual same-level ordered gaps and the constant1.
No cross-level wall contacts are included. -/
def degenerateArrayCollisionSensor {n : ℕ} (x : HalfArray n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Option (DegenerateArrayCollisionPair n) =>
    p.elim 1 (fun v => x v.val.1 v.val.2.2-x v.val.1 v.val.2.1))

@[fun_prop] theorem continuous_degenerateArrayCollisionSensor (n : ℕ) :
    Continuous (degenerateArrayCollisionSensor (n := n)) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro p _
  cases p with
  | none => exact continuous_const
  | some p =>
      change Continuous (fun x : HalfArray n => x p.val.1 p.val.2.2-x p.val.1 p.val.2.1)
      fun_prop

theorem degenerateArrayCollisionSensor_positive_iff {n : ℕ} (x : HalfArray n) :
    0<degenerateArrayCollisionSensor x ↔ ∀ k : Level n, StrictMono (x k) := by
  unfold degenerateArrayCollisionSensor
  rw [Finset.lt_inf'_iff]
  constructor
  · intro h k i j hij
    have hh := h (some ⟨⟨k,i,j⟩,hij⟩) (Finset.mem_univ _)
    exact sub_pos.mp hh
  · intro h p _
    cases p with
    | none => exact zero_lt_one
    | some p => exact sub_pos.mpr (h p.val.1 p.property)

theorem InHalfArray.collisionSensor_positive {n : ℕ} {x : HalfArray n} (hx : InHalfArray x) :
    0<degenerateArrayCollisionSensor x :=
  (degenerateArrayCollisionSensor_positive_iff x).mpr fun k => (hx.1 k).2

/-- Literal capped equation(40) collision clocks never fire on a path
whose rows are all strictly ordered. -/
theorem degenerateArrayCollisionClock_eq_cap {Ω : Type*} {n : ℕ}
    (Y : Time → Ω → HalfArray n) (ω : Ω)
    (hY : ∀ t k, StrictMono (Y t ω k)) (T : Time) :
    boundedClosedExitTime (fun t ω => degenerateArrayCollisionSensor (Y t ω)) T ω=T := by
  unfold boundedClosedExitTime
  have he : {s : Time | s≤T ∧ degenerateArrayCollisionSensor (Y s ω)≤0}=∅ := by
    ext s
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_and]
    intro _ hn
    exact (not_le_of_gt ((degenerateArrayCollisionSensor_positive_iff (Y s ω)).mpr (hY s))) hn
  rw [he,empty_union,csInf_singleton]

/-- An arbitrary actual stopped competitor only has to furnish the original
coordinate equations through its OWN same-level collision/finite-box clocks.
These clocks are then proved to cover every time by comparison with the
constructed noncolliding array. Both original individual pushes agree. -/
theorem degenerateStrong_compare_collision_stopped_competitor
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U Y LP UP : Time → Ω → HalfArray n} {a b : ℝ → ℝ}
    (h : IsReflectedHalfArray P X W L U a (degenerateArrayDrift a b))
    (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (hYa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => Y t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (S : ∀ k : ℕ, DegenerateStoppedCompetitor h
      (fun ω => -(degenerateStoppedRadius X Y k ω+1))
      (fun ω => degenerateStoppedRadius X Y k ω+1)
      (boundedClosedExitTime
        (degenerateStoppedBoxSensor X Y (fun t ω => degenerateArrayCollisionSensor (Y t ω)) k) (k+1)) Y LP UP)
    (h0 : X 0 =ᵐ[P] Y 0) :
    (∀ᵐ ω ∂P, ∀ t, X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, ¬DegenerateArraySameLevelCollision (Y t ω)) := by
  let q := fun t ω => degenerateArrayCollisionSensor (Y t ω)
  have hqa : StronglyAdapted (degenerateStoppedOriginalFiltration h)
      (fun t (ω : NullMeasurableSpace Ω P) => q t ω) := fun t =>
    (continuous_degenerateArrayCollisionSensor n).comp_stronglyMeasurable (hYa t)
  have hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω) :=
    hYc.mono fun ω hy => (continuous_degenerateArrayCollisionSensor n).comp hy
  have hXc := h.2.2.2.2.2.2.2.1.mono fun _ hg => hg.2.1
  have hq0 : ∀ᵐ ω ∂P, 0≤q 0 ω := by
    filter_upwards [h.2.2.2.2.2.2.2.1,h0] with ω hg he
    dsimp [q]
    rw [← he]
    exact (hg.1 0).collisionSensor_positive.le
  have hBounds (k : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤
      boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1) ω,
      ∀ j : Particle n, -(degenerateStoppedRadius X Y k ω+1)<X t ω j.1 j.2 ∧
        X t ω j.1 j.2<degenerateStoppedRadius X Y k ω+1 := by
    filter_upwards [hXc,hYc,hqc,hq0] with ω hx hy hq h0 t ht j
    exact (degenerateStoppedBoxSensor_bounds k (k+1) ω hx hy hq h0 t ht j).1
  have hCompare (k : ℕ) := degenerateStrong_compare_stopped_competitor h R hYW hYWD
    (fun ω => by linarith [degenerateStoppedRadius_positive X Y k ω])
    (degenerateStoppedBoxSensor X Y q k) (k+1)
    (degenerateStoppedBoxSensor_adapted h.degenerateStopped_positions_adapted hYa hqa k)
    (by
      filter_upwards [hXc,hYc,hqc] with ω hx hy hq
      exact degenerateStoppedBoxSensor_continuous k ω hx hy hq)
    (hBounds k) (S k) h0
  have hAll : ∀ᵐ ω ∂P, ∀ t, X t ω=Y t ω ∧ L t ω=LP t ω ∧ U t ω=UP t ω := by
    filter_upwards [ae_all_iff.mpr hCompare,h.2.2.2.2.2.2.2.1,hYc,hqc] with ω hc hg hy hq t
    obtain ⟨C,hC⟩ := (isCompact_Icc.image hg.2.1).isBounded.exists_norm_le
    obtain ⟨k,hk⟩ := exists_nat_gt (max (t:ℝ) C)
    let cut := boundedClosedExitTime (degenerateStoppedBoxSensor X Y q k) (k+1) ω
    have htCap : t<(k+1:Time) := by
      have hh : (t:ℝ)<k := (le_max_left _ _).trans_lt hk
      exact_mod_cast hh.trans (by norm_num : (k:ℝ)<k+1)
    have hxB (s : Time) (hs : s≤t) : ‖X s ω‖<degenerateStoppedRadius X Y k ω := by
      have hh := hC (X s ω) (mem_image_of_mem _ (show s∈Icc 0 t from ⟨bot_le,hs⟩))
      have hck : C<(k:ℝ) := (le_max_right _ _).trans_lt hk
      unfold degenerateStoppedRadius
      linarith [norm_nonneg (X 0 ω),norm_nonneg (Y 0 ω)]
    have htCut : t≤cut := by
      by_contra hn
      have hcut : cut<t := lt_of_not_ge hn
      have hEq := (hc k cut le_rfl).1
      have hPos : 0<degenerateStoppedBoxSensor X Y q k cut ω := by
        unfold degenerateStoppedBoxSensor
        apply lt_min
        · dsimp only [q]
          rw [← hEq]
          exact (hg.1 cut).collisionSensor_positive
        · rw [← hEq]
          exact lt_min (sub_pos.mpr (hxB cut hcut.le)) (sub_pos.mpr (hxB cut hcut.le))
      have hTouch := boundedClosedExitTime_touch (degenerateStoppedBoxSensor X Y q k) (k+1) ω
        (degenerateStoppedBoxSensor_continuous k ω hg.2.1 hy hq) (hcut.trans htCap)
      exact (not_le_of_gt hPos) hTouch
    exact hc k t htCut
  refine ⟨hAll,?_⟩
  filter_upwards [hAll,h.2.2.2.2.2.2.2.1] with ω he hg t
  rw [← (he t).1]
  exact (hg.1 t).no_sameLevelCollision

end MatrixBMDrift
