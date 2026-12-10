module

public import MatrixBMDrift.Section5BesqArrayOriginPushCoordinates
public import MatrixBMDrift.Section5BesqArrayOriginPushLayers
public import MatrixBMDrift.Section5BesqEntrancePathAttach

/-! The source carrier fits in the product of physical speed-scale pair
boxes, with its actual top maximum as the common bound. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift

/-- The dimension of the remaining pair box is precisely the total
start-derivative power of the top determinant. -/
theorem card_besqOriginPairSlot (j : ℕ) :
    Fintype.card (BesqOriginPairSlot j) = ∑ i : Fin (j+1), i.val := by
  rw [Fintype.card_sigma,Fin.sum_univ_succ]
  simp only [Fintype.card_fin,Fin.val_zero,Fin.val_succ,zero_add]

/-- Read the literal odd particle of the selected pair. -/
theorem besqOriginArrayPairEquiv_fst (j : ℕ) (x : HalfArray (j+1)) (p : BesqOriginPairSlot j) :
    ((besqOriginArrayPairEquiv j x).2 p).1 =
      x (besqOriginPairParticle p 0).1 (besqOriginPairParticle p 0).2 := rfl

/-- Read the literal even particle of the selected pair. -/
theorem besqOriginArrayPairEquiv_snd (j : ℕ) (x : HalfArray (j+1)) (p : BesqOriginPairSlot j) :
    ((besqOriginArrayPairEquiv j x).2 p).2 =
      x (besqOriginPairParticle p 1).1 (besqOriginPairParticle p 1).2 := rfl

/-- All physical lower-pair coordinates lie in the ordered box determined
by the largest top-row particle. -/
theorem besqOriginArrayPairEquiv_pairBox (j : ℕ) {x : HalfArray (j+1)} (hx : InHalfArray x)
    (p : BesqOriginPairSlot j) :
    let z := besqOriginArrayPairEquiv j x
    let q := z.2 p
    0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ z.1 (Fin.last j) := by
  dsimp only
  constructor
  · rw [besqOriginArrayPairEquiv_fst]
    exact (hx.1 _).1 _
  constructor
  · rw [besqOriginArrayPairEquiv_pairs]
    exact (AppendixB.array_layer_geometry hx (Nat.succ_lt_succ p.1.isLt)).2.2.2.1.1 p.2
  · rw [besqOriginArrayPairEquiv_snd,besqOriginArrayPairEquiv_top]
    let a := besqOriginPairParticle p 1
    have hn : x a.1 a.2 ≤ ‖x‖ := by
      rw [← abs_of_pos ((hx.1 a.1).1 a.2),← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm x _)
    exact hn.trans (norm_halfArray_le_topRight (Nat.succ_pos j) hx)

/-- The full removed-rate interaction factor is the product of exactly
one speed and one scale factor for every paired slot. -/
theorem besqOriginArrayPairEquiv_power (j : ℕ) (ν : ℝ) (x : HalfArray (j+1)) :
    (∏ k ∈ Finset.range j, besqGibbsPowerLayerWeight ν x k) =
      ∏ p : BesqOriginPairSlot j,
        speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) ((besqOriginArrayPairEquiv j x).2 p).1 *
        scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) ((besqOriginArrayPairEquiv j x).2 p).2 := by
  simp_rw [besqOriginArrayPairEquiv_pairs]
  rw [Fintype.prod_sigma]
  let F (k i : ℕ) := speedDensity (fun z => 2*z) (fun _ => 2*(ν+1)) (arrayAt x (2*k) i) *
    scaleDensity (fun z => 2*z) (fun _ => 2*(ν+1)) (arrayAt x (2*k+1) i)
  change (∏ k ∈ Finset.range j, ∏ i ∈ Finset.range (k+1), F k i) =
    ∏ k : Fin j, ∏ i : Fin (k.val+1), F k.val i.val
  rw [← Fin.prod_univ_eq_prod_range (fun k => ∏ i ∈ Finset.range (k+1), F k i)]
  apply Finset.prod_congr rfl
  intro k _
  exact (Fin.prod_univ_eq_prod_range (F k.val) (k.val+1)).symm

/-- Any even paper-level particle is the second coordinate of exactly its
physical lower pair. -/
theorem exists_besqOriginPairParticle_one (j : ℕ) (i : Particle (j+1)) (h : i.1.val % 2 = 1) :
    ∃ p : BesqOriginPairSlot j, besqOriginPairParticle p 1 = i := by
  have hi := i.1.isLt
  let a : Fin j := ⟨i.1.val/2,by omega⟩
  let b : Fin (a.val+1) := ⟨i.2.val,by have := i.2.isLt; dsimp [a,rowWidth] at *; omega⟩
  refine ⟨⟨a,b⟩,besqOriginParticle_eq ?_ rfl⟩
  change 2*(i.1.val/2)+1 = i.1.val
  omega

/-- An odd paper-level particle is a first pair coordinate or an
actual top-row coordinate. -/
theorem besqOriginOddParticle_cases (j : ℕ) (i : Particle (j+1)) (h : i.1.val % 2 = 0) :
    (∃ p : BesqOriginPairSlot j, besqOriginPairParticle p 0 = i) ∨
      ∃ k : Fin (j+1), besqOriginPairParticleEquiv j (Sum.inl k) = i := by
  have hi := i.1.isLt
  by_cases hTop : i.1.val = 2*j
  · right
    have hw : rowWidth i.1 = j+1 := by dsimp [rowWidth]; omega
    refine ⟨Fin.cast hw i.2,besqOriginParticle_eq ?_ rfl⟩
    change 2*(j+1)-2 = i.1.val
    omega
  · left
    let a : Fin j := ⟨i.1.val/2,by omega⟩
    let b : Fin (a.val+1) := ⟨i.2.val,by have := i.2.isLt; dsimp [a,rowWidth] at *; omega⟩
    refine ⟨⟨a,b⟩,besqOriginParticle_eq ?_ rfl⟩
    change 2*(i.1.val/2)+0 = i.1.val
    omega

/-- Every genuine moving-wall contact joins an odd paper level and an even
paper level in the original neighbor indexing. -/
theorem besqOrigin_neighbor_parity {n : ℕ} (i j : Particle n)
    (h : lowerNeighbor i = some (j.1.val,j.2.val) ∨ upperNeighbor i = some (j.1.val,j.2.val)) :
    (i.1.val % 2 = 0 ∧ j.1.val % 2 = 1) ∨ (i.1.val % 2 = 1 ∧ j.1.val % 2 = 0) := by
  have hPred : j.1.val + 1 = i.1.val := by
    rcases h with hl | hu
    · unfold lowerNeighbor at hl
      dsimp only at hl
      split_ifs at hl <;> simp_all <;> omega
    · unfold upperNeighbor at hu
      dsimp only at hu
      split_ifs at hu <;> simp_all <;> omega
  omega

end MatrixBMDrift
