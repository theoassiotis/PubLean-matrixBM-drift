module

public import MatrixBMDrift.AppendixBArrayFactorial
public import MatrixBMDrift.Section4LocalTimeGibbsCoordinates

/-! Lebesgue coordinates of the actual half-array, partitioned into the
top row and the physical odd/even pairs used by the entrance density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift

/-- One slot for every pair of lower coordinates of equal-width layers. -/
abbrev BesqOriginPairSlot (j : ℕ) := Σ k : Fin j, Fin (k.val+1)

/-- Physical lower level and index of a paired coordinate. -/
def besqOriginPairParticle {j : ℕ} (p : BesqOriginPairSlot j) (side : Fin 2) : Particle (j+1) :=
  ⟨⟨2*p.1.val+side.val,by have := p.1.isLt; have := side.isLt; omega⟩,
    ⟨p.2.val,by
      have hp := p.2.isLt
      have hs := side.isLt
      dsimp [rowWidth]
      omega⟩⟩

theorem besqOriginParticle_eq {n : ℕ} {p q : Particle n}
    (hLevel : p.1.val = q.1.val) (hIndex : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨k,i⟩
  rcases q with ⟨l,r⟩
  have h : k = l := Fin.ext hLevel
  subst l
  exact congrArg (Sigma.mk k) (Fin.ext hIndex)

/-- The exact permutation of scalar particle slots. -/
def besqOriginPairParticleEquiv (j : ℕ) :
    Fin (j+1) ⊕ (Σ p : BesqOriginPairSlot j, Fin 2) ≃ Particle (j+1) :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨topLevel (Nat.succ_pos j),Fin.cast (rowWidth_top (Nat.succ_pos j)).symm i⟩)
      (fun p => besqOriginPairParticle p.1 p.2)) (by
    constructor
    · intro a b hab
      have hl := congrArg (fun q : Particle (j+1) => q.1.val) hab
      have hi := congrArg (fun q : Particle (j+1) => q.2.val) hab
      rcases a with i | ⟨⟨k,i⟩,s⟩ <;> rcases b with r | ⟨⟨l,r⟩,u⟩
      · exact congrArg Sum.inl (Fin.ext hi)
      · have hl' : 2*(j+1)-2 = 2*l.val+u.val := hl
        omega
      · have hl' : 2*k.val+s.val = 2*(j+1)-2 := hl
        omega
      · have hLevel : 2*k.val+s.val = 2*l.val+u.val := hl
        have hk : k = l := Fin.ext (by omega)
        have hs : s = u := Fin.ext (by omega)
        subst l
        subst u
        have hr : i = r := Fin.ext hi
        subst r
        rfl
    · rintro ⟨k,i⟩
      by_cases hk : k.val = 2*j
      · have hw : rowWidth k = j+1 := by dsimp [rowWidth]; omega
        refine ⟨Sum.inl (Fin.cast hw i),?_⟩
        apply besqOriginParticle_eq
        · change 2*(j+1)-2 = k.val
          omega
        · rfl
      · let a : Fin j := ⟨k.val/2,by have := k.isLt; omega⟩
        let s : Fin 2 := ⟨k.val%2,by omega⟩
        let b : Fin (a.val+1) := ⟨i.val,by have := i.isLt; dsimp [a,rowWidth] at *; omega⟩
        refine ⟨Sum.inr ⟨⟨a,b⟩,s⟩,?_⟩
        apply besqOriginParticle_eq
        · change 2*(k.val/2)+k.val%2 = k.val
          omega
        · rfl)

/-- The lower scalar coordinates may be read as pairs, with product
Lebesgue measure in each pair. -/
def besqOriginPairPoints (j : ℕ) :
    ((Σ p : BesqOriginPairSlot j, Fin 2) → ℝ) ≃ᵐ (BesqOriginPairSlot j → ℝ × ℝ) :=
  (MeasurableEquiv.piCurry (fun (_ : BesqOriginPairSlot j) (_ : Fin 2) => ℝ)).trans
    (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.finTwoArrow)

private theorem measurePreserving_besqOriginPairPoints (j : ℕ) :
    MeasurePreserving (besqOriginPairPoints j) := by
  have h1 := (measurePreserving_piUncurry
    (fun (_ : BesqOriginPairSlot j) (_ : Fin 2) => (volume : Measure ℝ))).symm
      (MeasurableEquiv.piCurry (fun (_ : BesqOriginPairSlot j) (_ : Fin 2) => ℝ)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight
      (fun _ : BesqOriginPairSlot j => (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ))) :=
    volume_preserving_pi (fun _ : BesqOriginPairSlot j => volume_preserving_piFinTwo (fun _ => ℝ))
  exact h2.comp h1

/-- The top row and the paired lower coordinates, as a Lebesgue isomorphism
on the whole actual half-array carrier. -/
def besqOriginArrayPairEquiv (j : ℕ) :
    HalfArray (j+1) ≃ᵐ Row (j+1) × (BesqOriginPairSlot j → ℝ × ℝ) :=
  (AppendixB.arrayCurryEquiv (j+1)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Particle (j+1) => ℝ) (besqOriginPairParticleEquiv j)).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (j+1) ⊕ (Σ p : BesqOriginPairSlot j, Fin 2) => ℝ)).trans
        ((MeasurableEquiv.refl (Row (j+1))).prodCongr (besqOriginPairPoints j))))

/-- Reordering the scalar slots introduces no Jacobian. -/
theorem measurePreserving_besqOriginArrayPairEquiv (j : ℕ) :
    MeasurePreserving (besqOriginArrayPairEquiv j) := by
  have hFlat := (AppendixB.measurePreserving_arrayCurryEquiv (j+1)).symm (AppendixB.arrayCurryEquiv (j+1))
  have hIndex := (volume_measurePreserving_piCongrLeft
    (fun _ : Particle (j+1) => ℝ) (besqOriginPairParticleEquiv j)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Particle (j+1) => ℝ) (besqOriginPairParticleEquiv j))
  have hSplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (j+1) ⊕ (Σ p : BesqOriginPairSlot j, Fin 2) => ℝ)
  have hPair := (MeasurePreserving.id (μ := (volume : Measure (Row (j+1))))).prod
    (measurePreserving_besqOriginPairPoints j)
  exact hPair.comp (hSplit.comp (hIndex.comp hFlat))

/-- The first projection is literally the physical top row. -/
theorem besqOriginArrayPairEquiv_top (j : ℕ) (x : HalfArray (j+1)) :
    (besqOriginArrayPairEquiv j x).1 = topRow (Nat.succ_pos j) x := by
  funext i
  rfl

/-- The two components of the pair are the literal adjacent physical
particles, indexed by their paper level and column. -/
theorem besqOriginArrayPairEquiv_pairs (j : ℕ) (x : HalfArray (j+1)) (p : BesqOriginPairSlot j) :
    (besqOriginArrayPairEquiv j x).2 p =
      (arrayAt x (2*p.1.val) p.2.val,arrayAt x (2*p.1.val+1) p.2.val) := by
  have h0 : 2*p.1.val < 2*(j+1)-1 := by have := p.1.isLt; omega
  have h1 : 2*p.1.val+1 < 2*(j+1)-1 := by have := p.1.isLt; omega
  have h0' : p.2.val < rowWidth (⟨2*p.1.val,h0⟩ : Level (j+1)) := by
    have := p.2.isLt
    dsimp [rowWidth]
    omega
  have h1' : p.2.val < rowWidth (⟨2*p.1.val+1,h1⟩ : Level (j+1)) := by
    have := p.2.isLt
    dsimp [rowWidth]
    omega
  simp only [arrayAt,dite_eq_left h0,dite_eq_left h0',dite_eq_left h1,dite_eq_left h1']
  rfl

end MatrixBMDrift
