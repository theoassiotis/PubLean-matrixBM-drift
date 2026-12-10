module

public import MatrixBMDrift.CentralSpectralTranslationWeylGaussian

/-! Appending a Hermitian row and column preserves the independent-entry
Lebesgue normalization, with no numerical Jacobian factor. -/

@[expose] public section
noncomputable section

open Matrix MeasureTheory OV.MatrixModel
open scoped ENNReal

namespace MatrixBMDrift

/-- The strict upper entries after adjoining the final index consist of the
old strict upper entries and the new upper-right column. -/
def wishartStrictUpperSuccEquiv (n : ℕ) :
    StrictUpperIndex n ⊕ Fin n ≃ StrictUpperIndex (n+1) :=
  Equiv.ofBijective (fun x => match x with
    | .inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩
    | .inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩) (by
      constructor
      · intro x y h
        cases x with
        | inl p =>
          cases y with
          | inl q =>
            congr 1
            apply Subtype.ext
            apply Prod.ext <;> apply Fin.ext
            · exact congrArg (fun p : StrictUpperIndex (n+1) => p.1.1.val) h
            · exact congrArg (fun p : StrictUpperIndex (n+1) => p.1.2.val) h
          | inr j =>
            have hval := congrArg (fun p : StrictUpperIndex (n+1) => p.1.2.val) h
            dsimp at hval
            omega
        | inr i =>
          cases y with
          | inl q =>
            have hval := congrArg (fun p : StrictUpperIndex (n+1) => p.1.2.val) h
            dsimp at hval
            omega
          | inr j =>
            congr 1
            apply Fin.ext
            exact congrArg (fun p : StrictUpperIndex (n+1) => p.1.1.val) h
      · intro p
        by_cases hj : p.1.2.val < n
        · let q : StrictUpperIndex n :=
            ⟨(⟨p.1.1.val, lt_trans p.2 hj⟩, ⟨p.1.2.val, hj⟩), p.2⟩
          refine ⟨.inl q, ?_⟩
          apply Subtype.ext
          rfl
        · have hj' : p.1.2.val = n := by omega
          let i : Fin n := ⟨p.1.1.val, by have := p.2; change p.1.1.val < p.1.2.val at this; omega⟩
          refine ⟨.inr i, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact Fin.ext hj'.symm)

@[simp] theorem wishartStrictUpperSuccEquiv_inl (n : ℕ) (p : StrictUpperIndex n) :
    wishartStrictUpperSuccEquiv n (.inl p) =
      ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩ := rfl

@[simp] theorem wishartStrictUpperSuccEquiv_inr (n : ℕ) (i : Fin n) :
    wishartStrictUpperSuccEquiv n (.inr i) =
      ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩ := rfl

/-- Combining the old and new upper entries is a coordinate permutation. -/
def wishartUpperBlockEquiv (n : ℕ) :
    ((StrictUpperIndex n → ℂ) × (Fin n → ℂ)) ≃ᵐ
      (StrictUpperIndex (n+1) → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictUpperIndex n ⊕ Fin n => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndex (n+1) => ℂ)
      (wishartStrictUpperSuccEquiv n))

theorem wishartUpperBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartUpperBlockEquiv n) volume volume := by
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : StrictUpperIndex (n+1) => ℂ) (wishartStrictUpperSuccEquiv n)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : StrictUpperIndex n ⊕ Fin n => ℂ))

@[simp] theorem wishartUpperBlockEquiv_old (n : ℕ)
    (u : StrictUpperIndex n → ℂ) (b : Fin n → ℂ) (p : StrictUpperIndex n) :
    wishartUpperBlockEquiv n (u, b)
      ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩ = u p := by
  change (MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndex (n+1) => ℂ)
    (wishartStrictUpperSuccEquiv n))
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : StrictUpperIndex n ⊕ Fin n => ℂ)).symm (u, b))
      (wishartStrictUpperSuccEquiv n (.inl p)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem wishartUpperBlockEquiv_new (n : ℕ)
    (u : StrictUpperIndex n → ℂ) (b : Fin n → ℂ) (i : Fin n) :
    wishartUpperBlockEquiv n (u, b)
      ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩ = b i := by
  change (MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndex (n+1) => ℂ)
    (wishartStrictUpperSuccEquiv n))
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : StrictUpperIndex n ⊕ Fin n => ℂ)).symm (u, b))
      (wishartStrictUpperSuccEquiv n (.inr i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Adjoin a real last diagonal entry. -/
def wishartDiagonalBlockEquiv (n : ℕ) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm

theorem wishartDiagonalBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartDiagonalBlockEquiv n) volume volume := by
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm.comp
    Measure.measurePreserving_swap

@[simp] theorem wishartDiagonalBlockEquiv_old (n : ℕ)
    (d : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    wishartDiagonalBlockEquiv n (d, c) i.castSucc = d i := by
  simp [wishartDiagonalBlockEquiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]

@[simp] theorem wishartDiagonalBlockEquiv_last (n : ℕ)
    (d : Fin n → ℝ) (c : ℝ) :
    wishartDiagonalBlockEquiv n (d, c) (Fin.last n) = c := by
  simp [wishartDiagonalBlockEquiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]

def wishartBlockReorder (D U B C : Type*)
    [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace C] :
    ((D × U) × (B × C)) ≃ᵐ ((D × C) × (U × B)) where
  toFun x := ((x.1.1, x.2.2), (x.1.2, x.2.1))
  invFun x := ((x.1.1, x.2.1), (x.2.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun x : ((D × U) × (B × C)) => ((x.1.1, x.2.2), (x.1.2, x.2.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : ((D × C) × (U × B)) => ((x.1.1, x.2.1), (x.2.2, x.1.2)))
    fun_prop

theorem wishartBlockReorder_measurePreserving (D U B C : Type*)
    [MeasureSpace D] [MeasureSpace U] [MeasureSpace B] [MeasureSpace C]
    [SigmaFinite (volume : Measure D)] [SigmaFinite (volume : Measure U)]
    [SigmaFinite (volume : Measure B)] [SigmaFinite (volume : Measure C)] :
    MeasurePreserving (wishartBlockReorder D U B C) volume volume := by
  have h1 := volume_preserving_prodAssoc (α₁ := D) (β₁ := U) (γ₁ := B × C)
  have h2 := (MeasurePreserving.id (volume : Measure D)).prod
    (volume_preserving_prodAssoc (α₁ := U) (β₁ := B) (γ₁ := C)).symm
  have h3 := (MeasurePreserving.id (volume : Measure D)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure (U × B)))
      (ν := (volume : Measure C)))
  have h4 := (volume_preserving_prodAssoc (α₁ := D) (β₁ := C) (γ₁ := U × B)).symm
  exact h4.comp (h3.comp (h2.comp h1))

/-- Independent entry coordinates for adjoining one Hermitian row and column. -/
def wishartHermitianEntryBlockEquiv (n : ℕ) :
    (HermitianEntryCoordinates n × ((Fin n → ℂ) × ℝ)) ≃ᵐ
      HermitianEntryCoordinates (n+1) :=
  (wishartBlockReorder (Fin n → ℝ) (StrictUpperIndex n → ℂ) (Fin n → ℂ) ℝ).trans
    ((wishartDiagonalBlockEquiv n).prodCongr (wishartUpperBlockEquiv n))

theorem wishartHermitianEntryBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartHermitianEntryBlockEquiv n)
      ((hermitianEntryVolume n).prod
        ((volume : Measure (Fin n → ℂ)).prod (volume : Measure ℝ)))
      (hermitianEntryVolume (n+1)) := by
  exact ((wishartDiagonalBlockEquiv_measurePreserving n).prod
    (wishartUpperBlockEquiv_measurePreserving n)).comp
      (wishartBlockReorder_measurePreserving _ _ _ _)

/-- The block chart `(X,b,c) ↦ [[X,b],[bᴴ,c]]` in independent entry
coordinates, with `b` represented by its complex vector of entries. -/
def wishartHermitianBlockEquiv (n : ℕ) :
    (Hermitian n × ((Fin n → ℂ) × ℝ)) ≃ᵐ Hermitian (n+1) :=
  ((entryCoordinatesMeasurableEquiv n).prodCongr
    (MeasurableEquiv.refl ((Fin n → ℂ) × ℝ))).trans
      ((wishartHermitianEntryBlockEquiv n).trans
        (entryCoordinatesMeasurableEquiv (n+1)).symm)

theorem wishartHermitianBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartHermitianBlockEquiv n)
      ((hermitianLebesgue n).prod
        ((volume : Measure (Fin n → ℂ)).prod (volume : Measure ℝ)))
      (hermitianLebesgue (n+1)) := by
  have hread : MeasurePreserving (entryCoordinatesMeasurableEquiv n)
      (hermitianLebesgue n) (hermitianEntryVolume n) :=
    ⟨(entryCoordinatesMeasurableEquiv n).measurable,
      hermitianLebesgue_map_entryCoordinates n⟩
  have hwrite : MeasurePreserving (entryCoordinatesMeasurableEquiv (n+1)).symm
      (hermitianEntryVolume (n+1)) (hermitianLebesgue (n+1)) :=
    ⟨(entryCoordinatesMeasurableEquiv (n+1)).symm.measurable, rfl⟩
  exact hwrite.comp ((wishartHermitianEntryBlockEquiv_measurePreserving n).comp
    (hread.prod (MeasurePreserving.id _)))

/-- Explicit independent coordinates of the block chart. -/
theorem wishartHermitianBlockEquiv_apply (n : ℕ) (X : Hermitian n)
    (b : Fin n → ℂ) (c : ℝ) :
    wishartHermitianBlockEquiv n (X, (b, c)) =
      fromEntryCoordinates
        (wishartDiagonalBlockEquiv n ((entryCoordinates X).1, c),
          wishartUpperBlockEquiv n ((entryCoordinates X).2, b)) := rfl

@[simp] theorem wishartHermitianBlockEquiv_topLeft (n : ℕ) (X : Hermitian n)
    (b : Fin n → ℂ) (c : ℝ) (i j : Fin n) :
    (wishartHermitianBlockEquiv n (X, (b, c))).val i.castSucc j.castSucc = X.val i j := by
  rw [wishartHermitianBlockEquiv_apply]
  conv_rhs => rw [← fromEntryCoordinates_entryCoordinates X]
  by_cases he : i = j
  · subst j
    simp [fromEntryCoordinates_diagonal, entryCoordinates]
  · by_cases hij : i < j
    · simp only [fromEntryCoordinates, Matrix.of_apply, Fin.castSucc_inj,
        dite_eq_right he, Fin.castSucc_lt_castSucc_iff, dite_eq_left hij]
      exact wishartUpperBlockEquiv_old n _ b ⟨(i,j), hij⟩
    · have hji : j < i := by omega
      simp only [fromEntryCoordinates, Matrix.of_apply, Fin.castSucc_inj,
        dite_eq_right he, Fin.castSucc_lt_castSucc_iff, dite_eq_right hij]
      exact congrArg star (wishartUpperBlockEquiv_old n _ b ⟨(j,i), hji⟩)

@[simp] theorem wishartHermitianBlockEquiv_topRight (n : ℕ) (X : Hermitian n)
    (b : Fin n → ℂ) (c : ℝ) (i : Fin n) :
    (wishartHermitianBlockEquiv n (X, (b, c))).val i.castSucc (Fin.last n) = b i := by
  rw [wishartHermitianBlockEquiv_apply]
  exact (fromEntryCoordinates_upper _
    ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩).trans
      (wishartUpperBlockEquiv_new _ _ _ _)

@[simp] theorem wishartHermitianBlockEquiv_bottomLeft (n : ℕ) (X : Hermitian n)
    (b : Fin n → ℂ) (c : ℝ) (j : Fin n) :
    (wishartHermitianBlockEquiv n (X, (b, c))).val (Fin.last n) j.castSucc = star (b j) := by
  rw [← (wishartHermitianBlockEquiv n (X, (b, c))).property.apply (Fin.last n) j.castSucc,
    wishartHermitianBlockEquiv_topRight]

@[simp] theorem wishartHermitianBlockEquiv_bottomRight (n : ℕ) (X : Hermitian n)
    (b : Fin n → ℂ) (c : ℝ) :
    (wishartHermitianBlockEquiv n (X, (b, c))).val (Fin.last n) (Fin.last n) = (c : ℂ) := by
  rw [wishartHermitianBlockEquiv_apply, fromEntryCoordinates_diagonal]
  change ((wishartDiagonalBlockEquiv n ((entryCoordinates X).1, c) (Fin.last n) : ℝ) : ℂ) = _
  rw [wishartDiagonalBlockEquiv_last]

/-- The Hermitian block chart has exactly unit entry-Lebesgue Jacobian. -/
theorem hermitianLebesgue_map_wishartHermitianBlockEquiv (n : ℕ) :
    ((hermitianLebesgue n).prod
      ((volume : Measure (Fin n → ℂ)).prod (volume : Measure ℝ))).map
        (wishartHermitianBlockEquiv n) = hermitianLebesgue (n+1) :=
  (wishartHermitianBlockEquiv_measurePreserving n).map_eq

end MatrixBMDrift
