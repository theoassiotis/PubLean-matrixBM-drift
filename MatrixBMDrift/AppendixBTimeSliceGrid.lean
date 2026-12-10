module

public import MatrixBMDrift.AppendixBJointTimeSlices
public import MatrixBMDrift.AppendixBGridSymmetry
public import MatrixBMDrift.AppendixBDeterminantalMarginal

/-! Exact transport of the labelled observation history to the finite grid
and its ordered row reference. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- Flatten the recursively retained history into its chronological rows. -/
def timeSliceRowsEquiv (n : ℕ) : (m : ℕ) → SliceState n m ≃ᵐ (Fin m → Row n)
  | 0 => by
      letI : Unique (SliceState n 0) := inferInstanceAs (Unique PUnit)
      exact MeasurableEquiv.ofUniqueOfUnique _ _
  | m+1 =>
      ((timeSliceRowsEquiv n m).prodCongr (MeasurableEquiv.refl (Row n))).trans
        (MeasurableEquiv.prodComm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Row n) (Fin.last m)).symm)

@[simp] theorem timeSliceRowsEquiv_apply {n : ℕ} :
    ∀ (m : ℕ) (z : SliceState n m) (i : Fin m), timeSliceRowsEquiv n m z i = rowAt m z i
  | 0, _, i => i.elim0
  | m+1, z, i => by
      change Fin.insertNth (α := fun _ : Fin (m+1) => Row n) (Fin.last m) z.2
        (timeSliceRowsEquiv n m z.1) i = _
      rw [Fin.insertNth_last']
      have ih : (timeSliceRowsEquiv n m z.1 : Fin m → Row n) = rowAt m z.1 := by
        funext j
        exact timeSliceRowsEquiv_apply m z.1 j
      rw [ih]
      rfl

theorem measurePreserving_timeSliceRowsEquiv {n : ℕ} (C : Set (Row n)) :
    ∀ m, MeasurePreserving (timeSliceRowsEquiv n m)
      (timeSliceReference C m) (Measure.pi (fun _ : Fin m => volume.restrict C))
  | 0 => by
      refine ⟨(timeSliceRowsEquiv n 0).measurable, ?_⟩
      change (Measure.dirac (PUnit.unit : SliceState n 0)).map (timeSliceRowsEquiv n 0) = _
      rw [Measure.map_dirac' (timeSliceRowsEquiv n 0).measurable, Measure.pi_of_empty]
      congr 1
  | m+1 => by
      let ν : Measure (Row n) := volume.restrict C
      have hp := (measurePreserving_timeSliceRowsEquiv C m).prod (MeasurePreserving.id (μ := ν))
      have hs : MeasurePreserving (Prod.swap : (Fin m → Row n) × Row n → Row n × (Fin m → Row n))
          ((Measure.pi (fun _ : Fin m => ν)).prod ν) (ν.prod (Measure.pi (fun _ : Fin m => ν))) :=
        Measure.measurePreserving_swap
      have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) (Fin.last m)).symm
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Row n) (Fin.last m))
      exact (he.comp hs).comp hp

/-- Relabel chronological rows by the actual finite observation marks. -/
def timeSliceGridEquiv {n m : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J) :
    SliceState n m ≃ᵐ (J → Row n) :=
  (timeSliceRowsEquiv n m).trans (MeasurableEquiv.piCongrLeft (fun _ : J => Row n) τ)

@[simp] theorem timeSliceGridEquiv_apply {n m : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J)
    (z : SliceState n m) (i : Fin m) :
    timeSliceGridEquiv τ z (τ i) = rowAt m z i := by
  change MeasurableEquiv.piCongrLeft (fun _ : J => Row n) τ (timeSliceRowsEquiv n m z) (τ i) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply, timeSliceRowsEquiv_apply]

theorem measurePreserving_timeSliceGridEquiv {n m : ℕ} {J : Finset ℝ}
    (τ : Fin m ≃ J) (I : Set ℝ) :
    MeasurePreserving (timeSliceGridEquiv (n:=n) τ)
      (timeSliceReference (orderedIn I n) m) (gridOrderedReference J n (volume.restrict I)) := by
  have he := measurePreserving_piCongrLeft
    (fun _ : J => (volume : Measure (Row n)).restrict (orderedIn I n)) τ
  have h := he.comp (measurePreserving_timeSliceRowsEquiv (orderedIn I n) m)
  have hν : (Measure.pi (fun _ : Fin n => volume.restrict I)).restrict
      (InterlacingDiffusions.strictChamber n) =
        (volume : Measure (Row n)).restrict (orderedIn I n) := restrict_pi_orderedIn I n
  simpa only [timeSliceGridEquiv, MeasurableEquiv.coe_trans, gridOrderedReference, hν] using h

/-- The measurable equivalence has the same labelled coordinates as the
configuration law already used to define the factorial carrier. -/
theorem timeSliceGridEquiv_eq_markedRows {n m : ℕ} {J : Finset ℝ} (τ : Fin m ≃ J) :
    (timeSliceGridEquiv (n:=n) τ : SliceState n m → J → Row n) = markedRows τ := by
  funext z a
  have h := timeSliceGridEquiv_apply τ z (τ.symm a)
  rw [τ.apply_symm_apply] at h
  exact h

/-- Transport a labelled finite-time density to the actual ordered grid. -/
theorem timeSliceConfigurationLaw_eq_gridOrderedLaw {n m : ℕ}
    (P : Measure (EnsemblePath n)) (dt : ℕ → Time) {J : Finset ℝ} (τ : Fin m ≃ J) (I : Set ℝ)
    (H : (J → Row n) → ℝ) (hH : Measurable H)
    (hd : HasDensityOn (P.map (timeSliceObservation dt m))
      (timeSliceReference (orderedIn I n) m) univ (H ∘ timeSliceGridEquiv τ)) :
    timeSliceConfigurationLaw P dt τ =
      (gridOrderedLaw J (volume.restrict I) H).map (finiteGridConfigurationPath J) := by
  unfold timeSliceConfigurationLaw gridOrderedLaw
  rw [← timeSliceGridEquiv_eq_markedRows τ]
  change ((P.map (timeSliceObservation dt m)).map
    (finiteGridConfigurationPath J ∘ timeSliceGridEquiv τ)) = _
  rw [← Measure.map_map (measurable_finiteGridConfigurationPath J n)
    (timeSliceGridEquiv τ).measurable,
    hd.2.2, densityOn, Measure.restrict_univ, map_withDensity_measurableEquiv
    (timeSliceGridEquiv τ) (measurePreserving_timeSliceGridEquiv τ I)
    _ (hH.comp (timeSliceGridEquiv τ).measurable).ennreal_ofReal]
  simp

end MatrixBMDrift.AppendixB
