module

public import MatrixBMDrift.AppendixBMixedGridLaw
public import MatrixBMDrift.AppendixBMixedOverflowSlots
public import MatrixBMDrift.AppendixBGridFactorial

/-! Vanishing at impossible slot patterns, positivity by finite mark slices,
and the ambient counting-times-Lebesgue correlation reference. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set Filter MeasureTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

theorem markedGridKernelDeterminant_eq_zero_of_exterior {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n) {J : Finset ℝ} (z : Fin k → J × ℝ)
    (i : Fin k) (hi : (z i).2 ∉ D.interval) :
    markedKernelDeterminant (gridExtendedKernel D rate x) z = 0 := by
  unfold markedKernelDeterminant
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [gridExtendedKernel, hi]

theorem markedGridKernelDeterminant_eq_zero_of_overflow {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n) {J : Finset ℝ} (z : Fin k → J × ℝ)
    (a : J) (ha : n < gridMarkCount (fun i => (z i).1) a) :
    markedKernelDeterminant (gridExtendedKernel D rate x) z = 0 := by
  classical
  by_cases h : ∀ i, (z i).2 ∈ D.interval
  · have he : markedKernelDeterminant (gridExtendedKernel D rate x) z =
        (Matrix.of fun i j => conditionedExtendedKernel D rate x
          (z i).1.val.toNNReal (z i).2 (z j).1.val.toNNReal (z j).2).det := by
      unfold markedKernelDeterminant
      congr 1
      ext i j
      simp [gridExtendedKernel, h]
    rw [he]
    apply det_conditionedExtendedKernel_eq_zero_of_mark_overflow D rate x
      (fun i => (z i).1) (fun a => a.val.toNNReal) (fun _ _ hle => Real.toNNReal_mono hle)
      (fun i => (z i).2) a
    rw [gridMarkCount, Fintype.card_subtype] at ha
    convert ha using 2
    ext i
    simp
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact markedGridKernelDeterminant_eq_zero_of_exterior D rate x z i hi

/-- Upgrade a nonnegative-density assertion on every fixed mark vector to
the literal counting-times-scalar product reference. -/
theorem ae_nonneg_gridMarkedReference_of_slices {J : Finset ℝ} {k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (F : (Fin k → J × ℝ) → ℝ) (hF : Measurable F)
    (hγ : ∀ γ : Fin k → J, ∀ᵐ z ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ F (levelVectorInsertion γ z)) :
    ∀ᵐ z ∂gridMarkedReference J k μ, 0 ≤ F z := by
  have he : (∫⁻ z, ENNReal.ofReal (-F z) ∂gridMarkedReference J k μ) = 0 := by
    rw [lintegral_gridMarkedReference_eq_sum_marks J k μ (fun z => ENNReal.ofReal (-F z))
      hF.neg.ennreal_ofReal]
    apply Finset.sum_eq_zero
    intro γ _
    apply (lintegral_eq_zero_iff (hF.comp (measurable_levelVectorInsertion γ)).neg.ennreal_ofReal).mpr
    filter_upwards [hγ γ] with z hz
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hz)
  filter_upwards [(lintegral_eq_zero_iff hF.neg.ennreal_ofReal).mp he] with z hz
  exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)

private theorem gridMarkedReference_restrict {J : Finset ℝ} {k : ℕ} (I : Set ℝ) :
    gridMarkedReference J k (volume.restrict I) =
      (spaceTimeReference J k).restrict {z | ∀ i, (z i).2 ∈ I} := by
  have hp : (Measure.count : Measure J).prod (volume.restrict I) =
      ((Measure.count : Measure J).prod volume).restrict (univ ×ˢ I) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  unfold gridMarkedReference spaceTimeReference
  simp_rw [hp]
  rw [← Measure.restrict_pi_pi]
  congr 1
  ext z
  simp

/-- A density vanishing off the scalar interval has the same measure against
restricted volume or against full Lebesgue, with the original time marks. -/
theorem gridMarkedReference_withDensity_eq_spaceTimeReference {J : Finset ℝ} {k : ℕ}
    (I : Set ℝ) (hI : MeasurableSet I) (F : (Fin k → J × ℝ) → ℝ≥0∞)
    (hzero : ∀ z, (∃ i, (z i).2 ∉ I) → F z = 0) :
    (gridMarkedReference J k (volume.restrict I)).withDensity F =
      (spaceTimeReference J k).withDensity F := by
  let S : Set (Fin k → J × ℝ) := {z | ∀ i, (z i).2 ∈ I}
  have hS : MeasurableSet S := by
    have he : S = ⋂ i : Fin k, (Prod.snd ∘ fun z : Fin k → J × ℝ => z i) ⁻¹' I := by
      ext z
      simp [S]
    rw [he]
    exact MeasurableSet.iInter (fun i => hI.preimage (measurable_snd.comp (measurable_pi_apply i)))
  rw [gridMarkedReference_restrict I, ← restrict_withDensity hS F]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change ((spaceTimeReference J k).withDensity F) Sᶜ = 0
  rw [withDensity_apply _ hS.compl]
  apply setLIntegral_eq_zero hS.compl
  intro z hz
  exact hzero z (not_forall.mp hz)

theorem ae_nonneg_spaceTimeReference_of_slices {J : Finset ℝ} {k : ℕ}
    (I : Set ℝ) (hI : MeasurableSet I) (F : (Fin k → J × ℝ) → ℝ) (hF : Measurable F)
    (hzero : ∀ z, (∃ i, (z i).2 ∉ I) → F z = 0)
    (hγ : ∀ γ : Fin k → J, ∀ᵐ z ∂Measure.pi (fun _ : Fin k => volume.restrict I),
      0 ≤ F (levelVectorInsertion γ z)) :
    ∀ᵐ z ∂spaceTimeReference J k, 0 ≤ F z := by
  let f := fun z => ENNReal.ofReal (-F z)
  have hf : Measurable f := hF.neg.ennreal_ofReal
  have hz (z : Fin k → J × ℝ) (hn : ∃ i, (z i).2 ∉ I) : f z = 0 := by
    simp [f, hzero z hn]
  have he := gridMarkedReference_withDensity_eq_spaceTimeReference (J:=J) (k:=k) I hI f hz
  have ha := ae_nonneg_gridMarkedReference_of_slices (volume.restrict I) F hF hγ
  have hfzero : (gridMarkedReference J k (volume.restrict I)).withDensity f = 0 := by
    apply (withDensity_eq_zero_iff hf.aemeasurable).mpr
    filter_upwards [ha] with z hp
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hp)
  rw [he] at hfzero
  filter_upwards [(withDensity_eq_zero_iff hf.aemeasurable).mp hfzero] with z hz
  exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)

end MatrixBMDrift.AppendixB
