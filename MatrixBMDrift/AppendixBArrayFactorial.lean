module

public import MatrixBMDrift.AppendixBArrayEntrance
public import InfiniteDyson.FiniteMarkedAssignmentFubini

/-! Continuous factorial measures of the alternating array. These are actual
coordinate marginals, with no implicit factorial or reference-measure changes.
The remaining Eynard–Mehta step is evaluation of these marginal integrals. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- Flattening uses precisely the dependent particle slots of `HalfArray`. -/
def arrayCurryEquiv (n : ℕ) : (Particle n → ℝ) ≃ᵐ HalfArray n :=
  MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)

/-- No Jacobian or combinatorial constant is introduced by flattening. -/
theorem measurePreserving_arrayCurryEquiv (n : ℕ) :
    MeasurePreserving (arrayCurryEquiv n) := by
  apply MeasurePreserving.symm (arrayCurryEquiv n).symm
  refine ⟨(arrayCurryEquiv n).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hp : (arrayCurryEquiv n).symm ⁻¹' pi univ A =
      pi univ (fun k => pi univ (fun i => A ⟨k,i⟩)) := by
    ext y
    simp only [arrayCurryEquiv, MeasurableEquiv.coe_piCurry_symm,
      mem_preimage, mem_pi, mem_univ, forall_const, Sigma.uncurry]
    exact ⟨fun h k i => h ⟨k,i⟩, fun h ⟨k,i⟩ => h k i⟩
  rw [hp, volume_pi_pi]
  simp_rw [volume_pi_pi]
  exact (Fintype.prod_sigma fun a : Particle n => volume (A a)).symm

/-- The continuous marginal density obtained by keeping exactly the marked
particle slots and integrating all others against genuine Lebesgue measure. -/
def slotMarginalDensity {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (slot : ℓ ↪ α) (H : (α → ℝ) → ℝ≥0∞) (z : ℓ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : InfiniteDyson.MarkedUnassignedSlots slot → ℝ,
    H (InfiniteDyson.markedSlotInsertion slot z y)

theorem measurable_slotMarginalDensity {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (slot : ℓ ↪ α) (H : (α → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    Measurable (slotMarginalDensity slot H) := by
  apply Measurable.lintegral_prod_right
  exact hH.comp (InfiniteDyson.markedSlotInsertionEquiv slot).measurable

/-- Exact Fubini for a selected-slot marginal of a continuous finite ensemble. -/
theorem map_withDensity_slot_eq {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (slot : ℓ ↪ α) (H : (α → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ((volume : Measure (α → ℝ)).withDensity H).map (fun x => x ∘ slot) =
      volume.withDensity (slotMarginalDensity slot H) := by
  have hsel : Measurable (fun x : α → ℝ => x ∘ slot) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (slot i))
  ext S hS
  rw [Measure.map_apply hsel hS, withDensity_apply _ (hS.preimage hsel),
    withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_indicator (hS.preimage hsel)]
  let F : (α → ℝ) → ℝ≥0∞ := ((fun x : α → ℝ => x ∘ slot) ⁻¹' S).indicator H
  have hF : Measurable F := hH.indicator (hS.preimage hsel)
  have he := InfiniteDyson.measurePreserving_markedSlotInsertionEquiv slot
  rw [← he.lintegral_comp hF, Measure.volume_eq_prod]
  rw [lintegral_prod (fun p => F (InfiniteDyson.markedSlotInsertionEquiv slot p))
    (hF.comp (InfiniteDyson.markedSlotInsertionEquiv slot).measurable).aemeasurable]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz, slotMarginalDensity]
    apply lintegral_congr
    intro y
    apply indicator_of_mem
    change InfiniteDyson.markedSlotInsertion slot z y ∘ slot ∈ S
    simpa only [Function.comp_def, InfiniteDyson.markedSlotInsertion_mark] using hz
  · simp only [indicator_of_notMem hz]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with y
    apply indicator_of_notMem
    change InfiniteDyson.markedSlotInsertion slot z y ∘ slot ∉ S
    simpa only [Function.comp_def, InfiniteDyson.markedSlotInsertion_mark] using hz



/-- Changing a full density on a null set changes every selected marginal on
only a null set of its continuous marked coordinates. -/
theorem slotMarginalDensity_congr_ae {α ℓ : Type*} [Fintype α] [Fintype ℓ]
    (slot : ℓ ↪ α) {H G : (α → ℝ) → ℝ≥0∞} (hHG : H=ᵐ[volume]G) :
    slotMarginalDensity slot H=ᵐ[volume]slotMarginalDensity slot G := by
  have he := InfiniteDyson.measurePreserving_markedSlotInsertionEquiv slot
  have hp := he.quasiMeasurePreserving.ae hHG
  rw [Measure.volume_eq_prod] at hp
  exact (Measure.ae_ae_of_ae_prod hp).mono fun z hz=>lintegral_congr_ae hz

/-- Change of coordinates for a density under the exact array flattening. -/
theorem map_withDensity_arrayFlatten {n : ℕ} (H : HalfArray n → ℝ≥0∞)
    (hH : Measurable H) :
    ((volume : Measure (HalfArray n)).withDensity H).map (arrayCurryEquiv n).symm =
      volume.withDensity (fun z => H (arrayCurryEquiv n z)) := by
  ext S hS
  rw [Measure.map_apply (arrayCurryEquiv n).symm.measurable hS,
    withDensity_apply _ (hS.preimage (arrayCurryEquiv n).symm.measurable),
    withDensity_apply _ hS, ← lintegral_indicator hS,
    ← lintegral_indicator (hS.preimage (arrayCurryEquiv n).symm.measurable)]
  have he := measurePreserving_arrayCurryEquiv n
  rw [← he.lintegral_comp (hH.indicator (hS.preimage (arrayCurryEquiv n).symm.measurable))]
  apply lintegral_congr
  intro z
  change (if _ then H (arrayCurryEquiv n z) else 0) = _
  rfl

/-- Actual measurable density in scalar particle-slot coordinates. -/
def zeroEntranceArrayFlatDensity {n : ℕ} (hn : 0<n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (z : Particle n → ℝ) : ℝ≥0∞ :=
  zeroEntranceArrayLebesgueDensity hn δ μ t (arrayCurryEquiv n z)

theorem measurable_zeroEntranceArrayFlatDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) : Measurable (zeroEntranceArrayFlatDensity hn δ μ t) :=
  (measurable_zeroEntranceArrayLebesgueDensity hn δ hδ μ hμ t ht).comp
    (arrayCurryEquiv n).measurable

/-- Every selected particle marginal of the actual entrance array has a
continuous Lebesgue density given by the unassigned-coordinate integral. -/
theorem zeroEntranceArrayLaw_slotMarginal {n k : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) (slot : Fin k ↪ Particle n) :
    (zeroEntranceArrayLaw hn δ μ t).map (fun x i => x (slot i).1 (slot i).2) =
      volume.withDensity (slotMarginalDensity slot (zeroEntranceArrayFlatDensity hn δ μ t)) := by
  rw [← map_withDensity_slot_eq slot _ (measurable_zeroEntranceArrayFlatDensity hn δ hδ μ hμ t ht)]
  unfold zeroEntranceArrayFlatDensity
  rw [zeroEntranceArrayLaw_eq_withDensity hn δ hδ μ hμ t ht,
    ← map_withDensity_arrayFlatten _ (measurable_zeroEntranceArrayLebesgueDensity hn δ hδ μ hμ t ht)]
  have hsel : Measurable (fun x : Particle n → ℝ => x ∘ slot) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (slot i)
  rw [Measure.map_map hsel (arrayCurryEquiv n).symm.measurable]
  rfl

/-- Injective labelled particle selections consistent with the prescribed
observed level at each mark. -/
abbrev ArrayFactorialSlots {n k : ℕ} (level : Fin k → Level n) :=
  {slot : Fin k ↪ Particle n // ∀ i, (slot i).1 = level i}

/-- The expected labelled factorial measure restricted to a level vector.
Repeated spatial values do not identify the distinct particle slots. -/
def arrayLevelFactorialMeasure {n k : ℕ} (P : Measure (HalfArray n))
    (level : Fin k → Level n) : Measure (Fin k → ℝ) :=
  ∑ slot : ArrayFactorialSlots level, P.map (fun x i=>x (slot.val i).1 (slot.val i).2)

/-- No factorial is inserted into the density: all multiplicities come from
the literal finite sum over injective compatible particle selections. -/
def arrayLevelFactorialDensity {n k : ℕ} (H : (Particle n → ℝ) → ℝ≥0∞)
    (level : Fin k → Level n) (z : Fin k → ℝ) : ℝ≥0∞ :=
  ∑ slot : ArrayFactorialSlots level, slotMarginalDensity slot.val H z

/-- Continuous factorial density for the actual entrance array on each exact
level vector, before evaluation of the remaining marginal integrals. -/
theorem zeroEntranceArrayLaw_levelFactorialDensity {n k : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) (level : Fin k → Level n) :
    arrayLevelFactorialMeasure (zeroEntranceArrayLaw hn δ μ t) level =
      volume.withDensity (arrayLevelFactorialDensity (zeroEntranceArrayFlatDensity hn δ μ t) level) := by
  unfold arrayLevelFactorialMeasure
  simp_rw [zeroEntranceArrayLaw_slotMarginal hn δ hδ μ hμ t ht]
  ext S hS
  rw [Measure.finsetSum_apply, withDensity_apply _ hS]
  unfold arrayLevelFactorialDensity
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro slot _
    exact withDensity_apply _ hS
  · intro slot _
    exact (measurable_slotMarginalDensity slot.val _
      (measurable_zeroEntranceArrayFlatDensity hn δ hδ μ hμ t ht))

end MatrixBMDrift.AppendixB
