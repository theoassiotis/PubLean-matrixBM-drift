module

public import MatrixBMDrift.AppendixBArrayFactorial
public import MatrixBMDrift.AppendixBArrayConfiguration
public import MatrixBMDrift.AppendixBArrayCarrier

/-! Actual continuous correlation densities for the alternating entrance array,
expressed as finite sums of unassigned-coordinate integrals. Evaluating these
integrals as minors of one common kernel is a further analytic theorem. -/

@[expose] public section
noncomputable section
open MeasureTheory InfiniteDyson Set
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- Insert the prescribed discrete level vector into spatial coordinates. -/
def levelVectorInsertion {J : Finset ℝ} {k : ℕ} (level : Fin k → J)
    (z : Fin k → ℝ) : Fin k → J × ℝ := fun i => (level i,z i)

theorem measurable_levelVectorInsertion {J : Finset ℝ} {k : ℕ} (level : Fin k → J) :
    Measurable (levelVectorInsertion level) :=
  measurable_pi_iff.mpr fun i=>measurable_const.prodMk (measurable_pi_apply i)

/-- Density of one fixed discrete-level marginal against counting times
Lebesgue reference. Its normalization contains no time-grid or factorial factor. -/
def markedLevelDensity {J : Finset ℝ} {k : ℕ} (level : Fin k → J)
    (f : (Fin k → ℝ) → ℝ≥0∞) (u : Fin k → J × ℝ) : ℝ≥0∞ :=
  if (fun i=>(u i).1)=level then f (fun i=>(u i).2) else 0

theorem measurable_markedLevelDensity {J : Finset ℝ} {k : ℕ} (level : Fin k → J)
    (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (markedLevelDensity level f) := by
  have hlevel : Measurable (fun u : Fin k → J × ℝ => fun i=>(u i).1) :=
    measurable_pi_iff.mpr fun i=>measurable_fst.comp (measurable_pi_apply i)
  exact (hf.comp (measurable_pi_iff.mpr fun i=>measurable_snd.comp (measurable_pi_apply i))).ite
    (measurableSet_singleton level |>.preimage hlevel) measurable_const



theorem map_levelVectorInsertion_withDensity {J : Finset ℝ} {k : ℕ}
    (level : Fin k → J) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ((volume : Measure (Fin k → ℝ)).withDensity f).map (levelVectorInsertion level) =
      (spaceTimeReference J k).withDensity (markedLevelDensity level f) := by
  ext S hS
  rw [Measure.map_apply (measurable_levelVectorInsertion level) hS,
    withDensity_apply _ (hS.preimage (measurable_levelVectorInsertion level)),withDensity_apply _ hS,
    ← lintegral_indicator hS,
    lintegral_spaceTimeReference_eq_sum_timeVectors J k _
      ((measurable_markedLevelDensity level f hf).indicator hS)]
  have hterm (t : Fin k → J) :
      (∫⁻ z : Fin k → ℝ, S.indicator (markedLevelDensity level f) (fun i=>(t i,z i))) =
      if t=level then ∫⁻ z in levelVectorInsertion level ⁻¹' S, f z else 0 := by
    by_cases ht : t=level
    · subst t
      rw [ite_eq_left rfl]
      rw [← lintegral_indicator (hS.preimage (measurable_levelVectorInsertion level))]
      apply lintegral_congr
      intro z
      change (if levelVectorInsertion level z ∈ S then (if level=level then f z else 0) else 0) =
        (if levelVectorInsertion level z ∈ S then f z else 0)
      simp only [ite_true]
    · simp only [Set.indicator,markedLevelDensity,ht,ite_false]
      simp only [ite_self,lintegral_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]


/-- Replacing a spatial density almost everywhere preserves its marked-level
density almost everywhere for the counting-times-Lebesgue reference. -/
theorem markedLevelDensity_congr_ae {J : Finset ℝ} {k : ℕ}
    (level : Fin k → J) {f g : (Fin k → ℝ) → ℝ≥0∞} (hfg : f=ᵐ[volume]g) :
    markedLevelDensity level f=ᵐ[spaceTimeReference J k]markedLevelDensity level g := by
  have hp : ∀ᵐ p : (Fin k → J) × (Fin k → ℝ)
      ∂(Measure.count : Measure (Fin k → J)).prod volume, f p.2=g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hfg
  have h := (measurePreserving_spaceTimeReference_split J k).quasiMeasurePreserving.ae hp
  filter_upwards [h] with u hu
  change f (fun i=>(u i).2)=g (fun i=>(u i).2) at hu
  unfold markedLevelDensity
  rw [hu]

/-- A marked variable-width slot selection is exactly an actual scalar slot
selection in the original alternating array. -/
def arraySlotOfMarked {n k : ℕ} {J : Finset ℝ} (τ : Level n ≃ J)
    (e : Fin k ↪ (Σ t : J, Fin (rowWidth (τ.symm t)))) : Fin k ↪ Particle n :=
  e.trans (Equiv.sigmaCongrLeft (β:=fun k : Level n=>Fin (rowWidth k)) τ.symm).toEmbedding

 
def arraySlotCorrelationDensity {n k : ℕ} {J : Finset ℝ} (τ : Level n ≃ J)
    (H : (Particle n → ℝ) → ℝ≥0∞)
    (e : Fin k ↪ (Σ t : J, Fin (rowWidth (τ.symm t)))) : (Fin k → J × ℝ) → ℝ≥0∞ :=
  markedLevelDensity (fun i=>(e i).1) (slotMarginalDensity (arraySlotOfMarked τ e) H)

/-- The literal continuous correlation density, before its possible evaluation
as a determinant of a common kernel. -/
def arrayCorrelationDensity {n k : ℕ} {J : Finset ℝ} (τ : Level n ≃ J)
    (H : (Particle n → ℝ) → ℝ≥0∞) (u : Fin k → J × ℝ) : ℝ≥0∞ :=
  ∑ e : Fin k ↪ (Σ t : J, Fin (rowWidth (τ.symm t))), arraySlotCorrelationDensity τ H e u


theorem arrayCorrelationDensity_congr_ae {n k : ℕ} {J : Finset ℝ}
    (τ : Level n ≃ J) {H G : (Particle n → ℝ) → ℝ≥0∞} (hHG : H=ᵐ[volume]G) :
    arrayCorrelationDensity (k:=k) τ H=ᵐ[spaceTimeReference J k]arrayCorrelationDensity τ G := by
  have he : ∀ e : Fin k ↪ (Σ t : J, Fin (rowWidth (τ.symm t))),
      arraySlotCorrelationDensity τ H e=ᵐ[spaceTimeReference J k]arraySlotCorrelationDensity τ G e :=
    fun e=>markedLevelDensity_congr_ae _ (slotMarginalDensity_congr_ae _ hHG)
  filter_upwards [ae_all_iff.mpr he] with u hu
  exact Finset.sum_congr rfl (fun e _=>hu e)

/-- Actual factorial-measure densities of the concrete BESQ entrance array.
All widths, all real level marks, all multiplicities, and the ambient continuous
reference measure occur in the statement. No common-kernel assertion is assumed. -/
theorem zeroEntranceArray_expectedFactorial_eq_withDensity {n k : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) {J : Finset ℝ} (τ : Level n ≃ J) :
    expectedFactorialMeasure (arrayConfigurationLaw (zeroEntranceArrayLaw hn δ μ t) τ) J k =
      (spaceTimeReference J k).withDensity
        (arrayCorrelationDensity τ (zeroEntranceArrayFlatDensity hn δ μ t)) := by
  rw [expectedFactorialMeasure_array_eq_sum]
  have hf := measurable_zeroEntranceArrayFlatDensity hn δ hδ μ hμ t ht
  have hterm (e : Fin k ↪ (Σ t : J, Fin (rowWidth (τ.symm t)))) :
      (zeroEntranceArrayLaw hn δ μ t).map (fun x i => ((e i).1,x (τ.symm (e i).1) (e i).2)) =
      (spaceTimeReference J k).withDensity
        (arraySlotCorrelationDensity τ (zeroEntranceArrayFlatDensity hn δ μ t) e) := by
    unfold arraySlotCorrelationDensity
    rw [← map_levelVectorInsertion_withDensity (fun i=>(e i).1) _
      (measurable_slotMarginalDensity _ _ hf),
      ← zeroEntranceArrayLaw_slotMarginal hn δ hδ μ hμ t ht (arraySlotOfMarked τ e)]
    have he : Measurable (fun x : HalfArray n => fun i=>x (arraySlotOfMarked τ e i).1 (arraySlotOfMarked τ e i).2) :=
      measurable_pi_iff.mpr fun i=>(measurable_pi_apply _).comp (measurable_pi_apply _)
    rw [Measure.map_map (measurable_levelVectorInsertion _) he]
    rfl
  simp_rw [hterm]
  ext S hS
  rw [Measure.finsetSum_apply,withDensity_apply _ hS]
  unfold arrayCorrelationDensity
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    exact withDensity_apply _ hS
  · intro e _
    exact measurable_markedLevelDensity _ _ (measurable_slotMarginalDensity _ _ hf)


/-- Explicit ordered-row determinant product in scalar particle coordinates. -/
def zeroEntranceArrayFlatDeterminantDensity {n : ℕ} (hn : 0<n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (z : Particle n → ℝ) : ℝ≥0∞ :=
  {x : HalfArray n | ArrayRowsPositive x}.indicator
    (fun y=>ENNReal.ofReal (zeroEntranceArrayDeterminantalDensity hn δ μ t y)) (arrayCurryEquiv n z)

/-- Exact continuous factorial densities of the actual ensemble, expressed
solely through its explicit determinant factors and ordinary Lebesgue integrals.
The remaining common-kernel evaluation is not a premise or a conclusion here. -/
theorem zeroEntranceArray_expectedFactorial_eq_determinantMarginals {n k : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) {J : Finset ℝ} (τ : Level n ≃ J) :
    expectedFactorialMeasure (arrayConfigurationLaw (zeroEntranceArrayLaw hn δ μ t) τ) J k =
      (spaceTimeReference J k).withDensity
        (arrayCorrelationDensity τ (zeroEntranceArrayFlatDeterminantDensity hn δ μ t)) := by
  rw [zeroEntranceArray_expectedFactorial_eq_withDensity hn δ hδ μ hμ t ht τ]
  apply withDensity_congr_ae
  apply arrayCorrelationDensity_congr_ae
  exact (measurePreserving_arrayCurryEquiv n).quasiMeasurePreserving.ae
    (ae_zeroEntranceArrayLebesgueDensity_eq_orderedProduct hn δ hδ μ hμ t ht)

/-- The same actual correlation-density statement with concrete zero-based
real labels for every array level. -/
theorem zeroEntranceArrayConfiguration_expectedFactorial_eq_determinantMarginals
    {n k : ℕ} (hn : 0<n) (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n)
    (hμ : StrictMono μ.val) (t : Time) (ht : 0<t) :
    expectedFactorialMeasure (zeroEntranceArrayConfigurationLaw hn δ μ t) (arrayLevelMarks n) k =
      (spaceTimeReference (arrayLevelMarks n) k).withDensity
        (arrayCorrelationDensity (arrayLevelMarksEquiv n) (zeroEntranceArrayFlatDeterminantDensity hn δ μ t)) :=
  zeroEntranceArray_expectedFactorial_eq_determinantMarginals hn δ hδ μ hμ t ht _

end MatrixBMDrift.AppendixB
