module

public import MatrixBMDrift.AppendixBArrayCarrier
public import MatrixBMDrift.AppendixBVariableGridNormalization
public import MatrixBMDrift.AppendixBArrayAndreief

/-! Transport from the actual ordered BESQ array to the marked configuration
reference, using the signed normalization of the full determinant. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- Rowwise ordering and relabelling preserve the literal positive
Lebesgue reference of the original half-array. -/
theorem measurePreserving_arrayReindex_orderedPositive {n : ℕ} {J : Finset ℝ}
    (τ : Level n ≃ J) :
    MeasurePreserving (arrayReindex τ)
      ((volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x})
      (variableGridOrderedReference J (fun a => rowWidth (τ.symm a))
        (volume.restrict (Ioi 0))) := by
  let ρ (a : Level n) := (volume : Measure (Row (rowWidth a))).restrict
    (positiveChamber (rowWidth a))
  have hsource : (volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x} =
      Measure.pi ρ := by
    unfold ρ
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    congr 1
    ext x
    simp [ArrayRowsPositive]
  have htarget : variableGridOrderedReference J (fun a => rowWidth (τ.symm a))
      (volume.restrict (Ioi 0)) = Measure.pi (fun a => ρ (τ.symm a)) := by
    unfold variableGridOrderedReference
    congr 1
    funext a
    exact (positiveChamber_measure_eq_ordered_positive_product _).symm
  rw [hsource, htarget]
  exact (measurePreserving_piCongrLeft ρ τ.symm).symm _

/-- The concrete BESQ product density on its marked, ordered carrier. -/
def besqSpatialOrderedDensity {n : ℕ} {J : Finset ℝ} (τ : Level n ≃ J)
    (hn : 0 < n) (δ : ℝ) (μ : ClosedChamber n) (t : Time)
    (y : (a : J) → Fin (rowWidth (τ.symm a)) → ℝ) : ℝ :=
  zeroEntranceArrayDeterminantalDensity hn δ μ t ((arrayReindex τ).symm y)

/-- The BESQ density on the marked carrier is exactly normalized, and
pushing the actual array law through the row labels gives that density. -/
theorem besqSpatialOrderedDensity_data {n : ℕ} {J : Finset ℝ}
    (τ : Level n ≃ J) (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t) :
    let capacity a := rowWidth (τ.symm a)
    let ρ := variableGridOrderedReference J capacity (volume.restrict (Ioi 0))
    let G := besqSpatialOrderedDensity τ hn δ μ t
    Integrable G ρ ∧ (∫ y, G y ∂ρ) = 1 ∧ (∀ᵐ y ∂ρ, 0 ≤ G y) ∧
      (zeroEntranceArrayLaw hn δ μ t).map (arrayReindex τ) =
        variableGridOrderedLaw J capacity (volume.restrict (Ioi 0)) G := by
  dsimp only
  let e := arrayReindex τ
  let f := zeroEntranceArrayDeterminantalDensity hn δ μ t
  have hE := measurePreserving_arrayReindex_orderedPositive τ
  have hI := integrableOn_zeroEntranceArrayDeterminantalDensity hn δ hδ μ hμ t ht
  have hG := integral_zeroEntranceArrayDeterminantalDensity_eq_one hn δ hδ μ hμ t ht
  have hnG := ae_zeroEntranceArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht
  refine ⟨(hE.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI,
    ((hE.symm e).integral_comp e.symm.measurableEmbedding f).trans hG,
    (hE.symm e).quasiMeasurePreserving.ae hnG, ?_⟩
  rw [zeroEntranceArrayLaw_eq_orderedRowProductDensity hn δ hδ μ hμ t ht, densityOn,
    map_withDensity_measurableEquiv_ae (arrayReindex τ) hE _
      (aemeasurable_zeroEntranceArrayDeterminantalDensity hn δ hδ μ hμ t ht).ennreal_ofReal]
  rfl

/-- A virtual or recursively deleting kernel whose full determinant is
proportional to the BESQ spatial density gives the factorial measures of
the actual array, with the original counting-times-Lebesgue reference. -/
theorem zeroEntranceArray_factorial_of_spatial_fullDeterminant {n : ℕ} {J : Finset ℝ}
    (τ : Level n ≃ J) (hn : 0 < n) (δ : ℝ) (hδ : 2 ≤ δ)
    (μ : ClosedChamber n) (hμ : StrictMono μ.val) (t : Time) (ht : 0 < t)
    (K : J → ℝ → J → ℝ → ℝ)
    (hK : Measurable (fun p : (J × ℝ) × (J × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2))
    (hrec : VariableMarkedScalarRecursion (volume.restrict (Ioi 0)) K
      (fun a => rowWidth (τ.symm a)))
    (hOutside : ∀ a x b y, x ≤ 0 → K a x b y = 0)
    (k : ℕ) (hoverflow : ∀ u : Fin k → J × ℝ,
      (∃ a, rowWidth (τ.symm a) < markCount (fun i => (u i).1) a) →
        markedKernelDeterminant K u = 0)
    (c : ℝ)
    (hProportional : ∀ᵐ y ∂variableGridOrderedReference J (fun a => rowWidth (τ.symm a))
      (volume.restrict (Ioi 0)), (Matrix.of fun a b : (Σ a : J, Fin (rowWidth (τ.symm a))) =>
        K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det = c * besqSpatialOrderedDensity τ hn δ μ t y) :
    (∀ᵐ u ∂spaceTimeReference J k, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure (arrayConfigurationLaw (zeroEntranceArrayLaw hn δ μ t) τ) J k =
      (spaceTimeReference J k).withDensity (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  let capacity a := rowWidth (τ.symm a)
  let ρ := volume.restrict (Ioi (0:ℝ))
  let F (y : (a : J) → Fin (capacity a) → ℝ) :=
    (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det
  let G := besqSpatialOrderedDensity τ hn δ μ t
  have hFm : Measurable F := by
    have hd : Continuous (Matrix.det : Matrix (Σ a : J, Fin (capacity a))
        (Σ a : J, Fin (capacity a)) ℝ → ℝ) := continuous_id.matrix_det
    apply hd.measurable.comp
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_pi_iff.mpr
    intro b
    have hPair : Measurable (fun y : (a : J) → Fin (capacity a) → ℝ =>
        ((a.1,y a.1 a.2),(b.1,y b.1 b.2))) :=
      (measurable_const.prodMk ((measurable_pi_apply a.2).comp (measurable_pi_apply a.1))).prodMk
        (measurable_const.prodMk ((measurable_pi_apply b.2).comp (measurable_pi_apply b.1)))
    exact hK.comp hPair
  obtain ⟨hi, hG, hnG, hLaw⟩ := besqSpatialOrderedDensity_data τ hn δ hδ μ hμ t ht
  have he : F =ᵐ[variableGridOrderedReference J capacity ρ] G :=
    ae_variableGridFullDeterminant_eq_of_proportional J capacity ρ K hrec F G
      (fun _ => rfl) hFm hi hG c hProportional
  have hnF : ∀ᵐ y ∂variableGridOrderedReference J capacity ρ, 0 ≤ F y := by
    filter_upwards [hnG, he] with y hy hy'
    rw [hy']
    exact hy
  have h := expectedFactorialMeasure_variableGridOrderedLaw J capacity ρ K hK hrec F
    (fun _ => rfl) hFm (hi.congr he.symm) hnF k hoverflow
  have hw : variableGridOrderedLaw J capacity ρ F = variableGridOrderedLaw J capacity ρ G :=
    withDensity_congr_ae (he.fun_comp ENNReal.ofReal)
  have hzero (u : Fin k → J × ℝ) (hu : ∃ i, (u i).2 ∉ Ioi (0:ℝ)) :
      markedKernelDeterminant K u = 0 := by
    obtain ⟨i,hi⟩ := hu
    unfold markedKernelDeterminant
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    exact hOutside _ _ _ _ (le_of_not_gt hi)
  have hMark : Measurable (markedKernelDeterminant (k := k) K) := by
    have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := continuous_id.matrix_det
    apply hd.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hp : Measurable (fun u : Fin k → J × ℝ => (u i,u j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp hp
  have hz (u : Fin k → J × ℝ) (hu : ∃ i, (u i).2 ∉ Ioi (0:ℝ)) :
      ENNReal.ofReal (markedKernelDeterminant K u) = 0 := by
    rw [hzero u hu, ENNReal.ofReal_zero]
  have hz' (u : Fin k → J × ℝ) (hu : ∃ i, (u i).2 ∉ Ioi (0:ℝ)) :
      ENNReal.ofReal (-markedKernelDeterminant K u) = 0 := by
    rw [hzero u hu, neg_zero, ENNReal.ofReal_zero]
  have hnegMeasure : (gridMarkedReference J k ρ).withDensity
      (fun u => ENNReal.ofReal (-markedKernelDeterminant K u)) = 0 := by
    apply (withDensity_eq_zero_iff hMark.neg.ennreal_ofReal.aemeasurable).mpr
    filter_upwards [h.1] with u hu
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hu)
  rw [gridMarkedReference_withDensity_eq_spaceTimeReference (Ioi (0:ℝ)) measurableSet_Ioi _ hz']
    at hnegMeasure
  constructor
  · filter_upwards [(withDensity_eq_zero_iff hMark.neg.ennreal_ofReal.aemeasurable).mp
      hnegMeasure] with u hu
    exact neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hu)
  · unfold arrayConfigurationLaw
    rw [hLaw, ← hw]
    exact h.2.trans (gridMarkedReference_withDensity_eq_spaceTimeReference (Ioi (0:ℝ))
      measurableSet_Ioi _ hz)

end MatrixBMDrift.AppendixB
