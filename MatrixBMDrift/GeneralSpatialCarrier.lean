module
public import MatrixBMDrift.GeneralSpatialDensity
/-! Actual general Gibbs law, ordered carrier and exact normalization. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- The actual top projection preserves ambient Lebesgue null sets. -/
theorem ae_topRow_of_ae {n : ℕ} (hn : 0 < n) {P : Row n → Prop}
    (hP : MeasurableSet {y | P y}) (h : ∀ᵐ y : Row n ∂volume, P y) :
    ∀ᵐ x : HalfArray n ∂volume, P (topRow hn x) := by
  let L : HalfArray n →ₗ[ℝ] Row n :=
    { toFun := topRow hn
      map_add' x y := by ext i; rfl
      map_smul' c x := by ext i; rfl }
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨Pi.single (topLevel hn) (fun i => y (Fin.cast (rowWidth_top hn) i)),?_⟩
    ext i
    simp [L,topRow]
  exact (ae_comp_linearMap_mem_iff L (volume : Measure (HalfArray n))
    (volume : Measure (Row n)) hsurj hP).mpr h

def generalSpatialArrayLebesgueDensity {j : ℕ} (D : DiffusionFamily) (rate : Row (j+1))
    (t : Time) (start : Chamber (j+1)) (x : HalfArray (j+1)) : ℝ≥0∞ :=
  (positiveChamber (j+1)).indicator (fun y => ENNReal.ofReal (generalSpatialTopDensity D rate t start y))
    (topRow (by omega) x) * {x | InHalfArray x}.indicator
      (fun y => ENNReal.ofReal (gibbsDensity (by omega) D.a D.b D.eigenfunction rate y)) x

namespace GeneralSpatialDiffusionData
variable {j : ℕ} {D : DiffusionFamily} {rate : Row (j+1)} (H : GeneralSpatialDiffusionData D rate)
include H

theorem arrayLaw_probability (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) :
    IsProbabilityMeasure (generalSpatialArrayLaw D rate t start) := by
  have hTop : IsProbabilityMeasure (generalSpatialTopLaw D rate t start) := by
    rw [H.topLaw_eq_kernel t ht start Q hQ]
    letI := Q.isMarkov t
    infer_instance
  letI := hTop
  have hSupp : generalSpatialTopLaw D rate t start (positiveChamber (j+1))ᶜ = 0 := by
    rw [generalSpatialTopLaw,densityOn,withDensity_apply _ (measurableSet_positiveChamber _).compl,
      Measure.restrict_restrict (measurableSet_positiveChamber _).compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  exact gibbsLaw_isProbabilityMeasure (by omega) D H.interval H.smooth H.zero H.entrance
    rate H.strict H.nonnegative H.admissible _ hSupp

theorem arrayLebesgueDensity_measurable (t : Time) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) :
    Measurable (generalSpatialArrayLebesgueDensity D rate t start) :=
  ((((H.topDensity_measurable t start hg).ennreal_ofReal).indicator
    (measurableSet_positiveChamber _)).comp (measurable_topRow (by omega))).mul
      (measurable_gibbsDensity_indicator (by omega) D H.interval H.smooth H.zero H.entrance
        rate H.strict H.nonnegative H.admissible)

theorem arrayLaw_eq_withDensity (t : Time) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) :
    generalSpatialArrayLaw D rate t start = volume.withDensity
      (generalSpatialArrayLebesgueDensity D rate t start) := by
  unfold generalSpatialArrayLaw generalSpatialTopLaw
  rw [densityOn,← withDensity_indicator (measurableSet_positiveChamber _)]
  exact gibbsLaw_withDensity_eq (by omega) _ _ _ _ _
    (((H.topDensity_measurable t start hg).ennreal_ofReal).indicator (measurableSet_positiveChamber _))
    (measurable_gibbsDensity_indicator (by omega) D H.interval H.smooth H.zero H.entrance
      rate H.strict H.nonnegative H.admissible)

theorem arrayDensity_eq_zero (t : Time) (start : Chamber (j+1)) {x : HalfArray (j+1)}
    (hx : ArrayRowsPositive x) (hsep : ArrayAdjacentSeparated x) (hnot : ¬InHalfArray x) :
    generalSpatialArrayDensity D rate t start x = 0 := by
  have hfail : ¬∀ k<(j+1)-1, equalInterlaces (arrayOddRow x k) (arrayEvenRow x k) ∧
      unequalInterlaces (arrayEvenRow x k) (arrayOddRow x (k+1)) :=
    fun h => hnot ((inHalfArray_iff_adjacent hx).mpr h)
  obtain ⟨k,hk⟩ := not_forall.mp hfail
  obtain ⟨hk,hnotk⟩ := not_imp.mp hk
  have hzero := arrayLayerDeterminant_eq_zero_of_not_interlaces D.a D.b D.eigenfunction
    (gibbsParameter rate) hx hsep hk hnotk
  unfold generalSpatialArrayDensity
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hzero,mul_zero]

theorem ae_arrayLebesgueDensity_eq_product (t : Time) (start : Chamber (j+1)) :
    ∀ᵐ x : HalfArray (j+1), generalSpatialArrayLebesgueDensity D rate t start x =
      {x | ArrayRowsPositive x}.indicator (fun x => ENNReal.ofReal (generalSpatialArrayDensity D rate t start x)) x := by
  filter_upwards [ae_arrayAdjacentSeparated (j+1)] with x hsep
  unfold generalSpatialArrayLebesgueDensity
  by_cases hx : InHalfArray x
  · have htop := topRow_mem_positiveChamber (by omega : 0 < j+1) hx.1
    have hrows : ArrayRowsPositive x := hx.1
    simp only [Set.indicator,Set.mem_ofPred_eq,hx,htop,hrows,↓reduceIte]
    have hG := (gibbsDensity_pos (by omega) D H.interval H.smooth H.zero H.entrance
      rate H.strict H.nonnegative H.admissible hx).le
    rw [mul_comm,← ENNReal.ofReal_mul hG,mul_comm]
    exact congrArg ENNReal.ofReal (H.arrayDensity_eq_product t start hx hsep)
  · by_cases hr : ArrayRowsPositive x
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte,mul_zero,
        H.arrayDensity_eq_zero t start hr hsep hx,ENNReal.ofReal_zero]
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte,mul_zero]

theorem arrayLaw_eq_orderedDensity (t : Time) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k)) :
    generalSpatialArrayLaw D rate t start = densityOn volume {x | ArrayRowsPositive x}
      (generalSpatialArrayDensity D rate t start) := by
  rw [H.arrayLaw_eq_withDensity t start hg,densityOn,← withDensity_indicator (measurableSet_arrayRowsPositive _)]
  exact withDensity_congr_ae (H.ae_arrayLebesgueDensity_eq_product t start)

theorem arrayLaw_hasDensityOn (t : Time) (ht : 0 < t) (start : Chamber (j+1))
    (hg : ∀ k, Measurable (generalSpatialTerminalTest D rate t start k))
    (Q : MarkovSemigroup (Row (j+1)))
    (hQ : HasInteriorDensity Q (generalConditionedDensity D.eigenfunction D.p rate)) :
    HasDensityOn (generalSpatialArrayLaw D rate t start) volume {x | ArrayRowsPositive x}
      (generalSpatialArrayDensity D rate t start) := by
  have hm := H.topDensity_measurable t start hg
  have hTop : ∀ᵐ y ∂volume.restrict (positiveChamber (j+1)), 0 ≤ generalSpatialTopDensity D rate t start y := by
    filter_upwards [(hQ start.val start.property t ht).2.1,ae_restrict_mem (measurableSet_positiveChamber _)] with y hy hmem
    rw [H.topDensity_eq_general t start hmem]
    exact hy
  have hTop' : ∀ᵐ y ∂volume, y ∈ positiveChamber (j+1) → 0 ≤ generalSpatialTopDensity D rate t start y :=
    (ae_restrict_iff' (measurableSet_positiveChamber _)).mp hTop
  have hSet : MeasurableSet {y : Row (j+1) | y ∈ positiveChamber (j+1) →
      0 ≤ generalSpatialTopDensity D rate t start y} := by
    have he : {y : Row (j+1) | y ∈ positiveChamber (j+1) → 0 ≤ generalSpatialTopDensity D rate t start y} =
        (positiveChamber (j+1))ᶜ ∪ {y | 0 ≤ generalSpatialTopDensity D rate t start y} := by ext y; simp [or_iff_not_imp_left]
    rw [he]
    exact (measurableSet_positiveChamber _).compl.union (measurableSet_le measurable_const hm)
  have hLift := ae_topRow_of_ae (by omega : 0 < j+1) hSet hTop'
  have hn0 : ∀ᵐ x ∂(volume : Measure (HalfArray (j+1))).restrict {x | ArrayRowsPositive x},
      0 ≤ generalSpatialArrayDensity D rate t start x := by
    filter_upwards [ae_restrict_of_ae hLift,ae_restrict_of_ae (ae_arrayAdjacentSeparated (j+1)),
      ae_restrict_mem (measurableSet_arrayRowsPositive _)] with x hp hsep hrows
    by_cases hx : InHalfArray x
    · rw [← H.arrayDensity_eq_product t start hx hsep]
      exact mul_nonneg (hp (topRow_mem_positiveChamber (by omega) hx.1))
        (gibbsDensity_pos (by omega) D H.interval H.smooth H.zero H.entrance rate H.strict H.nonnegative H.admissible hx).le
    · rw [H.arrayDensity_eq_zero t start hrows hsep hx]
  refine ⟨?_,hn0,H.arrayLaw_eq_orderedDensity t start hg⟩
  apply (H.arrayLebesgueDensity_measurable t start hg).ennreal_toReal.aemeasurable.congr
  filter_upwards [ae_restrict_of_ae (H.ae_arrayLebesgueDensity_eq_product t start),
    ae_restrict_mem (measurableSet_arrayRowsPositive _),hn0] with x he hx hn
  rw [he,indicator_of_mem hx,ENNReal.toReal_ofReal hn]

end GeneralSpatialDiffusionData
end MatrixBMDrift.AppendixB
