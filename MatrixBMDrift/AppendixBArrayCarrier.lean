module

public import MatrixBMDrift.AppendixBArrayEntrance

/-! Removal of the redundant global interlacing indicator: local threshold
link determinants already vanish away from their required interlacings. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

/-- The independent positive ordered-row carrier, before interlacing. -/
def ArrayRowsPositive {n : ℕ} (x : HalfArray n) : Prop :=
  ∀ k, x k ∈ positiveChamber (rowWidth k)

private theorem arrayAt_coordinate {n : ℕ} (x : HalfArray n)
    (k : Level n) (i : Fin (rowWidth k)) : arrayAt x k.val i.val = x k i := by
  simp only [arrayAt, k.isLt, i.isLt, dite_true]

/-- Local adjacent interlacings are equivalent to the actual neighbour-wall
carrier; all widths and both parities are retained literally. -/
theorem inHalfArray_iff_adjacent {n : ℕ} {x : HalfArray n}
    (hx : ArrayRowsPositive x) : InHalfArray x ↔
      ∀ j<n-1, equalInterlaces (arrayOddRow x j) (arrayEvenRow x j) ∧
        unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)) := by
  constructor
  · intro h j hj
    obtain ⟨_,_,_,he,hu⟩ := array_layer_geometry h (by omega : j+1<n)
    exact ⟨he,hu⟩
  · intro h
    refine ⟨hx, ?_⟩
    rintro ⟨k,i⟩
    by_cases hk0 : k.val=0
    · simp [lowerNeighbor,upperNeighbor,hk0]
    by_cases hko : k.val % 2 = 1
    · have hkv : k.val=2*(k.val/2)+1 := by omega
      have hj : k.val/2<n-1 := by have := k.isLt; omega
      have hi : i.val<k.val/2+1 := by have := i.isLt; dsimp [rowWidth] at this; omega
      let a : Fin (k.val/2+1) := ⟨i.val,hi⟩
      have he := (h (k.val/2) hj).1
      constructor
      · intro v hv
        have hv' : v=(k.val-1,i.val) := by symm; simpa [lowerNeighbor,hk0,hko] using hv
        subst v
        have hh := he.1 a
        simpa only [arrayOddRow,arrayEvenRow,a,show 2*(k.val/2)=k.val-1 by omega,
          show 2*(k.val/2)+1=k.val by omega,
          show k.val-1+1=k.val by omega,
          arrayAt_coordinate] using hh
      · intro v hv
        by_cases hi' : i.val+1<rowWidth k
        · have hv' : v=(k.val-1,i.val+1) := by symm; simpa [upperNeighbor,hk0,hko,hi'] using hv
          subst v
          let b : Fin (k.val/2+1) := ⟨i.val+1,by dsimp [rowWidth] at hi'; omega⟩
          have hh := he.2 a b rfl
          simpa only [arrayOddRow,arrayEvenRow,a,b,show 2*(k.val/2)=k.val-1 by omega,
            show 2*(k.val/2)+1=k.val by omega,
          show k.val-1+1=k.val by omega, arrayAt_coordinate] using hh
        · simp [upperNeighbor,hk0,hko,hi'] at hv
    · have hke : k.val%2=0 := by omega
      have hkv : k.val=2*(k.val/2-1+1) := by omega
      have hj : k.val/2-1<n-1 := by have := k.isLt; omega
      have hw : rowWidth k=k.val/2-1+2 := by dsimp [rowWidth]; omega
      have hu := (h (k.val/2-1) hj).2
      constructor
      · intro v hv
        by_cases hi0 : i.val=0
        · simp [lowerNeighbor,hk0,hko,hi0] at hv
        · have hv' : v=(k.val-1,i.val-1) := by symm; simpa [lowerNeighbor,hk0,hko,hi0] using hv
          subst v
          let a : Fin (k.val/2-1+1) := ⟨i.val-1,by have := i.isLt; omega⟩
          have hh := (hu a).2
          have hia : a.succ.val=i.val := by dsimp [a]; omega
          simpa only [arrayOddRow,arrayEvenRow,Fin.val_succ,a,
            show 2*(k.val/2-1)+1=k.val-1 by omega,
            show 2*(k.val/2-1+1)=k.val by omega,
            show i.val-1+1=i.val by omega,arrayAt_coordinate] using hh
      · intro v hv
        by_cases hi' : i.val+1<rowWidth k
        · have hv' : v=(k.val-1,i.val) := by symm; simpa [upperNeighbor,hk0,hko,hi'] using hv
          subst v
          let a : Fin (k.val/2-1+1) := ⟨i.val,by omega⟩
          have hh := (hu a).1
          simpa only [arrayOddRow,arrayEvenRow,Fin.val_castSucc,a,
            show 2*(k.val/2-1)+1=k.val-1 by omega,
            show 2*(k.val/2-1+1)=k.val by omega,arrayAt_coordinate] using hh
        · simp [upperNeighbor,hk0,hko,hi'] at hv


private theorem arrayOddRow_positive {n j : ℕ} {x : HalfArray n}
    (hx : ArrayRowsPositive x) (hj : j<n) : arrayOddRow x j ∈ positiveChamber (j+1) := by
  have hk : 2*j<2*n-1 := by omega
  let k : Level n := ⟨2*j,hk⟩
  have hw : rowWidth k=j+1 := by dsimp [rowWidth,k]; omega
  have he (i : Fin (j+1)) : arrayOddRow x j i=x k (Fin.cast hw.symm i) := by
    simp only [arrayOddRow,arrayAt,hk,dite_true]
    split
    · rfl
    · rename_i hi
      exact (hi (by change i.val<rowWidth k; rw [hw]; exact i.isLt)).elim
  constructor
  · intro i
    rw [he]
    exact (hx k).1 _
  · intro i l hil
    rw [he,he]
    exact (hx k).2 (show Fin.cast hw.symm i < Fin.cast hw.symm l from hil)

private theorem arrayEvenRow_positive {n j : ℕ} {x : HalfArray n}
    (hx : ArrayRowsPositive x) (hj : j<n-1) : arrayEvenRow x j ∈ positiveChamber (j+1) := by
  have hk : 2*j+1<2*n-1 := by omega
  let k : Level n := ⟨2*j+1,hk⟩
  have hw : rowWidth k=j+1 := by dsimp [rowWidth,k]; omega
  have he (i : Fin (j+1)) : arrayEvenRow x j i=x k (Fin.cast hw.symm i) := by
    simp only [arrayEvenRow,arrayAt,hk,dite_true]
    split
    · rfl
    · rename_i hi
      exact (hi (by change i.val<rowWidth k; rw [hw]; exact i.isLt)).elim
  constructor
  · intro i
    rw [he]
    exact (hx k).1 _
  · intro i l hil
    rw [he,he]
    exact (hx k).2 (show Fin.cast hw.symm i < Fin.cast hw.symm l from hil)

/-- A failed local interlacing makes the corresponding genuine determinant
factor zero. The last virtual row stays part of this determinant. -/
theorem arrayLayerDeterminant_eq_zero_of_not_interlaces {n j : ℕ}
    (a b : ℝ→ℝ) (ψ : ℝ→ℝ→ℝ) (parameter : ℕ→ℝ) {x : HalfArray n}
    (hx : ArrayRowsPositive x) (hsep : ArrayAdjacentSeparated x) (hj : j<n-1)
    (hnot : ¬(equalInterlaces (arrayOddRow x j) (arrayEvenRow x j) ∧
      unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)))) :
    arrayLayerDeterminant a b ψ parameter x j=0 := by
  have ho := (arrayOddRow_positive hx (by omega : j<n)).2
  have he := (arrayEvenRow_positive hx hj).2
  have hn := (arrayOddRow_positive hx (by omega : j+1<n)).2
  rw [arrayLayerDeterminant,
    det_arrayWeightedEqualMatrix _ _ _ ho he.monotone (hsep j hj).1,
    det_arrayWeightedUnequalMatrix _ _ _ he hn (hsep j hj).2]
  by_cases hEq : equalInterlaces (arrayOddRow x j) (arrayEvenRow x j)
  · have hUn : ¬unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)) :=
      fun hUn=>hnot ⟨hEq,hUn⟩
    simp only [hUn,ite_false,mul_zero]
  · simp only [hEq,ite_false,mul_zero,zero_mul]

/-- All interlacing support is already encoded by the determinant factors. -/
theorem zeroEntranceArrayDeterminantalDensity_eq_zero {n : ℕ} (hn : 0<n)
    (δ : ℝ) (μ : ClosedChamber n) (t : Time) {x : HalfArray n}
    (hx : ArrayRowsPositive x) (hsep : ArrayAdjacentSeparated x) (hnot : ¬InHalfArray x) :
    zeroEntranceArrayDeterminantalDensity hn δ μ t x=0 := by
  have hfail : ¬∀ j<n-1, equalInterlaces (arrayOddRow x j) (arrayEvenRow x j) ∧
      unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)) :=
    fun h=>hnot ((inHalfArray_iff_adjacent hx).mpr h)
  obtain ⟨j,hj⟩ := not_forall.mp hfail
  obtain ⟨hj,hnotj⟩ := not_imp.mp hj
  have hzero := arrayLayerDeterminant_eq_zero_of_not_interlaces (fun u=>2*u) (fun _=>δ)
    (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ.val i/2)) hx hsep hj hnotj
  unfold zeroEntranceArrayDeterminantalDensity
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzero,mul_zero]

theorem measurableSet_arrayRowsPositive (n : ℕ) :
    MeasurableSet {x : HalfArray n | ArrayRowsPositive x} := by
  change MeasurableSet {x : HalfArray n | ∀ k, x k ∈ positiveChamber (rowWidth k)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k=>(measurableSet_positiveChamber _).preimage (measurable_pi_apply k)

/-- The actual array law is an honest determinant-product ensemble on the
product of independent ordered positive row chambers. There is no remaining
global interlacing indicator or missing virtual boundary factor. -/
theorem zeroEntranceArrayLaw_eq_orderedRowProductDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    zeroEntranceArrayLaw hn δ μ t =
      densityOn volume {x | ArrayRowsPositive x}
        (zeroEntranceArrayDeterminantalDensity hn δ μ t) := by
  rw [zeroEntranceArrayLaw_eq_determinantalDensity hn δ hδ μ hμ t ht,
    densityOn,←withDensity_indicator (measurableSet_InHalfArray n),
    densityOn,←withDensity_indicator (measurableSet_arrayRowsPositive n)]
  apply withDensity_congr_ae
  filter_upwards [ae_arrayAdjacentSeparated n] with x hsep
  by_cases hx : InHalfArray x
  · have hr : ArrayRowsPositive x := hx.1
    simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte]
  · by_cases hr : ArrayRowsPositive x
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte,
        zeroEntranceArrayDeterminantalDensity_eq_zero hn δ μ t hr hsep hx,ENNReal.ofReal_zero]
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte]



/-- Ambient measurable density equals the determinant product on the product
of ordered row chambers, almost everywhere. -/
theorem ae_zeroEntranceArrayLebesgueDensity_eq_orderedProduct {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    ∀ᵐ x : HalfArray n, zeroEntranceArrayLebesgueDensity hn δ μ t x =
      {x | ArrayRowsPositive x}.indicator
        (fun y=>ENNReal.ofReal (zeroEntranceArrayDeterminantalDensity hn δ μ t y)) x := by
  filter_upwards [ae_zeroEntranceArrayLebesgueDensity_eq_product hn δ hδ μ hμ t ht,
    ae_arrayAdjacentSeparated n] with x he hsep
  rw [he]
  by_cases hx : InHalfArray x
  · have hr : ArrayRowsPositive x := hx.1
    simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte]
  · by_cases hr : ArrayRowsPositive x
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte,
        zeroEntranceArrayDeterminantalDensity_eq_zero hn δ μ t hr hsep hx,ENNReal.ofReal_zero]
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hr,↓reduceIte]

/-- The real determinant formula is nonnegative on its ordered-row carrier,
almost everywhere. Thus `ofReal` in the measure equality does not discard a
negative part of the claimed determinant density. -/
theorem ae_zeroEntranceArrayDeterminantalDensity_nonneg {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    ∀ᵐ x ∂(volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x},
      0≤zeroEntranceArrayDeterminantalDensity hn δ μ t x := by
  filter_upwards [ae_restrict_of_ae (ae_arrayAdjacentSeparated n),
    ae_restrict_mem (measurableSet_arrayRowsPositive n)] with x hsep hrows
  by_cases hx : InHalfArray x
  · change 0≤zeroEntranceArrayConstant δ μ.val t * zeroEntranceArrayTerminal hn δ μ.val t x *
      ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant (fun u=>2*u) (fun _=>δ)
        (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ.val i/2)) x j
    rw [←zeroEntranceArrayDensity_eq_product hn δ hδ μ.val hμ μ.property.1 t hx hsep]
    exact mul_nonneg (driftSpectralDensity_zero_nonneg_of_strict (by linarith : 0≤δ/2-1)
      μ hμ t ht (topRow_mem_positiveChamber hn hx.1))
      ((besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).2 x hx).le
  · rw [zeroEntranceArrayDeterminantalDensity_eq_zero hn δ μ t hrows hsep hx]

/-- A measurable real representative of the determinant density is supplied
by the checked positive entrance/Gibbs mixture; equality holds on the carrier. -/
theorem aemeasurable_zeroEntranceArrayDeterminantalDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    AEMeasurable (zeroEntranceArrayDeterminantalDensity hn δ μ t)
      ((volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x}) := by
  apply (measurable_zeroEntranceArrayLebesgueDensity hn δ hδ μ hμ t ht).ennreal_toReal.aemeasurable.congr
  filter_upwards [ae_restrict_of_ae (ae_zeroEntranceArrayLebesgueDensity_eq_product hn δ hδ μ hμ t ht),
    ae_restrict_mem (measurableSet_arrayRowsPositive n),ae_restrict_of_ae (ae_arrayAdjacentSeparated n),
    ae_zeroEntranceArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht] with x he hrows hsep hnonneg
  rw [he]
  by_cases hx : InHalfArray x
  · simp only [Set.indicator,Set.mem_ofPred_eq,hx,↓reduceIte,ENNReal.toReal_ofReal hnonneg]
  · simp only [Set.indicator,Set.mem_ofPred_eq,hx,↓reduceIte,ENNReal.toReal_zero,
      zeroEntranceArrayDeterminantalDensity_eq_zero hn δ μ t hrows hsep hx]



theorem zeroEntranceArrayLaw_hasDensityOn_orderedRows {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    HasDensityOn (zeroEntranceArrayLaw hn δ μ t) volume {x | ArrayRowsPositive x}
      (zeroEntranceArrayDeterminantalDensity hn δ μ t) :=
  ⟨aemeasurable_zeroEntranceArrayDeterminantalDensity hn δ hδ μ hμ t ht,
    ae_zeroEntranceArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht,
    zeroEntranceArrayLaw_eq_orderedRowProductDensity hn δ hδ μ hμ t ht⟩


/-- The displayed constant normalizes the entire continuous determinant
product to one on independent ordered positive row chambers. -/
theorem lintegral_zeroEntranceArrayDeterminantalDensity_eq_one {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    (∫⁻ x in {x : HalfArray n | ArrayRowsPositive x},
      ENNReal.ofReal (zeroEntranceArrayDeterminantalDensity hn δ μ t x))=1 := by
  have := (zeroEntranceArrayLaw_probability_and_top hn δ hδ μ hμ t ht).1
  have hm : zeroEntranceArrayLaw hn δ μ t univ=1 := measure_univ
  rw [zeroEntranceArrayLaw_eq_orderedRowProductDensity hn δ hδ μ hμ t ht,
    densityOn,withDensity_apply _ MeasurableSet.univ] at hm
  simpa only [Measure.restrict_univ] using hm

/-- In particular the real determinant product is genuinely integrable. -/
theorem integrableOn_zeroEntranceArrayDeterminantalDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    IntegrableOn (zeroEntranceArrayDeterminantalDensity hn δ μ t)
      {x | ArrayRowsPositive x} := by
  refine ⟨(aemeasurable_zeroEntranceArrayDeterminantalDensity hn δ hδ μ hμ t ht).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_zeroEntranceArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht),
    lintegral_zeroEntranceArrayDeterminantalDensity_eq_one hn δ hδ μ hμ t ht]
  exact ENNReal.one_lt_top

/-- Exact real normalization, including every real speed weight and virtual row. -/
theorem integral_zeroEntranceArrayDeterminantalDensity_eq_one {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    (∫ x in {x : HalfArray n | ArrayRowsPositive x},
      zeroEntranceArrayDeterminantalDensity hn δ μ t x)=1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_zeroEntranceArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht)
      (aemeasurable_zeroEntranceArrayDeterminantalDensity hn δ hδ μ hμ t ht).aestronglyMeasurable,
    lintegral_zeroEntranceArrayDeterminantalDensity_eq_one hn δ hδ μ hμ t ht,ENNReal.toReal_one]


/-- The raw determinant product has exactly the reciprocal displayed
normalizer, with no extra row factorials on the ordered-row reference. -/
theorem integral_zeroEntranceArray_rawProduct_eq_normalizer_inv {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    (∫ x in {x : HalfArray n | ArrayRowsPositive x},
      zeroEntranceArrayTerminal hn δ μ.val t x *
        ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant (fun u=>2*u) (fun _=>δ)
          (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ.val i/2)) x j) =
      (zeroEntranceArrayConstant δ μ.val t)⁻¹ := by
  have h := integral_zeroEntranceArrayDeterminantalDensity_eq_one hn δ hδ μ hμ t ht
  simp only [zeroEntranceArrayDeterminantalDensity,mul_assoc] at h
  rw [integral_const_mul] at h
  rw [inv_eq_one_div]
  apply (eq_div_iff (zeroEntranceArrayConstant_pos δ hδ μ.val hμ t).ne').mpr
  simpa only [mul_comm] using h

end MatrixBMDrift.AppendixB
