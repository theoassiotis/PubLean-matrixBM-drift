module

public import MatrixBMDrift.AppendixBBesqSpatialStrictStartDensity
public import MatrixBMDrift.AppendixBBesqSpatialCarrier

/-! Ordered physical carrier, normalization and actual law for the strict
positive-start alternating BESQ determinant ensemble. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix InfiniteDyson
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

def besqStrictStartArrayLebesgueDensity {n : ℕ} (hn : 0 < n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (z : Chamber n) (x : HalfArray n) : ℝ≥0∞ :=
  (positiveChamber n).indicator (fun y => ENNReal.ofReal (besqStrictStartTopDensity δ μ.val t z.val y))
    (topRow hn x) * {x | InHalfArray x}.indicator
      (fun y => ENNReal.ofReal (gibbsDensity hn (fun u => 2*u) (fun _ => δ)
        (besselPhi (δ/2-1)) (fun i => μ.val i/2) y)) x

theorem measurable_besqStrictStartArrayLebesgueDensity {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (z : Chamber n) : Measurable (besqStrictStartArrayLebesgueDensity hn δ μ t z) :=
  ((((continuous_besqStrictStartTopDensity δ hδ μ.val t z.val).measurable.ennreal_ofReal).indicator
    (measurableSet_positiveChamber n)).comp (measurable_topRow hn)).mul
      (besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).1

theorem besqStrictStartArrayLaw_eq_withDensity {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (z : Chamber n) :
    besqStrictStartArrayLaw hn δ μ t z = volume.withDensity
      (besqStrictStartArrayLebesgueDensity hn δ μ t z) := by
  unfold besqStrictStartArrayLaw besqStrictStartTopLaw
  rw [densityOn,← withDensity_indicator (measurableSet_positiveChamber n)]
  exact gibbsLaw_withDensity_eq hn _ _ _ _ _
    (((continuous_besqStrictStartTopDensity δ hδ μ.val t z.val).measurable.ennreal_ofReal).indicator
      (measurableSet_positiveChamber n)) (besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).1

theorem besqStrictStartArrayDeterminantalDensity_eq_zero {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (μ : ClosedChamber n) (t : Time) (z : Chamber n) {x : HalfArray n}
    (hx : ArrayRowsPositive x) (hsep : ArrayAdjacentSeparated x) (hnot : ¬InHalfArray x) :
    besqStrictStartArrayDeterminantalDensity hn δ μ t z x = 0 := by
  have hfail : ¬∀ j<n-1, equalInterlaces (arrayOddRow x j) (arrayEvenRow x j) ∧
      unequalInterlaces (arrayEvenRow x j) (arrayOddRow x (j+1)) :=
    fun h => hnot ((inHalfArray_iff_adjacent hx).mpr h)
  obtain ⟨j,hj⟩ := not_forall.mp hfail
  obtain ⟨hj,hnotj⟩ := not_imp.mp hj
  have hzero := arrayLayerDeterminant_eq_zero_of_not_interlaces (fun u => 2*u) (fun _ => δ)
    (besselPhi (δ/2-1)) (gibbsParameter (fun i => μ.val i/2)) hx hsep hj hnotj
  unfold besqStrictStartArrayDeterminantalDensity
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzero,mul_zero]

theorem ae_besqStrictStartArrayLebesgueDensity_eq_product {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    ∀ᵐ x : HalfArray n, besqStrictStartArrayLebesgueDensity hn δ μ t z x =
      {x | ArrayRowsPositive x}.indicator
        (fun x => ENNReal.ofReal (besqStrictStartArrayDeterminantalDensity hn δ μ t z x)) x := by
  filter_upwards [ae_arrayAdjacentSeparated n] with x hsep
  unfold besqStrictStartArrayLebesgueDensity
  by_cases hx : InHalfArray x
  · have htop := topRow_mem_positiveChamber hn hx.1
    have hrows : ArrayRowsPositive x := hx.1
    simp only [Set.indicator,Set.mem_ofPred_eq,hx,htop,hrows,↓reduceIte]
    rw [← ENNReal.ofReal_mul (besqStrictStartTopDensity_pos δ hδ μ hμ t ht z htop).le]
    exact congrArg ENNReal.ofReal (besqStrictStartArrayDensity_eq_product hn δ hδ μ hμ t z hx hsep)
  · by_cases hrows : ArrayRowsPositive x
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hrows,↓reduceIte,mul_zero,
        besqStrictStartArrayDeterminantalDensity_eq_zero hn δ μ t z hrows hsep hx,
        ENNReal.ofReal_zero]
    · simp only [Set.indicator,Set.mem_ofPred_eq,hx,hrows,↓reduceIte,mul_zero]

theorem besqStrictStartArrayLaw_eq_orderedRowProductDensity {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    besqStrictStartArrayLaw hn δ μ t z = densityOn volume {x | ArrayRowsPositive x}
      (besqStrictStartArrayDeterminantalDensity hn δ μ t z) := by
  rw [besqStrictStartArrayLaw_eq_withDensity hn δ hδ μ hμ t z,densityOn,
    ← withDensity_indicator (measurableSet_arrayRowsPositive n)]
  exact withDensity_congr_ae (ae_besqStrictStartArrayLebesgueDensity_eq_product hn δ hδ μ hμ t ht z)

theorem ae_besqStrictStartArrayDeterminantalDensity_nonneg {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    ∀ᵐ x ∂(volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x},
      0 ≤ besqStrictStartArrayDeterminantalDensity hn δ μ t z x := by
  filter_upwards [ae_restrict_of_ae (ae_arrayAdjacentSeparated n),
    ae_restrict_mem (measurableSet_arrayRowsPositive n)] with x hsep hrows
  by_cases hx : InHalfArray x
  · rw [← besqStrictStartArrayDensity_eq_product hn δ hδ μ hμ t z hx hsep]
    exact mul_nonneg (besqStrictStartTopDensity_pos δ hδ μ hμ t ht z
      (topRow_mem_positiveChamber hn hx.1)).le
      ((besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).2 x hx).le
  · rw [besqStrictStartArrayDeterminantalDensity_eq_zero hn δ μ t z hrows hsep hx]

theorem besqStrictStartArrayLaw_hasDensityOn_orderedRows {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    HasDensityOn (besqStrictStartArrayLaw hn δ μ t z) volume {x | ArrayRowsPositive x}
      (besqStrictStartArrayDeterminantalDensity hn δ μ t z) := by
  have hnonneg := ae_besqStrictStartArrayDeterminantalDensity_nonneg hn δ hδ μ hμ t ht z
  refine ⟨?_,hnonneg,besqStrictStartArrayLaw_eq_orderedRowProductDensity hn δ hδ μ hμ t ht z⟩
  apply (measurable_besqStrictStartArrayLebesgueDensity hn δ hδ μ hμ t z).ennreal_toReal.aemeasurable.congr
  filter_upwards [ae_restrict_of_ae (ae_besqStrictStartArrayLebesgueDensity_eq_product hn δ hδ μ hμ t ht z),
    ae_restrict_mem (measurableSet_arrayRowsPositive n),hnonneg] with x he hx hn0
  rw [he,indicator_of_mem hx,ENNReal.toReal_ofReal hn0]


theorem integrableOn_besqStrictStartArrayDeterminantalDensity {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    IntegrableOn (besqStrictStartArrayDeterminantalDensity hn δ μ t z) {x | ArrayRowsPositive x} := by
  letI := (besqStrictStartArrayLaw_probability_and_top hn δ hδ μ hμ t ht z).1
  exact (besqStrictStartArrayLaw_hasDensityOn_orderedRows hn δ hδ μ hμ t ht z).integrable_of_probability

theorem integral_besqStrictStartArrayDeterminantalDensity_eq_one {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    (∫ x in {x | ArrayRowsPositive x}, besqStrictStartArrayDeterminantalDensity hn δ μ t z x) = 1 := by
  letI := (besqStrictStartArrayLaw_probability_and_top hn δ hδ μ hμ t ht z).1
  exact (besqStrictStartArrayLaw_hasDensityOn_orderedRows hn δ hδ μ hμ t ht z).integral_eq_one

theorem aemeasurable_besqStrictStartArrayDeterminantalDensity {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0 < t) (z : Chamber n) :
    AEMeasurable (besqStrictStartArrayDeterminantalDensity hn δ μ t z)
      ((volume : Measure (HalfArray n)).restrict {x | ArrayRowsPositive x}) :=
  (besqStrictStartArrayLaw_hasDensityOn_orderedRows hn δ hδ μ hμ t ht z).1

end MatrixBMDrift.AppendixB
