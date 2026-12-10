module

public import MatrixBMDrift.AppendixBArrayMeasure
public import MatrixBMDrift.Section5BesqEntranceTheorem
public import MatrixBMDrift.BesqGibbsInitialization

/-! The actual positive-time zero-entrance BESQ Gibbs probability and its
full-array determinant-product Lebesgue density. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

private theorem continuousOn_zero_jet {ν : ℝ} (hν : 0≤ν) (t : Time) (ht : 0<t) (j : ℕ) :
    ContinuousOn (fun y=>iteratedDeriv j (fun u=>besqDensity ν t u y) 0) (Ioi 0) := by
  induction j generalizing ν with
  | zero => exact (continuous_besqDensity hν t 0).continuousOn
  | succ j ih =>
    have hc : ContinuousOn (fun y=>(2*(t:ℝ))⁻¹ *
        (iteratedDeriv j (fun u=>besqDensity (ν+1) t u y) 0 -
          iteratedDeriv j (fun u=>besqDensity ν t u y) 0)) (Ioi 0) :=
      continuousOn_const.mul ((ih (by linarith : 0≤ν+1)).sub (ih hν))
    apply hc.congr
    intro y hy
    exact section5_iteratedDeriv_besqDensity_start_succ hν t ht j 0 hy

/-- Literal zero-start BESQ jets are continuous in the positive terminal variable. -/
theorem continuousOn_zero_divided_jet {ν : ℝ} (hν : 0≤ν)
    (t : Time) (ht : 0<t) (j : ℕ) :
    ContinuousOn (fun y=>dividedDerivative j (fun u=>besqDensity ν t u y) 0) (Ioi 0) := by
  unfold dividedDerivative
  exact (continuousOn_zero_jet hν t ht j).div_const _

/-- The exact zero-start density has a measurable nonnegative carrier
version, proved from its literal finite jet determinants. -/
theorem measurable_zeroEntrance_carrierDensity {n : ℕ} {ν : ℝ} (hν : 0≤ν)
    (μ : Row n) (hμ : StrictMono μ) (t : Time) (ht : 0<t) :
    Measurable ((positiveChamber n).indicator
      (fun y=>ENNReal.ofReal (driftSpectralDensity ν μ t 0 y))) := by
  classical
  have hj (i j : Fin n) : Continuous (fun y : positiveChamber n =>
      dividedDerivative i.val (fun u=>besqDensity ν t u (y.val j)) 0) := by
    let f : positiveChamber n → Ioi (0:ℝ) := fun y=>⟨y.val j,y.property.1 j⟩
    have hf : Continuous f := ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
    have hComp := (continuousOn_zero_divided_jet hν t ht i.val).domRestrict.comp hf
    exact hComp
  have hp (i j : Fin n) : Continuous (fun y : positiveChamber n => besselPhi ν (μ i/2) (y.val j)) := by
    unfold besselPhi
    exact (contDiff_besselSeries hν).continuous.comp ((continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)))
  have hdetJ : Continuous (fun y : positiveChamber n =>
      (Matrix.of fun i j : Fin n => dividedDerivative i.val (fun u=>besqDensity ν t u (y.val j)) 0).det) :=
    (continuous_pi fun i=>continuous_pi fun j=>hj i j).matrix_det
  have hdetP : Continuous (fun y : positiveChamber n =>
      (Matrix.of fun i j : Fin n => besselPhi ν (μ i/2) (y.val j)).det) :=
    (continuous_pi fun i=>continuous_pi fun j=>hp i j).matrix_det
  have hc : Continuous (fun y : positiveChamber n => driftSpectralDensity ν μ t 0 y.val) := by
    simp_rw [section5_driftSpectralDensity_zero_eq_alternants hν hμ t (Subtype.prop _)]
    exact continuous_const.mul (hdetJ.mul hdetP)
  have hm := hc.measurable.ennreal_ofReal.dite (g:=fun _ => (0:ℝ≥0∞))
    measurable_const (measurableSet_positiveChamber n)
  convert hm using 1
  funext y
  by_cases hy : y∈positiveChamber n <;> simp [hy]

/-- Measurability and positivity of the literal BESQ Gibbs carrier density. -/
theorem besqGibbs_carrierDensity_measurable_pos {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) :
    Measurable ({x : HalfArray n | InHalfArray x}.indicator
      (fun x=>ENNReal.ofReal (gibbsDensity hn (fun u=>2*u) (fun _=>δ)
        (besselPhi (δ/2-1)) (fun i=>μ.val i/2) x))) ∧
    ∀ x : HalfArray n, InHalfArray x →
      0<gibbsDensity hn (fun u=>2*u) (fun _=>δ) (besselPhi (δ/2-1)) (fun i=>μ.val i/2) x := by
  obtain ⟨D,hI,ha,hb,hp,hψ,hD⟩ := exists_besq_admissibleInteriorDiffusionFamily δ hδ
  have hν : 0≤δ/2-1 := by linarith
  have hentrance : EntranceZeroNaturalInfinity D.a D.b := by
    rw [ha,hb]
    convert entranceZeroNaturalInfinity_bessel hν using 1
    funext u
    ring
  have hrate : StrictMono (fun i=>μ.val i/2) := hμ.div_const (by norm_num)
  have hr0 (i : Fin n) : 0≤μ.val i/2 := div_nonneg (μ.property.1 i) (by norm_num)
  have hrD (i : Fin n) := hD.2 _ (hr0 i)
  constructor
  · simpa only [ha,hb,hψ] using measurable_gibbsDensity_indicator hn D hI hD.1
      (hD.2 0 le_rfl) hentrance _ hrate hr0 hrD
  · intro x hx
    simpa only [ha,hb,hψ] using gibbsDensity_pos hn D hI hD.1
      (hD.2 0 le_rfl) hentrance _ hrate hr0 hrD hx

/-- A concrete initial law for the fixed-time Appendix-B alternating array:
the proved BESQ origin entrance at positive time, lifted by the actual Gibbs kernel. -/
def zeroEntranceArrayLaw {n : ℕ} (hn : 0<n) (δ : ℝ) (μ : ClosedChamber n) (t : Time) :
    Measure (HalfArray n) :=
  gibbsLaw hn (fun u=>2*u) (fun _=>δ) (besselPhi (δ/2-1)) (fun i=>μ.val i/2)
    (wideBesqZeroEntranceMeasure (δ/2-1) μ t)

/-- This concrete initial law is an actual probability and has exactly the
prescribed zero-entrance top marginal. -/
theorem zeroEntranceArrayLaw_probability_and_top {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    IsProbabilityMeasure (zeroEntranceArrayLaw hn δ μ t) ∧
      (zeroEntranceArrayLaw hn δ μ t).map (topRow hn) = wideBesqZeroEntranceMeasure (δ/2-1) μ t := by
  obtain ⟨Q,hQ,hEntrance,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  obtain ⟨hProb,hSupport,hComp⟩ := hEntrance t ht
  have := hProb
  exact besqGibbs_isProbabilityMeasure_and_top_marginal hn δ hδ μ hμ _ hSupport


/-- The explicit finite determinant product on the full array carrier. -/
def zeroEntranceArrayDeterminantalDensity {n : ℕ} (hn : 0<n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (x : HalfArray n) : ℝ :=
  zeroEntranceArrayConstant δ μ.val t * zeroEntranceArrayTerminal hn δ μ.val t x *
    ∏ j ∈ Finset.range (n-1), arrayLayerDeterminant (fun u=>2*u) (fun _=>δ)
      (besselPhi (δ/2-1)) (gibbsParameter (fun i=>μ.val i/2)) x j

/-- The concrete BESQ zero-entrance Gibbs law is literally a continuous
product-of-determinants ensemble with respect to full-array Lebesgue measure.
All virtual rows are included in `arrayLayerDeterminant`; adjacent ties are
removed only through their proved Lebesgue-null property. -/
theorem zeroEntranceArrayLaw_eq_determinantalDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    zeroEntranceArrayLaw hn δ μ t =
      densityOn (volume : Measure (HalfArray n)) {x | InHalfArray x}
        (zeroEntranceArrayDeterminantalDensity hn δ μ t) := by
  have hν : 0≤δ/2-1 := by linarith
  have hF := measurable_zeroEntrance_carrierDensity hν μ.val hμ t ht
  have hW := (besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).1
  unfold zeroEntranceArrayLaw wideBesqZeroEntranceMeasure
  rw [densityOn, ← withDensity_indicator (measurableSet_positiveChamber n),
    gibbsLaw_withDensity_eq hn _ _ _ _ _ hF hW,
    densityOn, ← withDensity_indicator (measurableSet_InHalfArray n)]
  apply withDensity_congr_ae
  filter_upwards [ae_arrayAdjacentSeparated n] with x hsep
  by_cases hx : InHalfArray x
  · have htop := topRow_mem_positiveChamber hn hx.1
    simp only [Set.indicator, Set.mem_ofPred_eq, hx, htop, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (driftSpectralDensity_zero_nonneg_of_strict hν μ hμ t ht htop)]
    apply congrArg ENNReal.ofReal
    exact zeroEntranceArrayDensity_eq_product hn δ hδ μ.val hμ μ.property.1 t hx hsep
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]

/-- Actual evolved supplied arrays at every positive entrance time have
the same explicit determinant-product density, not merely a formal weight. -/
theorem zeroEntrance_supplied_arrayLaw_eq_determinantalDensity
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (P : Measure Ω) (X W LP UP : Time → Ω → HalfArray n) (t s : Time) (ht : 0<t)
    (hInit : P.map (X 0) = zeroEntranceArrayLaw hn δ μ t)
    (hRef : IsReflectedHalfArray P X W LP UP (fun u=>2*u)
      (levelDrift (fun u=>2*u) (fun _=>δ) (besselPhi (δ/2-1)) (fun i=>μ.val i/2))) :
    P.map (X s) = densityOn (volume : Measure (HalfArray n)) {x | InHalfArray x}
      (zeroEntranceArrayDeterminantalDensity hn δ μ (t+s)) := by
  rw [proposition57_besq_zero hn δ hδ μ hμ P X W LP UP t s ht hInit hRef]
  exact zeroEntranceArrayLaw_eq_determinantalDensity hn δ hδ μ hμ (t+s)
    (ht.trans_le (le_add_of_nonneg_right (show 0≤s from zero_le)))


/-- A measurable nonnegative representative of the same determinant-product
carrier. It is expressed as top entrance density times Gibbs density so its
measurability follows from the proved entrance and Gibbs constructions. -/
def zeroEntranceArrayLebesgueDensity {n : ℕ} (hn : 0<n) (δ : ℝ)
    (μ : ClosedChamber n) (t : Time) (x : HalfArray n) : ℝ≥0∞ :=
  (positiveChamber n).indicator
    (fun y=>ENNReal.ofReal (driftSpectralDensity (δ/2-1) μ.val t 0 y)) (topRow hn x) *
  {x : HalfArray n | InHalfArray x}.indicator
    (fun y=>ENNReal.ofReal (gibbsDensity hn (fun u=>2*u) (fun _=>δ)
      (besselPhi (δ/2-1)) (fun i=>μ.val i/2) y)) x

theorem measurable_zeroEntranceArrayLebesgueDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) : Measurable (zeroEntranceArrayLebesgueDensity hn δ μ t) := by
  exact ((measurable_zeroEntrance_carrierDensity (by linarith : 0≤δ/2-1) μ.val hμ t ht).comp
    (measurable_topRow hn)).mul (besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).1

theorem zeroEntranceArrayLaw_eq_withDensity {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    zeroEntranceArrayLaw hn δ μ t = volume.withDensity (zeroEntranceArrayLebesgueDensity hn δ μ t) := by
  unfold zeroEntranceArrayLaw wideBesqZeroEntranceMeasure
  rw [densityOn, ← withDensity_indicator (measurableSet_positiveChamber n)]
  exact gibbsLaw_withDensity_eq hn _ _ _ _ _
    (measurable_zeroEntrance_carrierDensity (by linarith : 0≤δ/2-1) μ.val hμ t ht)
    (besqGibbs_carrierDensity_measurable_pos hn δ hδ μ hμ).1

/-- The measurable representative is almost everywhere exactly the explicit
product of determinants, including its positive/interlacing carrier. -/
theorem ae_zeroEntranceArrayLebesgueDensity_eq_product {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    (t : Time) (ht : 0<t) :
    ∀ᵐ x : HalfArray n, zeroEntranceArrayLebesgueDensity hn δ μ t x =
      {x | InHalfArray x}.indicator
        (fun y=>ENNReal.ofReal (zeroEntranceArrayDeterminantalDensity hn δ μ t y)) x := by
  filter_upwards [ae_arrayAdjacentSeparated n] with x hsep
  unfold zeroEntranceArrayLebesgueDensity
  by_cases hx : InHalfArray x
  · have htop := topRow_mem_positiveChamber hn hx.1
    simp only [Set.indicator, Set.mem_ofPred_eq, hx, htop, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (driftSpectralDensity_zero_nonneg_of_strict
      (by linarith : 0≤δ/2-1) μ hμ t ht htop)]
    exact congrArg ENNReal.ofReal
      (zeroEntranceArrayDensity_eq_product hn δ hδ μ.val hμ μ.property.1 t hx hsep)
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]

end MatrixBMDrift.AppendixB
