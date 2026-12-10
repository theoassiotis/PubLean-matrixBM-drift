module

public import MatrixBMDrift.FibrePositivity
public import Mathlib.Probability.Kernel.WithDensity
import MatrixBMDrift.DiffusionEigenfunction

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace MatrixBMDrift

private theorem continuous_row_coordinate {n : ℕ} {S : Set (Row n)} (i : Fin n) :
    Continuous (fun x : S => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private theorem continuous_relativeDeterminant_on_chamber {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
    (hr : ∀ i, ContinuousOn (D.eigenfunction (rate i)) (Ioi 0))
    (hθ : ContinuousOn (D.eigenfunction θ) (Ioi 0))
    (hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0) :
    Continuous (fun x : positiveChamber n => relativeDeterminantH D.eigenfunction rate θ x) := by
  apply Continuous.div
  · apply continuous_id.matrix_det.comp
    exact continuous_pi fun i => continuous_pi fun j =>
      (hr i).comp_continuous (continuous_row_coordinate j) (fun x => x.property.1 j)
  · exact continuous_finsetProd _ fun i _ =>
      hθ.comp_continuous (continuous_row_coordinate i) (fun x => x.property.1 i)
  · exact fun x => Finset.prod_ne_zero_iff.mpr (fun i _ => hθ0 _ (x.property.1 i))

private theorem continuous_dualWeight_on_chamber {n : ℕ}
    {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
    (hr : ∀ i, ContDiffOn ℝ 2 (D.eigenfunction (rate i)) (Ioi 0))
    (hθ : ContDiffOn ℝ 2 (D.eigenfunction θ) (Ioi 0))
    (hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0)
    (hs : ContinuousOn (scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))) (Ioi 0)) :
    Continuous (fun x : positiveChamber n => dualWeight D.a D.b D.eigenfunction rate θ x) := by
  apply Continuous.const_mul
  apply continuous_id.matrix_det.comp
  exact continuous_pi fun i => continuous_pi fun j =>
    ((((hr i).div hθ hθ0).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).div
      hs (fun z _ => scaleDensity_ne_zero _ _ z)).comp_continuous
        (continuous_row_coordinate j) (fun x => x.property.1 j)

private theorem continuous_wide_scale_speed {D : DiffusionFamily} {θ : ℝ}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hθ : ContDiffOn ℝ 2 (D.eigenfunction θ) (Ioi 0))
    (hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0) :
    ContinuousOn (scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))) (Ioi 0) ∧
    ContinuousOn (speedDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))) (Ioi 0) := by
  have ha : ContinuousOn D.a (Ioi 0) := hI ▸ hcoef.2.1.continuousOn
  have hb : ContinuousOn D.b (Ioi 0) := hI ▸ hcoef.2.2.1.continuousOn
  have ha0 : ∀ z ∈ Ioi (0 : ℝ), D.a z ≠ 0 :=
    fun z hz => (hcoef.2.2.2 z (hI ▸ hz)).ne'
  have hw : ContinuousOn (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) := by
    unfold wideDrift
    exact hb.add (((continuousOn_const.mul ha).mul
      (hθ.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).div hθ.continuousOn hθ0)
  exact ⟨scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hw ha0,
    speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num) ha hw ha0⟩

private theorem continuous_eigenfunction_of_admissible {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) {r : ℝ} (hr : 0 ≤ r) (hD : D.IsAdmissibleAt r) :
    ContDiffOn ℝ 2 (D.eigenfunction r) (Ioi 0) :=
  (hD.eigenfunction_smooth_generator_on hr isOpen_Ioi (hI ▸ subset_rfl)).1

private theorem measurableSet_equalInterlaces_pairs (n : ℕ) :
    MeasurableSet {p : Row n × Row n | equalInterlaces p.2 p.1} := by
  simp only [equalInterlaces, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le
    ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd))

private theorem measurableSet_unequalInterlaces_pairs (n : ℕ) :
    MeasurableSet {p : Row (n + 1) × Row n | unequalInterlaces p.2 p.1} := by
  simp only [unequalInterlaces, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le ((measurable_pi_apply i.castSucc).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i.succ).comp measurable_fst))

private def adjacentCarrier {m n : ℕ} (R : Row n → Row m → Prop) : Set (Row m × Row n) :=
  {p | p.1 ∈ positiveChamber m ∧ p.2 ∈ positiveChamber n ∧ R p.2 p.1}

private theorem measurableSet_adjacentCarrier {m n : ℕ} {R : Row n → Row m → Prop}
    (hR : MeasurableSet {p : Row m × Row n | R p.2 p.1}) :
    MeasurableSet (adjacentCarrier R) :=
  ((measurableSet_positiveChamber m).preimage measurable_fst).inter
    (((measurableSet_positiveChamber n).preimage measurable_snd).inter hR)

private noncomputable def adjacentDensity {m n : ℕ} (R : Row n → Row m → Prop)
    (w : Row n → ℝ) (Z : Row m → ℝ) (p : Row m × Row n) : ℝ≥0∞ :=
  (adjacentCarrier R).indicator (fun q => ENNReal.ofReal (w q.2 / Z q.1)) p

private theorem measurable_adjacentDensity {m n : ℕ} {R : Row n → Row m → Prop}
    {w : Row n → ℝ} {Z : Row m → ℝ}
    (hR : MeasurableSet {p : Row m × Row n | R p.2 p.1})
    (hw : Continuous fun x : positiveChamber n => w x)
    (hZ : Continuous fun y : positiveChamber m => Z y) :
    Measurable (adjacentDensity R w Z) := by
  classical
  let S := adjacentCarrier R
  have hm : MeasurableSet S := measurableSet_adjacentCarrier hR
  have hu : Measurable (fun p : S => (⟨p.val.1, p.property.1⟩ : positiveChamber m)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  have hl : Measurable (fun p : S => (⟨p.val.2, p.property.2.1⟩ : positiveChamber n)) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hd := (((hw.measurable.comp hl).div (hZ.measurable.comp hu)).ennreal_ofReal).dite
    (g := fun _ => (0 : ℝ≥0∞)) measurable_const hm
  convert hd using 1
  ext p
  by_cases hp : p ∈ S <;> simp [adjacentDensity, S, hp]

private noncomputable def adjacentKernel {m n : ℕ} (R : Row n → Row m → Prop)
    (w : Row n → ℝ) (Z : Row m → ℝ) : Kernel (Row m) (Row n) := by
  classical
  exact Kernel.piecewise (measurableSet_positiveChamber m)
    ((Kernel.const (Row m) volume).withDensity (fun y x => adjacentDensity R w Z (y, x)))
    (Kernel.const (Row m) (Measure.dirac 0))

private theorem adjacentKernel_apply {m n : ℕ} {R : Row n → Row m → Prop}
    {w : Row n → ℝ} {Z : Row m → ℝ} (hm : Measurable (adjacentDensity R w Z))
    {y : Row m} (hy : y ∈ positiveChamber m)
    (hS : MeasurableSet {x | x ∈ positiveChamber n ∧ R x y}) :
    adjacentKernel R w Z y =
      densityOn volume {x | x ∈ positiveChamber n ∧ R x y} (fun x => w x / Z y) := by
  classical
  rw [adjacentKernel, Kernel.piecewise_apply, ite_eq_left hy,
    Kernel.withDensity_apply _ (f := fun y x => adjacentDensity R w Z (y, x)) hm,
    Kernel.const_apply, densityOn, ← withDensity_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ positiveChamber n ∧ R x y <;>
    simp [adjacentDensity, adjacentCarrier, hy, hx]

private theorem adjacentKernel_apply_outside {m n : ℕ} {R : Row n → Row m → Prop}
    {w : Row n → ℝ} {Z : Row m → ℝ} {y : Row m} (hy : y ∉ positiveChamber m) :
    adjacentKernel R w Z y = Measure.dirac 0 := by
  classical
  rw [adjacentKernel, Kernel.piecewise_apply, ite_eq_right hy, Kernel.const_apply]

/-- The equal-width Gibbs link on strict positive rows, extended by a point
mass at zero outside its state space. -/
noncomputable def equalLevelKernel {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :
    Kernel (Row n) (Row n) :=
  adjacentKernel equalInterlaces (equalLinkWeight D rate θ) (equalLinkNormalizer D rate θ)

/-- The Gibbs link down from a row one particle longer. -/
noncomputable def unequalLevelKernel {n : ℕ} (D : DiffusionFamily) (rate : Row n) (θ : ℝ) :
    Kernel (Row (n + 1)) (Row n) :=
  adjacentKernel unequalInterlaces (unequalLinkWeight D rate θ) (unequalLinkNormalizer D rate θ)

theorem equalLevelKernel_apply {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    equalLevelKernel D rate θ y = equalLevelLink D rate θ y := by
  have hr := fun i => continuous_eigenfunction_of_admissible hI (hrate.2.2 i).1 (hrD i)
  have hθ := continuous_eigenfunction_of_admissible hI hrate.1 hθD
  have hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0 :=
    fun z hz => (hθD.2.2.1 z (hI ▸ hz)).ne'
  obtain ⟨hs, hm⟩ := continuous_wide_scale_speed hI hcoef hθ hθ0
  refine adjacentKernel_apply (w := equalLinkWeight D rate θ)
    (Z := equalLinkNormalizer D rate θ) ?_ hy (measurableSet_equalFibre y)
  apply measurable_adjacentDensity (measurableSet_equalInterlaces_pairs n)
  · apply (continuous_relativeDeterminant_on_chamber
      (fun i => (hr i).continuousOn) hθ.continuousOn hθ0).mul
    exact continuous_finsetProd _ fun i _ =>
      hm.comp_continuous (continuous_row_coordinate i) (fun x => x.property.1 i)
  · exact (continuous_dualWeight_on_chamber hr hθ hθ0 hs).div_const _

theorem unequalLevelKernel_apply {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row (n + 1)} (hy : y ∈ positiveChamber (n + 1)) :
    unequalLevelKernel D rate θ y = unequalLevelLink D rate θ y := by
  have hr := fun i => continuous_eigenfunction_of_admissible hI (hrate.2.2 i).1 (hrD i)
  have hθ := continuous_eigenfunction_of_admissible hI hrate.1 hθD
  have hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0 :=
    fun z hz => (hθD.2.2.1 z (hI ▸ hz)).ne'
  obtain ⟨hs, _⟩ := continuous_wide_scale_speed hI hcoef hθ hθ0
  refine adjacentKernel_apply (w := unequalLinkWeight D rate θ)
    (Z := unequalLinkNormalizer D rate θ) ?_ hy (measurableSet_unequalFibre y)
  apply measurable_adjacentDensity (measurableSet_unequalInterlaces_pairs n)
  · apply (continuous_dualWeight_on_chamber hr hθ hθ0 hs).mul
    exact continuous_finsetProd _ fun i _ =>
      hs.comp_continuous (continuous_row_coordinate i) (fun x => x.property.1 i)
  · apply continuous_relativeDeterminant_on_chamber _ hθ.continuousOn hθ0
    intro i
    by_cases hi : i.val < n
    · simpa [appendParameter, hi] using (hr ⟨i.val, hi⟩).continuousOn
    · simpa [appendParameter, hi] using hθ.continuousOn

theorem equalLevelKernel_isMarkovKernel {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    IsMarkovKernel (equalLevelKernel D rate θ) := by
  constructor
  intro y
  by_cases hy : y ∈ positiveChamber n
  · rw [equalLevelKernel_apply hI hcoef hrate hrD hθD hy]
    exact equalLevelLink_isProbabilityMeasure hI hcoef hzero hentrance hrate hrD hθD hy
  · rw [equalLevelKernel, adjacentKernel_apply_outside hy]
    infer_instance

theorem unequalLevelKernel_isMarkovKernel {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    IsMarkovKernel (unequalLevelKernel D rate θ) := by
  constructor
  intro y
  by_cases hy : y ∈ positiveChamber (n + 1)
  · rw [unequalLevelKernel_apply hI hcoef hrate hrD hθD hy]
    exact unequalLevelLink_isProbabilityMeasure hI hcoef hzero hentrance hrate hrD hθD hy
  · rw [unequalLevelKernel, adjacentKernel_apply_outside hy]
    infer_instance

/-- A draw from the equal-width link lies in its positive interlacing fibre. -/
theorem ae_equalLevelKernel_interlaces {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row n} (hy : y ∈ positiveChamber n) :
    ∀ᵐ x ∂equalLevelKernel D rate θ y, x ∈ positiveChamber n ∧ equalInterlaces x y := by
  rw [equalLevelKernel_apply hI hcoef hrate hrD hθD hy, equalLevelLink, densityOn]
  exact (ae_restrict_mem (measurableSet_equalFibre y)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- A draw from the unequal-width link lies in its positive interlacing fibre. -/
theorem ae_unequalLevelKernel_interlaces {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    {y : Row (n + 1)} (hy : y ∈ positiveChamber (n + 1)) :
    ∀ᵐ x ∂unequalLevelKernel D rate θ y, x ∈ positiveChamber n ∧ unequalInterlaces x y := by
  rw [unequalLevelKernel_apply hI hcoef hrate hrD hθD hy, unequalLevelLink, densityOn]
  exact (ae_restrict_mem (measurableSet_unequalFibre y)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

end MatrixBMDrift
