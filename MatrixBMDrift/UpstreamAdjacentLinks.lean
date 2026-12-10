module

public import MatrixBMDrift.AdjacentGibbsKernels
public import MatrixBMDrift.FellerCompatibility
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Kernel.IndependentTilt
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining

@[expose] public section

open MeasureTheory ProbabilityTheory Set InterlacingDiffusions
open scoped BigOperators ENNReal

namespace MatrixBMDrift

/-- The two projects use the same coordinates and strict positive state space. -/
theorem positiveChamber_eq_interiorStrictChamber (n : ℕ) :
    positiveChamber n = interiorStrictChamber (Ioi 0) n := by
  ext x
  simp only [positiveChamber, orderedIn, interiorStrictChamber,
    InterlacingDiffusions.strictChamber, scalarInteriorProduct, mem_ofPred_eq, mem_inter_iff]
  exact and_comm

/-- The library names its upper row first; the paper names its lower row first. -/
theorem unequalInterlaces_iff_upstream {n : ℕ} (x : Row n) (y : Row (n+1)) :
    unequalInterlaces x y ↔ InterlacingDiffusions.unequalInterlaces y x := Iff.rfl

theorem equalInterlaces_iff_upstream {n : ℕ} (x y : Row n) :
    equalInterlaces x y ↔ InterlacingDiffusions.equalInterlaces y x := by
  simp only [equalInterlaces, InterlacingDiffusions.equalInterlaces]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁, fun i j hij => h₂ i j hij.symm⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁, fun i j hij => h₂ i j hij.symm⟩

/-- Equality of the literal physical fibre, including all weak reflection faces. -/
theorem unequalFibre_eq_upstream {n : ℕ}
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    physicalLiveYFibre (weak := {z | InterlacingDiffusions.unequalInterlaces z.1 z.2}) y =
      {x | x ∈ positiveChamber n ∧ unequalInterlaces x y.val} := by
  ext x
  have hy := y.property.2
  simp only [physicalLiveYFibre, mem_preimage, interlacingLiveSet, mem_ofPred_eq,
    positiveChamber, orderedIn]
  exact ⟨fun h => ⟨⟨h.2.2.2, h.2.1⟩, h.1⟩,
    fun h => ⟨h.2, h.1.2, hy, h.1.1⟩⟩

/-- Unit base point and scale give the exact scale density used in §4. -/
theorem prod_actualPhysicalDualSpeed_eq_scale {n : ℕ} (a b : ℝ → ℝ) {x : Row n}
    (hx : x ∈ positiveChamber n) :
    (∏ i, InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) a b 1 1 (x i)) = ENNReal.ofReal (∏ i, scaleDensity a b (x i)) := by
  simpa only [scalarScaleDensity_one_one] using
    InterlacingDiffusions.Stochastic.ScalarStartLaw.prod_actualPhysicalDualSpeed
      (a := a) (b := b) (c := 1) (hk := (by norm_num : (0 : ℝ) < 1)) x hx.1

private theorem continuous_dualWeight_chamber {n : ℕ} {D : DiffusionFamily}
    {rate : Row n} {θ : ℝ} (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    Continuous (fun x : interiorStrictChamber (Ioi 0) n =>
      dualWeight D.a D.b D.eigenfunction rate θ x.val) := by
  have hθ := (hθD.eigenfunction_smooth_generator_on hrate.1 isOpen_Ioi hI.ge).1
  have hθ0 : ∀ z ∈ Ioi (0 : ℝ), D.eigenfunction θ z ≠ 0 :=
    fun z hz => (hθD.2.2.1 z (hI.ge hz)).ne'
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hs : ContinuousOn (scaleDensity D.a (wideDrift D.a D.b (D.eigenfunction θ))) (Ioi 0) := by
    simpa only [scalarScaleDensity_one_one] using R.scaleDensity_continuousOn (by norm_num : (1 : ℝ) ∈ Ioi 0) 1
  apply Continuous.const_mul
  apply continuous_id.matrix_det.comp
  exact continuous_pi fun i => continuous_pi fun j =>
    (((((hrD i).eigenfunction_smooth_generator_on (hrate.2.2 i).1 isOpen_Ioi hI.ge).1.div hθ hθ0).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).div hs
        (fun z _ => scaleDensity_ne_zero _ _ z)).comp_continuous
          ((continuous_apply j).comp continuous_subtype_val) (fun x => x.property.2 j)

/-- The exact nonnegative lower eigenfunction used to normalize the unequal
library link is measurable, without assumptions outside the physical interval. -/
theorem measurable_upstreamUnequalWeight {n : ℕ} {D : DiffusionFamily}
    {rate : Row n} {θ : ℝ} (hI : D.interval = Ioi 0)
    (hcoef : D.HasSmoothCoefficients) (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    Measurable (fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) :=
  (continuous_dualWeight_chamber hI hcoef hrate hrD hθD).measurable.ennreal_ofReal

/-- Proposition 4.8 computes the actual kernel integral in the pinned unequal
nonregular endpoint construction, with no undetermined multiplicative factor. -/
theorem upstreamUnequal_kernelNormalizer {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a bθ 1 1
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n) speed
    kernelNormalizer L ((fun x => ENNReal.ofReal
      (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection) y =
      ENNReal.ofReal (unequalLinkNormalizer D rate θ y.val) := by
  intro bθ speed L
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R (by norm_num : (1 : ℝ) ∈ Ioi 0) 1
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1)
  have hh := measurable_upstreamUnequalWeight hI hcoef hrate hrD hθD
  obtain ⟨hbar, hbarM, hbarH, hnorm⟩ :=
    kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
      (isClosed_unequalInterlacing n) hm hf hh
  change kernelNormalizer _ _ y = _
  rw [hnorm, unequalFibre_eq_upstream]
  have hy : y.val ∈ positiveChamber (n+1) := by
    rw [positiveChamber_eq_interiorStrictChamber]
    exact y.property
  obtain ⟨hi, he⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).2 y.val ⟨hy.1, hy.2.monotone⟩
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  · apply setLIntegral_congr_fun (measurableSet_unequalFibre y.val)
    intro x hx
    have hx' : x ∈ interiorStrictChamber (Ioi 0) n := by
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact hx.1
    dsimp only
    rw [prod_actualPhysicalDualSpeed_eq_scale D.a _ hx.1, hbarH ⟨x,hx'⟩]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (scaleDensity_pos D.a bθ (x i)).le)]
    congr 1
    exact mul_comm _ _
  · filter_upwards [ae_restrict_mem (measurableSet_unequalFibre y.val)] with x hx
    exact (unequalLinkWeight_pos (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hx.1)).le

/-- Normalizing the literal live-pair link and then reading its lower row is
exactly the normalized fibre density. This uses the upstream map theorem. -/
theorem map_normalizedPhysicalWeightedFibreKernel_lower
    {nx ny : ℕ} {I : Set ℝ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))}
    (hI : IsOpen I) (hw : IsClosed weak)
    {w : ℝ → ℝ≥0∞} (hm : Measurable w) (hf : ∀ z, w z ≠ ∞)
    {hbar : (Fin ny → ℝ) → ℝ≥0∞} (hh : Measurable hbar)
    (y : interiorStrictChamber I nx) :
    let L := physicalWeightedFibreKernel hI hw w
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite hI hw hf
    Measure.map (fun z => z.val.2)
      (normalizedLink L (fun z => hbar z.val.2) y) =
      ((volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) y)).withDensity
        (fun x => (∏ i, w (x i)) *
          (hbar x / kernelNormalizer L (fun z => hbar z.val.2) y)) := by
  intro L
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite hI hw hf
  have hlow : Measurable (fun z : interlacingLiveSet weak I I => z.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  have hbase : Measure.map (fun z : interlacingLiveSet weak I I => z.val.2) (L y) =
      ((volume : Measure (Fin ny → ℝ)).restrict (physicalLiveYFibre (weak := weak) y)).withDensity
        (fun x => ∏ i, w (x i)) := by
    change Measure.map (Prod.snd ∘ Subtype.val) (L y) = _
    rw [← Measure.map_map measurable_snd measurable_subtype_coe,
      map_physicalWeightedFibreKernel hI hw hm hf,
      Measure.map_map measurable_snd
        (show Measurable (Prod.mk y.val : (Fin ny → ℝ) → _) from measurable_const.prodMk measurable_id)]
    exact Measure.map_id
  rw [normalizedLink_apply L (h := fun z => hbar z.val.2) (show Measurable (fun z : interlacingLiveSet weak I I => hbar z.val.2) from hh.comp hlow)]
  change Measure.map _ ((L y).withDensity
    ((fun x => hbar x / kernelNormalizer L (fun z => hbar z.val.2) y) ∘
      (fun z : interlacingLiveSet weak I I => z.val.2))) = _
  rw [map_withDensity_observable _ _ _ hlow (hh.div_const _), hbase]
  exact (withDensity_mul _
    (f := fun x : Fin ny → ℝ => ∏ i, w (x i))
    (g := fun x => hbar x / kernelNormalizer L (fun z => hbar z.val.2) y)
    (show Measurable (fun x : Fin ny → ℝ => ∏ i, w (x i)) from
      Finset.measurable_fun_prod _ fun i _ => hm.comp (measurable_pi_apply i))
    (hh.div_const _)).symm

/-- The lower-row coordinate map identifies the normalized link in the pinned
nonregular unequal coupling with the literal §4 adjacent Gibbs link. -/
theorem upstreamUnequal_normalizedLink_map_lower {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a bθ 1 1
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n) speed
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
      (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
        (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1))
    Measure.map (fun z => z.val.2) (normalizedLink L
      ((fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) =
      unequalLevelLink D rate θ y.val := by
  intro bθ speed L
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
    (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
      (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1))
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R (by norm_num : (1 : ℝ) ∈ Ioi 0) 1
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1)
  have hh := measurable_upstreamUnequalWeight hI hcoef hrate hrD hθD
  obtain ⟨hbar, hbarM, hbarH, _⟩ :=
    kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
      (isClosed_unequalInterlacing n) hm hf hh
  have hLift : ((fun x : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal
      (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘
      (liveYProjection : interlacingLiveSet
        {z | InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0) → _)) =
      (fun z => hbar z.val.2) := by
    funext z
    exact (hbarH (liveYProjection z)).symm
  have hnorm := upstreamUnequal_kernelNormalizer hI hcoef hzero hentrance hrate hrD hθD y
  dsimp only at hnorm
  rw [hLift] at hnorm ⊢
  rw [map_normalizedPhysicalWeightedFibreKernel_lower isOpen_Ioi
    (isClosed_unequalInterlacing n) hm hf hbarM, hnorm, unequalFibre_eq_upstream]
  unfold unequalLevelLink densityOn
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_unequalFibre y.val)] with x hx
  have hx' : x ∈ interiorStrictChamber (Ioi 0) n := by
    rw [← positiveChamber_eq_interiorStrictChamber]
    exact hx.1
  rw [prod_actualPhysicalDualSpeed_eq_scale D.a _ hx.1, hbarH ⟨x,hx'⟩]
  rw [← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_mul]
  · congr 1
    simp only [unequalLinkWeight]
    ring
  · exact (Finset.prod_nonneg fun i _ => (scaleDensity_pos D.a bθ (x i)).le)
  · have hy : y.val ∈ positiveChamber (n+1) := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact y.property
    exact unequalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy

/-- All static positivity and finiteness premises for the unequal endpoint
consumer are supplied by the paper's eigenfunction and fibre results. -/
theorem upstreamUnequal_static_inputs {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a bθ 1 1
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n) speed
    let h := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)
    Measurable h ∧ (∀ x, 0 < h x ∧ h x < ∞) ∧
      ∀ y, 0 < kernelNormalizer L (h ∘ liveYProjection) y ∧
        kernelNormalizer L (h ∘ liveYProjection) y < ∞ := by
  intro bθ speed L h
  refine ⟨measurable_upstreamUnequalWeight hI hcoef hrate hrD hθD, ?_, ?_⟩
  · intro x
    have hx : x.val ∈ positiveChamber n := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact x.property
    exact ⟨ENNReal.ofReal_pos.mpr
      (dualWeight_pos hI hcoef hzero hentrance hrate hrD hθD hx), ENNReal.ofReal_lt_top⟩
  · intro y
    rw [upstreamUnequal_kernelNormalizer hI hcoef hzero hentrance hrate hrD hθD]
    have hy : y.val ∈ positiveChamber (n+1) := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact y.property
    exact ⟨ENNReal.ofReal_pos.mpr
      (unequalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy), ENNReal.ofReal_lt_top⟩

/-- Exact full-pair initial law in the upstream upper-first coordinate order.
The normalized fibre has the literal §4 lower Gibbs link and fixed upper row. -/
theorem upstreamUnequal_normalizedLink_map_pair {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) (n+1)) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a bθ 1 1
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_unequalInterlacing n) speed
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
      (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
        (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1))
    Measure.map Subtype.val (normalizedLink L
      ((fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) =
      Measure.map (Prod.mk y.val) (unequalLevelLink D rate θ y.val) := by
  intro bθ speed L
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_unequalInterlacing n)
    (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
      (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1))
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R (by norm_num : (1 : ℝ) ∈ Ioi 0) 1
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := bθ) (c := 1) (k := 1)
  have hh := measurable_upstreamUnequalWeight hI hcoef hrate hrD hθD
  have hu := ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi
    (isClosed_unequalInterlacing n) hm hf (hh.comp measurable_liveYProjection) y
  have hl := upstreamUnequal_normalizedLink_map_lower hI hcoef hzero hentrance hrate hrD hθD y
  calc
    _ = Measure.map (fun z => (y.val,z.val.2)) (normalizedLink L
        ((fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) := by
      apply Measure.map_congr
      filter_upwards [hu] with z hz
      exact Prod.ext hz rfl
    _ = _ := by
      rw [← hl]
      exact (Measure.map_map
        (show Measurable (Prod.mk y.val : Row n → _) from measurable_const.prodMk measurable_id)
        (show Measurable (fun z : interlacingLiveSet
          {z | InterlacingDiffusions.unequalInterlaces z.1 z.2} (Ioi 0) (Ioi 0) => z.val.2) from
          measurable_snd.comp measurable_subtype_coe)).symm

/-- The equal branch has the same weak reflection faces in the two projects. -/
theorem equalFibre_eq_upstream {n : ℕ}
    (y : interiorStrictChamber (Ioi 0) n) :
    physicalLiveYFibre (weak := {z | InterlacingDiffusions.equalInterlaces z.1 z.2}) y =
      {x | x ∈ positiveChamber n ∧ equalInterlaces x y.val} := by
  ext x
  have hy := y.property.2
  simp only [physicalLiveYFibre, mem_preimage, interlacingLiveSet, mem_ofPred_eq,
    positiveChamber, orderedIn]
  exact ⟨fun h => ⟨⟨h.2.2.2, h.2.1⟩, (equalInterlaces_iff_upstream x y.val).mpr h.1⟩,
    fun h => ⟨(equalInterlaces_iff_upstream x y.val).mp h.2, h.1.2, hy, h.1.1⟩⟩

/-- The compatible dual multiplier cancels the basepoint diffusivity exactly.
Using unit scale on the dual side would give a different constant. -/
theorem prod_actualPhysicalDualSpeed_dual_eq_speed {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) {x : Row n}
    (hx : x ∈ positiveChamber n) :
    (∏ i, InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) a (fun z => deriv a z - b z) 1 (1 / (a 1 * 1)) (x i)) =
      ENNReal.ofReal (∏ i, speedDensity a b (x i)) := by
  have hk : 0 < 1 / (a 1 * 1) := one_div_pos.mpr (mul_pos (R.positive 1 (by norm_num)) zero_lt_one)
  rw [InterlacingDiffusions.Stochastic.ScalarStartLaw.prod_actualPhysicalDualSpeed
    (a := a) (b := fun z => deriv a z - b z) (c := 1) hk x hx.1]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simpa only [scalarSpeedDensity_one_one] using
    R.dual_scaleDensity (by norm_num : (1 : ℝ) ∈ Ioi 0) (hx.1 i) zero_lt_one

/-- Measurability of the exact lower eigenfunction in the equal endpoint branch. -/
theorem measurable_upstreamEqualWeight {n : ℕ} {D : DiffusionFamily}
    {rate : Row n} {θ : ℝ} (hI : D.interval = Ioi 0)
    (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    Measurable (fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) := by
  have hθ := (hθD.eigenfunction_smooth_generator_on hrate.1 isOpen_Ioi hI.ge).1
  have hr := fun i => ((hrD i).eigenfunction_smooth_generator_on
    (hrate.2.2 i).1 isOpen_Ioi hI.ge).1
  have hcont : Continuous (fun x : interiorStrictChamber (Ioi 0) n =>
      relativeDeterminantH D.eigenfunction rate θ x.val) := by
    apply Continuous.div
    · apply continuous_id.matrix_det.comp
      exact continuous_pi fun i => continuous_pi fun j =>
        (hr i).continuousOn.comp_continuous ((continuous_apply j).comp continuous_subtype_val)
          (fun x => x.property.2 j)
    · exact continuous_finsetProd _ fun i _ =>
        hθ.continuousOn.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
          (fun x => x.property.2 i)
    · exact fun x => Finset.prod_ne_zero_iff.mpr fun i _ =>
        (hθD.2.2.1 (x.val i) (hI.ge (x.property.2 i))).ne'
  exact hcont.measurable.ennreal_ofReal

/-- Proposition 4.8 is the exact normalizer of the equal nonregular source link,
instantiated with the dual generator and its compatible scale multiplier. -/
theorem upstreamEqual_kernelNormalizer {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) n) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a (fun z => deriv D.a z - bθ z) 1 (1 / (D.a 1 * 1))
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n) speed
    kernelNormalizer L ((fun x => ENNReal.ofReal
      (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection) y =
      ENNReal.ofReal (equalLinkNormalizer D rate θ y.val) := by
  intro bθ speed L
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R.dual (by norm_num : (1 : ℝ) ∈ Ioi 0) (1 / (D.a 1 * 1))
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1))
  have hh := measurable_upstreamEqualWeight hI hrate hrD hθD
  obtain ⟨hbar, hbarM, hbarH, hnorm⟩ :=
    kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
      (isClosed_equalInterlacing n) hm hf hh
  change kernelNormalizer _ _ y = _
  rw [hnorm, equalFibre_eq_upstream]
  have hy : y.val ∈ positiveChamber n := by
    rw [positiveChamber_eq_interiorStrictChamber]
    exact y.property
  obtain ⟨hi, he⟩ := ((proposition48 n) D rate θ hI hcoef hzero hentrance
    hrate hrD hθD).1 y.val ⟨hy.1, hy.2.monotone⟩
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi]
  · apply setLIntegral_congr_fun (measurableSet_equalFibre y.val)
    intro x hx
    have hx' : x ∈ interiorStrictChamber (Ioi 0) n := by
      rw [← positiveChamber_eq_interiorStrictChamber]
      exact hx.1
    dsimp only
    rw [prod_actualPhysicalDualSpeed_dual_eq_speed R hx.1, hbarH ⟨x,hx'⟩]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
      (by simpa only [scalarSpeedDensity_one_one] using
        (R.speedDensity_pos (c := 1) zero_lt_one (hx.1.1 i)).le))]
    congr 1
    exact mul_comm _ _
  · filter_upwards [ae_restrict_mem (measurableSet_equalFibre y.val)] with x hx
    exact (equalLinkWeight_pos hI hcoef hθD hx.1
      (determinantH_pos hI hcoef hzero hentrance hrate.2.1
        (fun i => (hrate.2.2 i).1) hrD hx.1)).le

/-- The lower-row coordinate map identifies the normalized link in the pinned
nonregular equal coupling with the literal §4 adjacent Gibbs link. -/
theorem upstreamEqual_normalizedLink_map_lower {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) n) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a (fun z => deriv D.a z - bθ z) 1 (1 / (D.a 1 * 1))
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n) speed
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
      (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
        (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1)))
    Measure.map (fun z => z.val.2) (normalizedLink L
      ((fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) =
      equalLevelLink D rate θ y.val := by
  intro bθ speed L
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
    (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
      (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1)))
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R.dual (by norm_num : (1 : ℝ) ∈ Ioi 0) (1 / (D.a 1 * 1))
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1))
  have hh := measurable_upstreamEqualWeight hI hrate hrD hθD
  obtain ⟨hbar, hbarM, hbarH, _⟩ :=
    kernelNormalizer_physicalWeightedFibreKernel_Y isOpen_Ioi
      (isClosed_equalInterlacing n) hm hf hh
  have hLift : ((fun x : interiorStrictChamber (Ioi 0) n => ENNReal.ofReal
      (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘
      (liveYProjection : interlacingLiveSet
        {z | InterlacingDiffusions.equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0) → _)) =
      (fun z => hbar z.val.2) := by
    funext z
    exact (hbarH (liveYProjection z)).symm
  have hnorm := upstreamEqual_kernelNormalizer hI hcoef hzero hentrance hrate hrD hθD y
  dsimp only at hnorm
  rw [hLift] at hnorm ⊢
  rw [map_normalizedPhysicalWeightedFibreKernel_lower isOpen_Ioi
    (isClosed_equalInterlacing n) hm hf hbarM, hnorm, equalFibre_eq_upstream]
  unfold equalLevelLink densityOn
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_equalFibre y.val)] with x hx
  have hx' : x ∈ interiorStrictChamber (Ioi 0) n := by
    rw [← positiveChamber_eq_interiorStrictChamber]
    exact hx.1
  rw [prod_actualPhysicalDualSpeed_dual_eq_speed R hx.1, hbarH ⟨x,hx'⟩]
  rw [← ENNReal.ofReal_div_of_pos, ← ENNReal.ofReal_mul]
  · congr 1
    simp only [equalLinkWeight]
    ring
  · exact (Finset.prod_nonneg fun i _ =>
      (by simpa only [scalarSpeedDensity_one_one] using
        (R.speedDensity_pos (c := 1) zero_lt_one (hx.1.1 i)).le))
  · have hy : y.val ∈ positiveChamber n := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact y.property
    exact equalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy

/-- All static positivity and finiteness premises for the equal endpoint
consumer are supplied by the paper's eigenfunction and fibre results. -/
theorem upstreamEqual_static_inputs {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a (fun z => deriv D.a z - bθ z) 1 (1 / (D.a 1 * 1))
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n) speed
    let h := fun x : interiorStrictChamber (Ioi 0) n =>
      ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)
    Measurable h ∧ (∀ x, 0 < h x ∧ h x < ∞) ∧
      ∀ y, 0 < kernelNormalizer L (h ∘ liveYProjection) y ∧
        kernelNormalizer L (h ∘ liveYProjection) y < ∞ := by
  intro bθ speed L h
  refine ⟨measurable_upstreamEqualWeight hI hrate hrD hθD, ?_, ?_⟩
  · intro x
    have hx : x.val ∈ positiveChamber n := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact x.property
    exact ⟨ENNReal.ofReal_pos.mpr
      (relativeDeterminantH_pos hI hθD hx
        (determinantH_pos hI hcoef hzero hentrance hrate.2.1
          (fun i => (hrate.2.2 i).1) hrD hx)), ENNReal.ofReal_lt_top⟩
  · intro y
    rw [upstreamEqual_kernelNormalizer hI hcoef hzero hentrance hrate hrD hθD]
    have hy : y.val ∈ positiveChamber n := by
      rw [positiveChamber_eq_interiorStrictChamber]
      exact y.property
    exact ⟨ENNReal.ofReal_pos.mpr
      (equalLinkNormalizer_pos hI hcoef hzero hentrance hrate hrD hθD hy), ENNReal.ofReal_lt_top⟩

/-- Exact full-pair initial law in the upstream upper-first coordinate order.
The normalized fibre has the literal §4 lower Gibbs link and fixed upper row. -/
theorem upstreamEqual_normalizedLink_map_pair {n : ℕ} {D : DiffusionFamily}
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    {rate : Row n} {θ : ℝ} (hrate : orderedParametersBelow rate θ)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i)) (hθD : D.IsAdmissibleAt θ)
    (y : interiorStrictChamber (Ioi 0) n) :
    let bθ := wideDrift D.a D.b (D.eigenfunction θ)
    let speed := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed
      (Ioi 0) D.a (fun z => deriv D.a z - bθ z) 1 (1 / (D.a 1 * 1))
    let L := physicalWeightedFibreKernel isOpen_Ioi (isClosed_equalInterlacing n) speed
    letI : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
      (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
        (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1)))
    Measure.map Subtype.val (normalizedLink L
      ((fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) =
      Measure.map (Prod.mk y.val) (equalLevelLink D rate θ y.val) := by
  intro bθ speed L
  let : IsSFiniteKernel L := physicalWeightedFibreKernel_isSFinite isOpen_Ioi (isClosed_equalInterlacing n)
    (InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
      (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1)))
  have R := hcoef.wideDrift_regularOn hθD hrate.1 hI
  have hm := InterlacingDiffusions.Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed
    R.dual (by norm_num : (1 : ℝ) ∈ Ioi 0) (1 / (D.a 1 * 1))
  have hf := InterlacingDiffusions.Stochastic.ScalarStartLaw.actualPhysicalDualSpeed_ne_top
    (I := Ioi 0) (a := D.a) (b := fun z => deriv D.a z - bθ z) (c := 1) (k := 1 / (D.a 1 * 1))
  have hh := measurable_upstreamEqualWeight hI hrate hrD hθD
  have hu := ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi
    (isClosed_equalInterlacing n) hm hf (hh.comp measurable_liveYProjection) y
  have hl := upstreamEqual_normalizedLink_map_lower hI hcoef hzero hentrance hrate hrD hθD y
  calc
    _ = Measure.map (fun z => (y.val,z.val.2)) (normalizedLink L
        ((fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val)) ∘ liveYProjection) y) := by
      apply Measure.map_congr
      filter_upwards [hu] with z hz
      exact Prod.ext hz rfl
    _ = _ := by
      rw [← hl]
      exact (Measure.map_map
        (show Measurable (Prod.mk y.val : Row n → _) from measurable_const.prodMk measurable_id)
        (show Measurable (fun z : interlacingLiveSet
          {z | InterlacingDiffusions.equalInterlaces z.1 z.2} (Ioi 0) (Ioi 0) => z.val.2) from
          measurable_snd.comp measurable_subtype_coe)).symm


end MatrixBMDrift
