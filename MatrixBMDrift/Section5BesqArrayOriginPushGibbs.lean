module
public import MatrixBMDrift.Section5BesqArrayOriginPushScaling

/-! Single-contact compact Gibbs curvature bounds. Only one selected scalar
must be below the top row; the other may retain its literal Dirac factor. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Integrating curvature in its one Lebesgue coordinate removes the
regularization scale; the other scalar coordinate can have any sigma-finite measure. -/
theorem lintegral_compact_curvature_one_volume
    {E : Type*} [MeasurableSpace E] (μ : Measure ℝ) [SigmaFinite μ]
    (ν : Measure E) [SigmaFinite ν] (R : Set E) (hR : MeasurableSet R)
    (b ε C : ℝ) (hb : 0 ≤ b) (hε : 0 < ε) (hC : 0 ≤ C)
    (ρ : (ℝ × ℝ) × E → ℝ≥0∞) (hρm : Measurable ρ)
    (hρ : ∀ p, ρ p ≤ ENNReal.ofReal C) :
    (∫⁻ p, neighborCurvatureTest R (fun _ => 0) (-b) b ε b ρ p
      ∂((volume.prod μ).prod ν)) ≤
      (2*ENNReal.ofReal C)*μ (Icc (-b) b)*ν R := by
  let test := neighborCurvatureTest R (fun _ => 0) (-b) b ε b ρ
  have hm : Measurable test := measurable_neighborCurvatureTest R hR _ measurable_const
    (-b) b ε b hε ρ hρm
  rw [lintegral_prod _ hm.aemeasurable]
  rw [lintegral_lintegral_swap (f := fun p r => test (p,r)) hm.aemeasurable]
  have he (r : E) :
      (∫⁻ p : ℝ × ℝ, test (p,r) ∂volume.prod μ) =
      R.indicator (fun r => ∫⁻ y in Icc (-b) b, (∫⁻ z in Icc (-b) b,
        ENNReal.ofReal (softAbsoluteCurvature ε (z-y))*ρ ((z,y),r)) ∂μ) r := by
    have hmr : Measurable (fun p : ℝ × ℝ => test (p,r)) := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hmr.aemeasurable]
    rw [lintegral_lintegral_swap (f := fun z y => test ((z,y),r)) hmr.aemeasurable]
    by_cases hr : r ∈ R
    · rw [indicator_of_mem hr,← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Icc (-b) b
      · rw [indicator_of_mem hy,← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ Icc (-b) b <;> simp [test,neighborCurvatureTest,hr,hy,hz]
      · simp [test,neighborCurvatureTest,hr,hy]
    · simp [test,neighborCurvatureTest,hr]
  simp_rw [he]
  rw [lintegral_indicator hR]
  calc
    _ ≤ ∫⁻ _r in R, (2*ENNReal.ofReal C)*μ (Icc (-b) b) ∂ν := by
      apply lintegral_mono
      intro r
      calc
        _ ≤ ∫⁻ _y in Icc (-b) b, 2*ENNReal.ofReal C ∂μ := by
          apply lintegral_mono
          intro y
          calc
            _ ≤ ∫⁻ z in Icc (-b) b, ENNReal.ofReal (softAbsoluteCurvature ε (z-y))*ENNReal.ofReal C :=
              lintegral_mono (fun z => mul_le_mul' le_rfl (hρ ((z,y),r)))
            _ = (∫⁻ z in Icc (-b) b, ENNReal.ofReal (softAbsoluteCurvature ε (z-y)))*ENNReal.ofReal C :=
              lintegral_mul_const _ (((continuous_softAbsoluteCurvature ε hε).comp
                (continuous_id.sub continuous_const)).measurable.ennreal_ofReal)
            _ ≤ 2*ENNReal.ofReal C := mul_le_mul'
              (lintegral_softAbsoluteCurvature_shift_le_two (by linarith) hε y) le_rfl
        _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

/-- Literal Gibbs reference bound with only the first curvature coordinate
required to have Lebesgue measure. The second may be a top particle. -/
theorem gibbsReference_compact_curvature_one_lower
    {n : ℕ} (hn : 0 < n) (label : Row n) (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val)
    (b ε C : ℝ) (hb : 0 ≤ b) (hε : 0 < ε) (hC : 0 ≤ C)
    (ρ : (ℝ × ℝ) × ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ≥0∞)
    (hρm : Measurable ρ) (hρ : ∀ p, ρ p ≤ ENNReal.ofReal C) :
    (∫⁻ x, neighborCurvatureTest (univ.pi (fun _ => Icc (-b) b)) (fun _ => 0)
      (-b) b ε b ρ (twoCoordinateSplit i j hij
        ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x))
      ∂gibbsReference hn label) ≤
    (2*ENNReal.ofReal C)*ENNReal.ofReal (max 1 (2*b)) *
      ENNReal.ofReal (max 1 (2*b))^Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} := by
  let flat := (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm
  let e := twoCoordinateSplit i j hij
  let R : Set ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) := univ.pi (fun _ => Icc (-b) b)
  let test := neighborCurvatureTest R (fun _ => 0) (-b) b ε b ρ
  have hR : MeasurableSet R := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hm : Measurable test := measurable_neighborCurvatureTest R hR _ measurable_const (-b) b ε b hε ρ hρm
  have hflat := flat.measurableEmbedding.lintegral_map (μ := gibbsReference hn label) (f := fun x => test (e x))
  rw [gibbsReference_map_scalar_coordinates] at hflat
  have hp := measurePreserving_twoCoordinateSplit (gibbsScalarReference hn label) i j hij
  rw [gibbsScalarReference_lower hn label i hi] at hp
  have hs := e.measurableEmbedding.lintegral_map (μ := Measure.pi (gibbsScalarReference hn label)) (f := test)
  rw [hp.map_eq] at hs
  rw [← hflat,← hs]
  apply (lintegral_compact_curvature_one_volume (gibbsScalarReference hn label j) _ R hR b ε C hb hε hC ρ hρm hρ).trans
  exact mul_le_mul' (mul_le_mul' le_rfl (gibbsScalarReference_Icc_le hn label j b))
    (gibbsScalarReference_box_le hn label (fun k : {k : Particle n // ¬(k=i ∨ k=j)} => k.val) b)

theorem gibbsLaw_compact_curvature_one_lower_bound
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (K : Set (HalfArray n)) (hK : IsCompact K) (hCarrier : ∀ x ∈ K, InHalfArray x)
    (w : HalfArray n → ℝ≥0∞) (hwm : Measurable w) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ x, w x ≤ ENNReal.ofReal B) (hwsupp : ∀ x ∉ K, w x=0)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ (M : Measure (Row n)), IsProbabilityMeasure M →
      ∀ ε : ℝ, 0 < ε →
      (∫⁻ x, neighborCurvatureTest (univ.pi (fun _ => Icc (-R) R)) (fun _ => 0) (-R) R ε R (fun _ => 1)
        (twoCoordinateSplit i j hij
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x))*w x
        ∂gibbsLaw hn D.a D.b D.eigenfunction rate M) ≤
      (2*ENNReal.ofReal ((C:ℝ)*B))*ENNReal.ofReal (max 1 (2*R)) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} := by
  classical
  obtain ⟨C,hC⟩ := gibbsDensity_bounded_on_compact_carrier hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD K hK hCarrier
  refine ⟨C,fun M hM ε hε => ?_⟩
  let : IsProbabilityMeasure M := hM
  let Rest := {k : Particle n // ¬(k=i ∨ k=j)}
  let box : Set (Rest → ℝ) := univ.pi (fun _ => Icc (-R) R)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  let flat := (MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm
  let e := flat.trans (twoCoordinateSplit i j hij)
  let dens := {x : HalfArray n | InHalfArray x}.indicator
    (fun x => ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate x))
  have hdm : Measurable dens := measurable_gibbsDensity_indicator hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD
  let ρ (p : (ℝ × ℝ) × (Rest → ℝ)) := dens (e.symm p)*w (e.symm p)
  have hρm : Measurable ρ := (hdm.comp e.symm.measurable).mul (hwm.comp e.symm.measurable)
  have hρ (p : (ℝ × ℝ) × (Rest → ℝ)) : ρ p ≤ ENNReal.ofReal ((C:ℝ)*B) := by
    by_cases hx : e.symm p ∈ K
    · have hc : dens (e.symm p) ≤ ENNReal.ofReal (C:ℝ) := by
        rw [show dens (e.symm p) = ENNReal.ofReal (gibbsDensity hn D.a D.b D.eigenfunction rate (e.symm p)) from
          Set.indicator_of_mem
            (show e.symm p ∈ {x : HalfArray n | InHalfArray x} from hCarrier _ hx) _]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _ hx))
      calc
        _ ≤ ENNReal.ofReal (C:ℝ)*ENNReal.ofReal B := mul_le_mul' hc (hwB _)
        _ = _ := (ENNReal.ofReal_mul C.property).symm
    · simp only [ρ,hwsupp _ hx,mul_zero,zero_le]
  let test := neighborCurvatureTest box (fun _ => 0) (-R) R ε R (fun _ => (1 : ℝ≥0∞))
  let cost (x : HalfArray n) := test (e x)*w x
  have htestm : Measurable test := measurable_neighborCurvatureTest box hbox (fun _ => 0) measurable_const (-R) R ε R hε _ measurable_const
  have hcostm : Measurable cost := (htestm.comp e.measurable).mul hwm
  have hIdentity (x : HalfArray n) : dens x*cost x = neighborCurvatureTest box (fun _ => 0) (-R) R ε R ρ (e x) := by
    unfold cost test neighborCurvatureTest
    split_ifs
    · simp only [ρ,MeasurableEquiv.symm_apply_apply,mul_one]
      ac_rfl
    · simp only [mul_zero,zero_mul]
  have hInner (label : Row n) :
      (∫⁻ x, cost x ∂densityOn (gibbsReference hn label) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction rate)) ≤
      (2*ENNReal.ofReal ((C:ℝ)*B))*ENNReal.ofReal (max 1 (2*R)) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card Rest := by
    rw [densityOn,← withDensity_indicator (measurableSet_InHalfArray n)]
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hcostm]
    simp only [Pi.mul_apply]
    simp_rw [hIdentity]
    exact gibbsReference_compact_curvature_one_lower hn label i j hij hi R ε ((C:ℝ)*B)
      hR hε (mul_nonneg C.property hB) ρ hρm hρ
  change (∫⁻ x, cost x ∂gibbsLaw hn D.a D.b D.eigenfunction rate M) ≤ _
  rw [gibbsLaw,Measure.lintegral_bind
    (measurable_deterministicGibbs hn D hI hcoef hzero hentrance rate hrate hr0 hrD).aemeasurable
    hcostm.aemeasurable]
  apply (lintegral_mono hInner).trans_eq
  simp only [lintegral_const,measure_univ,mul_one]
  congr 2

end MatrixBMDrift
