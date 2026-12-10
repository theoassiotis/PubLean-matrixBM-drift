module

public import MatrixBMDrift.Section4LocalTimeGibbsStrips
public import MatrixBMDrift.GibbsNormalization

/-! Compact curvature-strip expectation for the actual general Gibbs law,
with arbitrary probability law of its top row. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped ENNReal NNReal
open LaguerreGeneral.Internal

namespace MatrixBMDrift

/-- A compactly supported nonnegative weight times the neighboring curvature
strip has expectation `O(δ)`, uniformly in curvature scale and in the arbitrary
top-row probability law. This plugs the actual Gibbs density into the exact
product-reference estimate; it does not assume a regulator-null conclusion. -/
theorem gibbsLaw_compact_neighbor_curvature_bound
    {n : ℕ} (hn : 0 < n) (D : DiffusionFamily)
    (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (K : Set (HalfArray n)) (hK : IsCompact K) (hCarrier : ∀ x ∈ K, InHalfArray x)
    (w : HalfArray n → ℝ≥0∞) (hwm : Measurable w) (B : ℝ) (hB : 0 ≤ B)
    (hwB : ∀ x, w x ≤ ENNReal.ofReal B) (hwsupp : ∀ x ∉ K, w x=0)
    (i j : Particle n) (hij : i ≠ j)
    (hi : i.1.val < (topLevel hn).val) (hj : j.1.val < (topLevel hn).val)
    (wall : ({k : Particle n // ¬(k=i ∨ k=j)} → ℝ) → ℝ) (hwall : Measurable wall)
    (a b R : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ≥0, ∀ (M : Measure (Row n)), IsProbabilityMeasure M →
      ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ →
      (∫⁻ x, neighborCurvatureTest (univ.pi (fun _ => Icc (-R) R)) wall a b ε δ (fun _ => 1)
        (twoCoordinateSplit i j hij
          ((MeasurableEquiv.piCurry (fun (k : Level n) (_ : Fin (rowWidth k)) => ℝ)).symm x))*w x
        ∂gibbsLaw hn D.a D.b D.eigenfunction rate M) ≤
      ENNReal.ofReal (4*(C:ℝ)*B*δ) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card {k : Particle n // ¬(k=i ∨ k=j)} := by
  classical
  obtain ⟨C,hC⟩ := gibbsDensity_bounded_on_compact_carrier hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD K hK hCarrier
  refine ⟨C,fun M hM ε δ hε hδ => ?_⟩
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
  let test := neighborCurvatureTest box wall a b ε δ (fun _ => (1 : ℝ≥0∞))
  let cost (x : HalfArray n) := test (e x)*w x
  have htestm : Measurable test := measurable_neighborCurvatureTest box hbox wall hwall a b ε δ hε _ measurable_const
  have hcostm : Measurable cost := (htestm.comp e.measurable).mul hwm
  have hIdentity (x : HalfArray n) : dens x*cost x = neighborCurvatureTest box wall a b ε δ ρ (e x) := by
    unfold cost test neighborCurvatureTest
    split_ifs
    · simp only [ρ,MeasurableEquiv.symm_apply_apply,mul_one]
      ac_rfl
    · simp only [mul_zero,zero_mul]
  have hInner (label : Row n) :
      (∫⁻ x, cost x ∂densityOn (gibbsReference hn label) {x | InHalfArray x}
        (gibbsDensity hn D.a D.b D.eigenfunction rate)) ≤
      ENNReal.ofReal (4*(C:ℝ)*B*δ) *
        (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card Rest := by
    rw [densityOn,← withDensity_indicator (measurableSet_InHalfArray n)]
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hcostm]
    simp only [Pi.mul_apply]
    simp_rw [hIdentity]
    have hb := gibbsReference_neighborCurvatureTest_le hn label i j hij hi hj box hbox wall hwall
      a b ε δ ((C:ℝ)*B) hab hε hδ (mul_nonneg C.property hB) ρ hρm
      (fun r hr y hy z hz => hρ ((z,y),r))
    have hmass := gibbsScalarReference_box_le hn label (fun k : Rest => k.val) R
    calc
      _ ≤ ENNReal.ofReal (4*((C:ℝ)*B)*δ) *
          (Measure.pi (fun k : Rest => gibbsScalarReference hn label k.val)) box := hb
      _ ≤ ENNReal.ofReal (4*((C:ℝ)*B)*δ) *
          (ENNReal.ofReal (max 1 (2*R))) ^ Fintype.card Rest := mul_le_mul' le_rfl hmass
      _ = _ := by rw [mul_assoc (4:ℝ) (C:ℝ) B]
  change (∫⁻ x, cost x ∂gibbsLaw hn D.a D.b D.eigenfunction rate M) ≤ _
  rw [gibbsLaw,Measure.lintegral_bind
    (measurable_deterministicGibbs hn D hI hcoef hzero hentrance rate hrate hr0 hrD).aemeasurable
    hcostm.aemeasurable]
  apply (lintegral_mono hInner).trans_eq
  simp only [lintegral_const,measure_univ,mul_one]
  congr 2

/-- Tonelli turns a uniform fixed-time nonnegative expectation estimate into
an occupation estimate on the literal real-time prefix. -/
theorem lintegral_timeOccupation_le_of_marginal_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
    (F : ℝ × Ω → ℝ≥0∞) (hF : Measurable F) (T : ℝ≥0) (A : ℝ≥0∞)
    (hbound : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), (∫⁻ ω, F (r,ω) ∂P) ≤ A) :
    (∫⁻ ω, (∫⁻ r in Ioc (0 : ℝ) (T : ℝ), F (r,ω)) ∂P) ≤ A*ENNReal.ofReal (T : ℝ) := by
  rw [lintegral_lintegral_swap (f := fun ω r => F (r,ω)) (hF.comp measurable_swap).aemeasurable]
  apply (lintegral_mono_ae hbound).trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]

end MatrixBMDrift
