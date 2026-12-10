module

public import MatrixBMDrift.Section4LocalTimeCurvaturePrimitive
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationMeasure

/-! Actual curvature primitives and their contact-null transfer. These are
intermediate statements: the cumulative own-push limit and the neighboring
strip expectation bound must still be supplied by the array induction. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Reflection LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic.LinearTraceOccupation

namespace MatrixBMDrift

/-- Actual half-curvature occupation, replaced by zero only on paths that
fail continuity or nonnegativity of the bracket density. -/
def actualCurvaturePrimitive {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (ω : Ω) : StieltjesFunction ℝ≥0 := by
  classical
  exact if h : Continuous (fun t => Z t ω) ∧ Continuous (fun t => Q t ω) ∧ ∀ t, 0 ≤ Q t ω then
    timeDensityPrimitive (fun t => (1/2:ℝ)*softAbsoluteCurvature ε (Z t ω)*Q t ω)
      ((continuous_const.mul ((continuous_curvature ε hε).comp h.1)).mul h.2.1)
      (fun t => mul_nonneg (mul_nonneg (by norm_num) (softAbsoluteCurvature_nonneg _ _)) (h.2.2 t))
  else 0

theorem actualCurvaturePrimitive_continuous {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (ω : Ω) : Continuous (actualCurvaturePrimitive Z Q ε hε ω) := by
  unfold actualCurvaturePrimitive
  split_ifs
  · exact continuous_timeDensityPrimitive _ _ _
  · exact continuous_const

theorem actualCurvaturePrimitive_integral {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (ω : Ω)
    (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hQpos : ∀ t, 0 ≤ Q t ω) (g : ℝ≥0 → ℝ) (hg : Continuous g) (T : ℝ≥0) :
    (∫ t in Icc 0 T, g t ∂(actualCurvaturePrimitive Z Q ε hε ω).measure) =
      (1/2:ℝ)*∫ r in Ioc (0 : ℝ) (T : ℝ),
        softAbsoluteCurvature ε (Z r.toNNReal ω)*Q r.toNNReal ω*g r.toNNReal := by
  rw [actualCurvaturePrimitive,dite_eq_left ⟨hZ,hQ,hQpos⟩,
    integral_timeDensityPrimitive _ _ _ g hg T]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

theorem actualCurvaturePrimitive_apply {Ω : Type*} (Z Q : ℝ≥0 → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (ω : Ω)
    (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hQpos : ∀ t, 0 ≤ Q t ω) (T : ℝ≥0) :
    actualCurvaturePrimitive Z Q ε hε ω T =
      (1/2:ℝ)*curvatureIntegral Z Q (fun _ => T) ε ω := by
  rw [actualCurvaturePrimitive,dite_eq_left ⟨hZ,hQ,hQpos⟩,timeDensityPrimitive_apply]
  simp only [curvatureIntegral,← integral_const_mul,mul_assoc]

theorem actualCurvaturePrimitive_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q : ℝ≥0 → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hZm : ∀ t, AEStronglyMeasurable (Z t) P) (hQm : ∀ t, AEStronglyMeasurable (Q t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω => actualCurvaturePrimitive Z Q ε hε ω T) P := by
  have hm := timeIntegral_aestronglyMeasurable
    (fun t ω => softAbsoluteCurvature ε (Z t ω)*Q t ω)
    (fun t => ((continuous_curvature ε hε).comp_aestronglyMeasurable (hZm t)).mul (hQm t))
    (by filter_upwards [hZc,hQc] with ω hz hq; exact ((continuous_curvature ε hε).comp hz).mul hq) T
  apply (hm.const_mul (1/2:ℝ)).congr
  filter_upwards [hZc,hQc,hQpos] with ω hz hq hp
  exact (actualCurvaturePrimitive_apply Z Q ε hε ω hz hq hp T).symm

/-- A literal weighted-curvature bound and an actual own-push curvature
limit imply that this push avoids the selected neighboring zero gap. All
measurability premises of the abstract Stieltjes transfer are discharged. -/
theorem ae_neighbor_contact_null_of_actual_curvature
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z Q G : ℝ≥0 → Ω → ℝ) (K : Ω → StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (hZm : ∀ t, AEStronglyMeasurable (Z t) P) (hQm : ∀ t, AEStronglyMeasurable (Q t) P)
    (hGm : ∀ t, AEStronglyMeasurable (G t) P)
    (hKm : ∀ t, AEStronglyMeasurable (fun ω => K ω t) P)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (K ω))
    (hQpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hcurv : ∀ t, TendstoInMeasure P
      (fun (n : ℕ) ω => (1/2:ℝ)*curvatureIntegral Z Q (fun _ => t) (1/(n+1:ℝ)) ω) atTop
      (fun ω => K ω t))
    (L : ℕ → ℝ≥0 → Ω → ℝ)
    (hLm : ∀ d t, AEStronglyMeasurable (L d t) P)
    (hLc : ∀ d, ∀ᵐ ω ∂P, Continuous (fun t => L d t ω))
    (hLpos : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ L d t ω)
    (hLone : ∀ d, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, G t ω=0 → 1 ≤ L d t ω)
    (C : ℕ → ℝ≥0∞) (hC : Tendsto C atTop (𝓝 0))
    (hbound : ∀ d (n : ℕ), (∫⁻ ω, ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0 : ℝ) (T : ℝ),
      softAbsoluteCurvature (1/(n+1:ℝ)) (Z r.toNNReal ω)*Q r.toNNReal ω*L d r.toNNReal ω) ∂P) ≤ C d) :
    ∀ᵐ ω ∂P, ((K ω).measure.restrict (Icc 0 T)) {t | G t ω=0} = 0 := by
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let k (n : ℕ) := actualCurvaturePrimitive Z Q (ε n) (hε n)
  have hkm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (fun ω => k n ω t) P :=
    actualCurvaturePrimitive_aestronglyMeasurable P Z Q (ε n) (hε n) hZm hQm hZc hQc hQpos t
  have hkc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (k n ω) :=
    ae_of_all _ fun ω => actualCurvaturePrimitive_continuous Z Q (ε n) (hε n) ω
  have hlimit (t : ℝ≥0) : TendstoInMeasure P (fun n ω => k n ω t) atTop (fun ω => K ω t) := by
    apply (hcurv t).congr_left
    intro n
    filter_upwards [hZc,hQc,hQpos] with ω hz hq hp
    exact (actualCurvaturePrimitive_apply Z Q (ε n) (hε n) ω hz hq hp t).symm
  have hA : ∀ᵐ ω ∂P, MeasurableSet {t | G t ω=0} :=
    hGc.mono fun ω hg => measurableSet_eq_fun hg.measurable measurable_const
  apply ae_stieltjes_contact_null_of_curvature_bounds P k K T
    (fun ω => {t | G t ω=0}) hA
    (stieltjes_zero_face_mass_aemeasurable P K G T hKm hGm hKc hGc)
    (fun d ω t => L d t ω) (fun d => (hLc d).mono fun ω h => h.continuousOn)
    hLpos hLone (fun n i => hlimit _) (hlimit T)
    (fun d n => stieltjesIntegral_aestronglyMeasurable P (k n)
      (fun ω t => L d t ω) T (hkm n) (hLm d) (hkc n)
      ((hLc d).mono fun ω h => h.continuousOn)) C hC
  intro d n
  calc
    _ = ∫⁻ ω, ENNReal.ofReal ((1/2:ℝ)*∫ r in Ioc (0 : ℝ) (T : ℝ),
        softAbsoluteCurvature (1/(n+1:ℝ)) (Z r.toNNReal ω)*Q r.toNNReal ω*L d r.toNNReal ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hZc,hQc,hQpos,hLc d] with ω hz hq hp hl
      congr 1
      exact actualCurvaturePrimitive_integral Z Q (ε n) (hε n) ω hz hq hp
        (fun t => L d t ω) hl T
    _ ≤ C d := hbound d n

end MatrixBMDrift
