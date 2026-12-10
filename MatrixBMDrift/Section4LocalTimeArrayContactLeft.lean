module
public import MatrixBMDrift.Section4LocalTimeArrayContactIndicatorIto
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Literal source upper-gap orientation. Equations (38) and (39) use
particle minus upper barrier, a nonpositive gap. Its occupation convention
is left-sided; the positive inward gap in the preceding modules is its
negative and uses the right-sided convention. Both normalized occupation
processes equal twice the supplied upper push. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- Reflection of the exactly mass-one right kernel onto the negative side. -/
def leftOccupationKernel (ε z : ℝ) : ℝ := rightOccupationKernel ε (-z)

/-- The reflected kernel has mass one on the negative half-line at every
positive scale, fixing the source upper-gap left-local-time normalization. -/
theorem integral_leftOccupationKernel_Iio (ε : ℝ) (hε : 0 < ε) :
    (∫ z in Iio (0:ℝ), leftOccupationKernel ε z)=1 := by
  have hh := integral_comp_neg_Ioi (0:ℝ) (leftOccupationKernel ε)
  simp only [leftOccupationKernel,neg_neg,neg_zero] at hh
  simp only [leftOccupationKernel]
  rw [← integral_Iic_eq_integral_Iio,← hh]
  exact integral_rightOccupationKernel_Ioi ε hε

/-- Literal negative-side bracket occupation. -/
def leftSmoothOccupation {Ω : Type*} (Z Q : Time → Ω → ℝ) (T : Time) (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0:ℝ) (T:ℝ), leftOccupationKernel ε (Z r.toNNReal ω)*Q r.toNNReal ω

def HasLeftSmoothOccupationLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z Q ℓ : Time → Ω → ℝ) : Prop :=
  ∀ T : Time, TendstoInMeasure P
    (fun n : ℕ => leftSmoothOccupation Z Q T (1/(n+1:ℝ))) atTop (ℓ T)

/-- Changing the sign of the gap exchanges the one-sided convention
without changing either the bracket density or the local-time process. -/
theorem hasLeftSmoothOccupationLimit_iff_neg_right
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z Q ℓ : Time → Ω → ℝ) :
    HasLeftSmoothOccupationLimit P Z Q ℓ ↔
      HasRightSmoothOccupationLimit P (fun t ω => -Z t ω) Q ℓ := by
  rfl

/-- The literal source upper gap, particle minus upper barrier, has left-sided
normalized occupation limit `2U` on the original supplied array. This also
covers own top-row particles when the stated upper neighbor exists. -/
theorem IsReflectedHalfArray.gibbs_upper_sourceGap_leftSmoothOccupationLimit
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) :
    HasLeftSmoothOccupationLimit P
      (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2)
      (fun t ω => 2*D.a (X t ω i.1 i.2)+2*D.a (X t ω j.1 j.2))
      (fun t ω => 2*U t ω i.1 i.2) := by
  apply (hasLeftSmoothOccupationLimit_iff_neg_right P _ _ _).mpr
  simpa only [neg_sub,add_comm] using hRef.gibbs_upper_rightSmoothOccupationLimit
    hn D hI hcoef hzero hentrance rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw
    i j hij hNeighbor

/-- For the literal nonpositive source gap, the signed contact finite variation
is `-U`, while its normalized left occupation process is `2U`. The contact
noise is unchanged by orientation and has zero original-basis Itô class by
`gibbs_literal_contact_noise_Ito_eq_zero`. -/
theorem IsReflectedHalfArray.gibbs_upper_sourceGap_contact_finiteVariation_residual
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (D : DiffusionFamily) (hI : D.interval = Ioi 0) (hcoef : D.HasSmoothCoefficients)
    (hzero : D.IsAdmissibleAt 0) (hentrance : EntranceZeroNaturalInfinity D.a D.b)
    (rate : Row n) (hrate : StrictMono rate) (hr0 : ∀ i, 0 ≤ rate i)
    (hrD : ∀ i, D.IsAdmissibleAt (rate i))
    (hYW : ∀ i, let b := wideDrift D.a D.b (D.eigenfunction (rate i))
      YamadaWatanabe D.a b ∧ YamadaWatanabe D.a (fun z => deriv D.a z-b z))
    (dualP : ℝ → Time → ℝ → ℝ → ℝ)
    (hdual : ∀ i, IsKilledDualDensity D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (dualP (rate i)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X W L U : Time → Ω → HalfArray n)
    (hRef : IsReflectedHalfArray P X W L U D.a (levelDrift D.a D.b D.eigenfunction rate))
    (M : Measure (Row n)) [IsProbabilityMeasure M] (hM : M (positiveChamber n)ᶜ = 0)
    (hLaw : P.map (X 0) = gibbsLaw hn D.a D.b D.eigenfunction rate M)
    (i j : Particle n) (hij : i ≠ j)
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) (T : Time) :
    let A := fun t ω =>
      levelDrift D.a D.b D.eigenfunction rate i.1 (X t ω i.1 i.2)-
      levelDrift D.a D.b D.eigenfunction rate j.1 (X t ω j.1 j.2)
    ∀ᵐ ω ∂P,
      (∫ r in Ioc (0:ℝ) (T:ℝ), if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2
        then A r.toNNReal ω else 0) +
      (arrayContactPushIntegral X L i j i T ω - arrayContactPushIntegral X U i j i T ω -
        arrayContactPushIntegral X L i j j T ω + arrayContactPushIntegral X U i j j T ω) =
      -U T ω i.1 i.2 := by
  dsimp only
  filter_upwards [hRef.gibbs_upper_contact_finiteVariation_residual hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor T] with ω hh
  have hdr :
      (∫ r in Ioc (0:ℝ) (T:ℝ), if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then
        levelDrift D.a D.b D.eigenfunction rate i.1 (X r.toNNReal ω i.1 i.2)-
        levelDrift D.a D.b D.eigenfunction rate j.1 (X r.toNNReal ω j.1 j.2) else 0) =
      -(∫ r in Ioc (0:ℝ) (T:ℝ), if X r.toNNReal ω i.1 i.2=X r.toNNReal ω j.1 j.2 then
        levelDrift D.a D.b D.eigenfunction rate j.1 (X r.toNNReal ω j.1 j.2)-
        levelDrift D.a D.b D.eigenfunction rate i.1 (X r.toNNReal ω i.1 i.2) else 0) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun r => by dsimp only; split_ifs <;> ring)
  rw [hdr]
  linarith only [hh]

end MatrixBMDrift
