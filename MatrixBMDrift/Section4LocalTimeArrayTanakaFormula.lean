module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaGap

/-! Tanaka identities for the literal original physical gaps. The side
integral below uses literal indicator drift and Stieltjes terms and the
unique original-basis indicator Itô integrals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The literal one-sided integral of the source gap. The two stochastic
terms are original-basis canonical integrals; the local-time theorems prove
their unique literal side-indicator characterization in `OneSidedLocalItoSpec`. -/
def arraySourceSideIntegral
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (positive : Bool) (i j : Particle n) (T : Time) (ω : Ω) : ℝ :=
  arrayTanakaIto hRef ha i T ω-arrayTanakaIto hRef ha j T ω +
    (∫ r in Ioc (0:ℝ) (T:ℝ), sideIndicator positive (arraySourceGap X i j r.toNNReal ω)*
      b i.1 (X r.toNNReal ω i.1 i.2)) -
    (∫ r in Ioc (0:ℝ) (T:ℝ), sideIndicator positive (arraySourceGap X i j r.toNNReal ω)*
      b j.1 (X r.toNNReal ω j.1 j.2)) +
    arraySidePushIntegral positive X L i j i T ω-arraySidePushIntegral positive X U i j i T ω-
    arraySidePushIntegral positive X L i j j T ω+arraySidePushIntegral positive X U i j j T ω

/-- General source-gap Tanaka decomposition once the contact finite
variation has been identified. This derives an actual pathwise formula from
the original canonical scalar SDEs and literal side/contact complements. -/
theorem IsReflectedHalfArray.sourceGap_tanaka_of_contact
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (hb : ∀ k, ContinuousOn (b k) (Ioi 0)) (positive : Bool) (i j : Particle n)
    (hSign : ∀ᵐ ω ∂P, ∀ t, if positive then 0 ≤ arraySourceGap X i j t ω else arraySourceGap X i j t ω ≤ 0)
    (hAvoid : ∀ t > 0, ∀ᵐ ω ∂P, arraySourceGap X i j t ω≠0)
    (V : Time → Ω → ℝ)
    (hContact : ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X L i j i T ω-arrayContactPushIntegral X U i j i T ω-
      arrayContactPushIntegral X L i j j T ω+arrayContactPushIntegral X U i j j T ω=V T ω) :
    ∀ᵐ ω ∂P, ∀ T : Time,
      arraySourceGap X i j T ω-arraySourceGap X i j 0 ω=
        arraySourceSideIntegral hRef ha positive i j T ω+V T ω := by
  have hOcc := ae_zero_occupation_of_fixedTime_avoidance (arraySourceGap X i j)
    (hRef.arraySourceGap_measurable i j) (hRef.arraySourceGap_continuous i j) hAvoid
  have hPushI := hRef.arraySidePush_add_contact positive i j i hSign
  have hPushJ := hRef.arraySidePush_add_contact positive i j j hSign
  filter_upwards [hSign,hOcc,hPushI,hPushJ,hContact,
    hRef.arrayTanakaIto_equation ha hb i,hRef.arrayTanakaIto_equation ha hb j]
      with ω hs ho hpi hpj hc hei hej T
  have hd (p : Particle n) :
      (∫ r in Ioc (0:ℝ) (T:ℝ), sideIndicator positive (arraySourceGap X i j r.toNNReal ω)*
        b p.1 (X r.toNNReal ω p.1 p.2)) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), b p.1 (X r.toNNReal ω p.1 p.2) :=
    integral_side_eq_of_sign_avoid _ positive _ _ (ae_of_all _ (fun r => hs r.toNNReal))
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ho)
  dsimp only [arraySourceSideIntegral]
  rw [hd i,hd j]
  dsimp only [arraySourceGap]
  have h1 := (hpi T).1
  have h2 := (hpi T).2
  have h3 := (hpj T).1
  have h4 := (hpj T).2
  have h5 := hc T
  have h6 := hei T
  have h7 := hej T
  linarith only [h1,h2,h3,h4,h5,h6,h7]

/-- Simultaneous-time Tanaka formula for the literal lower source gap.
The right local-time correction has the paper's exact half normalization. -/
theorem IsReflectedHalfArray.gibbs_lower_sourceGap_tanaka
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
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) :
    let ha := (hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD).1
    ∀ᵐ ω ∂P, ∀ T : Time,
      arraySourceGap X i j T ω-arraySourceGap X i j 0 ω=
        arraySourceSideIntegral hRef ha true i j T ω+(1/2:ℝ)*(2*L T ω i.1 i.2) := by
  dsimp only
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hSign := hRef.lower_sourceGap_nonneg i j hNeighbor
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (lowerNeighbor_below_top hn i j hNeighbor))
  have hContact := hRef.gibbs_lower_contact_signed_push_residual_all_times hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hNeighbor
  have hSourceContact : ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X L i j i T ω-arrayContactPushIntegral X U i j i T ω-
      arrayContactPushIntegral X L i j j T ω+arrayContactPushIntegral X U i j j T ω=
      L T ω i.1 i.2 := by
    filter_upwards [hContact] with ω hc T
    have hh := hc T
    linarith only [hh]
  have hh := hRef.sourceGap_tanaka_of_contact ha hb true i j
    (by simpa only [ite_true] using hSign) hAvoid
    (fun t ω => L t ω i.1 i.2) hSourceContact
  filter_upwards [hh] with ω hh T
  have ht := hh T
  linarith only [ht]

/-- Simultaneous-time Tanaka formula for the literal upper source gap.
The left local-time correction has the paper's exact half normalization. -/
theorem IsReflectedHalfArray.gibbs_upper_sourceGap_tanaka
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
    let ha := (hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD).1
    ∀ᵐ ω ∂P, ∀ T : Time,
      arraySourceGap X i j T ω-arraySourceGap X i j 0 ω=
        arraySourceSideIntegral hRef ha false i j T ω-(1/2:ℝ)*(2*U T ω i.1 i.2) := by
  dsimp only
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hSign := hRef.upper_sourceGap_nonpos i j hNeighbor
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (upperNeighbor_below_top hn i j hNeighbor))
  have hContact := hRef.gibbs_upper_contact_signed_push_residual_all_times hn D hI hcoef hzero hentrance
    rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hNeighbor
  have hSourceContact : ∀ᵐ ω ∂P, ∀ T : Time,
      arrayContactPushIntegral X L i j i T ω-arrayContactPushIntegral X U i j i T ω-
      arrayContactPushIntegral X L i j j T ω+arrayContactPushIntegral X U i j j T ω=
      -U T ω i.1 i.2 := by
    filter_upwards [hContact] with ω hc T
    have hh := hc T
    linarith only [hh]
  have hh := hRef.sourceGap_tanaka_of_contact ha hb false i j
    (by simpa only [Bool.false_eq_true,ite_false] using hSign) hAvoid
    (fun t ω => -U t ω i.1 i.2) hSourceContact
  filter_upwards [hh] with ω hh T
  have ht := hh T
  linarith only [ht]

end MatrixBMDrift
