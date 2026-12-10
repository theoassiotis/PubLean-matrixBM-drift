module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaOccupationUniform

/-! Conventional positive/negative-part Tanaka formulas and existence/uniqueness
of the continuous one-sided local times in source equations (38)/(39). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- The bounded classes in `OneSidedLocalItoSpec` are exactly amplitude clips
of the literal indicator integrand, not a distinct approximation scheme. -/
lemma realAmplitudeClip_oneSidedNoise {Ω : Type*} (n : ℕ) (positive : Bool)
    (Z H : Time → Ω → ℝ) (t : Time) (ω : Ω) :
    realAmplitudeClip n (oneSidedNoise positive Z H t ω)=
      oneSidedNoise positive Z (fun t ω => realAmplitudeClip n (H t ω)) t ω := by
  have hz : realAmplitudeClip n (0:ℝ)=0 := realAmplitudeClip_eq_of_bound n 0 (by simp)
  cases positive <;> simp only [oneSidedNoise,Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> first | rfl | exact hz

/-- The conventional positive-part right Tanaka formula, on one event for every time,
for the literal source gap and original-basis indicator integrals. -/
theorem IsReflectedHalfArray.gibbs_lower_positivePart_tanaka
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
      max (arraySourceGap X i j T ω) 0-max (arraySourceGap X i j 0 ω) 0=
        arraySourceSideIntegral hRef ha true i j T ω+(1/2:ℝ)*(2*L T ω i.1 i.2) := by
  dsimp only
  have hTanaka := hRef.gibbs_lower_sourceGap_tanaka hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  filter_upwards [hTanaka,hRef.lower_sourceGap_nonneg i j hNeighbor] with ω ht hs T
  rw [max_eq_left (hs T),max_eq_left (hs 0)]
  exact ht T

/-- Existence of the actual continuous right source-gap local time, the exact
paper normalization of the supplied push, and uniqueness up to indistinguishability. -/
theorem IsReflectedHalfArray.gibbs_lower_exists_unique_sourceLocalTime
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
    ∃ ℓ : Time → Ω → ℝ,
      IsSourceGapLocalTime hRef ha true i j ℓ ∧
      (∀ᵐ ω ∂P, ∀ t, L t ω i.1 i.2=(1/2:ℝ)*ℓ t ω) ∧
      ∀ ℓ' : Time → Ω → ℝ, IsSourceGapLocalTime hRef ha true i j ℓ' →
        ∀ᵐ ω ∂P, ∀ t, ℓ' t ω=ℓ t ω := by
  dsimp only
  have hLT := hRef.gibbs_lower_sourceGap_localTime hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  refine ⟨(fun t ω => 2*L t ω i.1 i.2),hLT,ae_of_all _ (fun ω t => by ring),?_⟩
  intro ℓ' hℓ'
  exact isSourceGapLocalTime_unique hRef _ true i j ℓ' _ hℓ' hLT

/-- The conventional negative-part left Tanaka formula, on one event for every time,
for the literal source gap and original-basis indicator integrals. -/
theorem IsReflectedHalfArray.gibbs_upper_negativePart_tanaka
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
      max (-arraySourceGap X i j T ω) 0-max (-arraySourceGap X i j 0 ω) 0=
        -arraySourceSideIntegral hRef ha false i j T ω+(1/2:ℝ)*(2*U T ω i.1 i.2) := by
  dsimp only
  have hTanaka := hRef.gibbs_upper_sourceGap_tanaka hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  filter_upwards [hTanaka,hRef.upper_sourceGap_nonpos i j hNeighbor] with ω ht hs T
  rw [max_eq_left (neg_nonneg.mpr (hs T)),max_eq_left (neg_nonneg.mpr (hs 0))]
  have hh := ht T
  linarith only [hh]

/-- Existence of the actual continuous left source-gap local time, the exact
paper normalization of the supplied push, and uniqueness up to indistinguishability. -/
theorem IsReflectedHalfArray.gibbs_upper_exists_unique_sourceLocalTime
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
    ∃ ℓ : Time → Ω → ℝ,
      IsSourceGapLocalTime hRef ha false i j ℓ ∧
      (∀ᵐ ω ∂P, ∀ t, U t ω i.1 i.2=(1/2:ℝ)*ℓ t ω) ∧
      ∀ ℓ' : Time → Ω → ℝ, IsSourceGapLocalTime hRef ha false i j ℓ' →
        ∀ᵐ ω ∂P, ∀ t, ℓ' t ω=ℓ t ω := by
  dsimp only
  have hLT := hRef.gibbs_upper_sourceGap_localTime hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  refine ⟨(fun t ω => 2*U t ω i.1 i.2),hLT,ae_of_all _ (fun ω t => by ring),?_⟩
  intro ℓ' hℓ'
  exact isSourceGapLocalTime_unique hRef _ false i j ℓ' _ hℓ' hLT

end MatrixBMDrift
