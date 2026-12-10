module
public import MatrixBMDrift.Section4LocalTimeArrayTanakaFormula

/-! Continuous right/left local-time processes of the literal source gaps,
characterized jointly by normalized occupation and the original-basis Tanaka
identity with literal side-indicator stochastic and finite-variation integrals. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace MatrixBMDrift

/-- An all-time pathwise noise equality preserves the literal clipped
predictable-L² and localization characterization. Exceptional-path extensions
therefore never replace the physical stochastic integrand in this specification. -/
theorem oneSidedLocalItoSpec_congr_noise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Time → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration Time mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (positive : Bool) (Z H H' I : Time → Ω → ℝ)
    (hEq : ∀ᵐ ω ∂P, ∀ t, H t ω=H' t ω)
    (hI : OneSidedLocalItoSpec hB ℱ hBa hind positive Z H I) :
    OneSidedLocalItoSpec hB ℱ hBa hind positive Z H' I := by
  obtain ⟨hIa,hIc,J,hJ,hLoc⟩ := hI
  refine ⟨hIa,hIc,J,?_,?_⟩
  · intro n
    refine ⟨(hJ n).1,(hJ n).2.1,(hJ n).2.2.1,(hJ n).2.2.2.1,?_⟩
    intro T
    obtain ⟨G,hG,hGI⟩ := (hJ n).2.2.2.2 T
    refine ⟨G,hG.trans ?_,hGI⟩
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hEq]
      with p hp
    by_cases hw : p ∈ itoTimeWindow T
    · simp only [horizonIntegrand,indicator_of_mem hw,oneSidedNoise,hp]
    · simp only [horizonIntegrand,indicator_of_notMem hw]
  · filter_upwards [hEq,hLoc] with ω he hl T n hb t ht
    apply hl T n _ t ht
    intro s hs
    rw [he]
    exact hb s hs

/-- Continuity, increase, zero start, and no increase off contact. -/
def SourceLocalTimeRegular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z ℓ : Time → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Continuous (fun t => ℓ t ω) ∧ Monotone (fun t => ℓ t ω) ∧ ℓ 0 ω=0 ∧
    ∀ s t : Time, s ≤ t → (∀ r ∈ Icc s t, Z r ω≠0) → ℓ t ω=ℓ s ω

/-- The right (`positive=true`) or left (`positive=false`) local time of a
literal source gap. Besides the normalized occupation limit, the definition
requires its continuous monotone contact process and the all-time Tanaka
formula with genuine literal-indicator Itô classes on the original basis. -/
def IsSourceGapLocalTime
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (positive : Bool) (i j : Particle n) (ℓ : Time → Ω → ℝ) : Prop :=
  SourceLocalTimeRegular P (arraySourceGap X i j) ℓ ∧
    (if positive then HasRightSmoothOccupationLimit P (arraySourceGap X i j)
      (fun t ω => 2*a (X t ω i.1 i.2)+2*a (X t ω j.1 j.2)) ℓ
    else HasLeftSmoothOccupationLimit P (arraySourceGap X i j)
      (fun t ω => 2*a (X t ω i.1 i.2)+2*a (X t ω j.1 j.2)) ℓ) ∧
    (∀ p : Particle n, OneSidedLocalItoSpec (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
      (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p) positive
      (arraySourceGap X i j) (fun t ω => Real.sqrt (2*a (X t ω p.1 p.2)))
      (arrayTanakaIto hRef ha p)) ∧
    ∀ᵐ ω ∂P, ∀ T : Time,
      arraySourceGap X i j T ω-arraySourceGap X i j 0 ω=
        arraySourceSideIntegral hRef ha positive i j T ω+
          (if positive then (1/2:ℝ)*ℓ T ω else -(1/2:ℝ)*ℓ T ω)

/-- Any two continuous source-gap local times in this normalized convention
are indistinguishable, not merely equal at each fixed observation time. -/
theorem isSourceGapLocalTime_unique
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (ha : ContinuousOn a (Ioi 0))
    (positive : Bool) (i j : Particle n) (ℓ ℓ' : Time → Ω → ℝ)
    (hℓ : IsSourceGapLocalTime hRef ha positive i j ℓ)
    (hℓ' : IsSourceGapLocalTime hRef ha positive i j ℓ') :
    ∀ᵐ ω ∂P, ∀ t, ℓ t ω=ℓ' t ω := by
  have heq (T : Time) : ℓ T =ᵐ[P] ℓ' T := by
    cases positive
    · exact rightSmoothOccupationLimit_ae_unique
        ((hasLeftSmoothOccupationLimit_iff_neg_right P _ _ _).mp hℓ.2.1)
        ((hasLeftSmoothOccupationLimit_iff_neg_right P _ _ _).mp hℓ'.2.1) T
    · exact rightSmoothOccupationLimit_ae_unique hℓ.2.1 hℓ'.2.1 T
  exact continuous_process_indistinguishable ℓ ℓ' (hℓ.1.mono fun _ h => h.1)
    (hℓ'.1.mono fun _ h => h.1) heq

lemma IsReflectedHalfArray.lower_sourceLocalTime_regular
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n)
    (hNeighbor : lowerNeighbor i=some (j.1.val,j.2.val)) :
    SourceLocalTimeRegular P (arraySourceGap X i j) (fun t ω => 2*L t ω i.1 i.2) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  refine ⟨continuous_const.mul (hp.2.2 i).1.2.1,?_,by simp [(hp.2.2 i).1.1],?_⟩
  · exact fun s t hst => mul_le_mul_of_nonneg_left ((hp.2.2 i).1.2.2.1 hst) (by norm_num)
  · intro s t hst hNo
    have hh := (hp.2.2 i).1.2.2.2.2 (fun r => arrayAt (X r ω) j.1.val j.2.val)
      (by simp [hNeighbor]) s t hst (fun r hr => by
        simpa only [arraySourceGap,arrayAt_particle,sub_ne_zero] using hNo r hr)
    exact congrArg (fun z : ℝ => 2*z) hh

lemma IsReflectedHalfArray.upper_sourceLocalTime_regular
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X W L U : Time → Ω → HalfArray n} {a : ℝ → ℝ} {b : Level n → ℝ → ℝ}
    (hRef : IsReflectedHalfArray P X W L U a b) (i j : Particle n)
    (hNeighbor : upperNeighbor i=some (j.1.val,j.2.val)) :
    SourceLocalTimeRegular P (arraySourceGap X i j) (fun t ω => 2*U t ω i.1 i.2) := by
  filter_upwards [hRef.2.2.2.2.2.2.2.1] with ω hp
  refine ⟨continuous_const.mul (hp.2.2 i).2.2.1,?_,by simp [(hp.2.2 i).2.1],?_⟩
  · exact fun s t hst => mul_le_mul_of_nonneg_left ((hp.2.2 i).2.2.2.1 hst) (by norm_num)
  · intro s t hst hNo
    have hh := (hp.2.2 i).2.2.2.2.2 (fun r => arrayAt (X r ω) j.1.val j.2.val)
      (by simp [hNeighbor]) s t hst (fun r hr => by
        simpa only [arraySourceGap,arrayAt_particle,sub_ne_zero] using hNo r hr)
    exact congrArg (fun z : ℝ => 2*z) hh

/-- The actual supplied lower push is half the unique continuous right
local time of the literal source gap, with a genuine all-time Tanaka formula. -/
theorem IsReflectedHalfArray.gibbs_lower_sourceGap_localTime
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
    IsSourceGapLocalTime hRef ha true i j (fun t ω => 2*L t ω i.1 i.2) := by
  dsimp only
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hSign := hRef.lower_sourceGap_nonneg i j hNeighbor
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (lowerNeighbor_below_top hn i j hNeighbor))
  refine ⟨hRef.lower_sourceLocalTime_regular i j hNeighbor,?_,?_,?_⟩
  · change HasRightSmoothOccupationLimit P (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2) _ _
    exact hRef.gibbs_lower_rightSmoothOccupationLimit hn D hI hcoef hzero hentrance
        rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  · intro p
    have hSpec := continuousLocalIto_oneSided_spec (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
      (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p) true
      (arraySourceGap X i j) (arrayTanakaNoise D.a X p) (hRef.arrayTanakaNoise_adapted ha p)
      (hRef.arrayTanakaNoise_continuous ha p) (hRef.arraySourceGap_measurable i j)
      (hRef.arraySourceGap_continuous i j) hAvoid
      (by simpa only [ite_true] using hSign)
    exact oneSidedLocalItoSpec_congr_noise (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
      (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p) true
      (arraySourceGap X i j) (arrayTanakaNoise D.a X p) _ (arrayTanakaIto hRef ha p)
      (hRef.arrayTanakaNoise_eq_physical.mono fun ω h t => h p t) hSpec
  · have hTanaka := hRef.gibbs_lower_sourceGap_tanaka hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
    simpa only [ite_true] using hTanaka

/-- The actual supplied upper push is half the unique continuous left
local time of the literal source gap, with a genuine all-time Tanaka formula. -/
theorem IsReflectedHalfArray.gibbs_upper_sourceGap_localTime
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
    IsSourceGapLocalTime hRef ha false i j (fun t ω => 2*U t ω i.1 i.2) := by
  dsimp only
  obtain ⟨ha,hb,ha0⟩ := hcoef.localTimeArray_coefficients_of_rates hI rate hr0 hrD
  have hSign := hRef.upper_sourceGap_nonpos i j hNeighbor
  have hAvoid := hRef.gibbs_sourceGap_avoid hn D hI hcoef hzero hentrance rate hrate hr0 hrD
    hYW dualP hdual P X W L U M hM hLaw i j hij (Or.inr (upperNeighbor_below_top hn i j hNeighbor))
  refine ⟨hRef.upper_sourceLocalTime_regular i j hNeighbor,?_,?_,?_⟩
  · change HasLeftSmoothOccupationLimit P (fun t ω => X t ω i.1 i.2-X t ω j.1 j.2) _ _
    exact hRef.gibbs_upper_sourceGap_leftSmoothOccupationLimit hn D hI hcoef hzero hentrance
        rate hrate hr0 hrD hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
  · intro p
    have hSpec := continuousLocalIto_oneSided_spec (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
      (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p) false
      (arraySourceGap X i j) (arrayTanakaNoise D.a X p) (hRef.arrayTanakaNoise_adapted ha p)
      (hRef.arrayTanakaNoise_continuous ha p) (hRef.arraySourceGap_measurable i j)
      (hRef.arraySourceGap_continuous i j) hAvoid
      (by simpa only [Bool.false_eq_true,ite_false] using hSign)
    exact oneSidedLocalItoSpec_congr_noise (hRef.2.2.2.1 p) (arrayTanakaFiltration hRef)
      (hRef.arrayTanakaDriver_adapted p) (hRef.arrayTanakaDriver_independent p) false
      (arraySourceGap X i j) (arrayTanakaNoise D.a X p) _ (arrayTanakaIto hRef ha p)
      (hRef.arrayTanakaNoise_eq_physical.mono fun ω h t => h p t) hSpec
  · have hTanaka := hRef.gibbs_upper_sourceGap_tanaka hn D hI hcoef hzero hentrance rate hrate hr0 hrD
      hYW dualP hdual P X W L U M hM hLaw i j hij hNeighbor
    simpa only [Bool.false_eq_true,ite_false,sub_eq_add_neg,neg_mul] using hTanaka

end MatrixBMDrift
