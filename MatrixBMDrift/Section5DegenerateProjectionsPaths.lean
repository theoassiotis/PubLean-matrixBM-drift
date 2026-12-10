module

public import MatrixBMDrift.Section5DegenerateProjectionsReference
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalUnequalLaw

/-! Arbitrary upper initial distributions for the unperturbed unequal-width law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev DegenerateUnequalBundle (n : ℕ) := C(Time,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))
abbrev DegenerateUnequalLowerPath (n : ℕ) := C(Time,Row (n+1))

def degenerateUnequalUpperLabel {n : ℕ} (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (f : DegenerateUnequalBundle n) := observationIn x₀ Prod.fst (f 0).1

def degenerateUnequalPairObservation {n : ℕ} (z₀ : DegenerateUnequalPair n)
    (t : Time) (f : DegenerateUnequalBundle n) := observationIn z₀ id (f t).1

/-- The exact pin's arbitrary-upper-start theorem applies with every
coefficient, endpoint, spectral and normalization premise proved for the general family. -/
theorem degenerateUnequal_canonical_randomUpper_markovFDD
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateUnequalBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (DegenerateUnequalLowerPath n)) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f)
      (degenerateUnequalUpperLabel x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateUnequalBundle n => (degenerateUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily (interiorStrictChamber (Ioi 0) (n+1)))
    (J : MarkovTransitionFamily (DegenerateUnequalPair n))
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = degenerateDualDoobKernel R n (t-s))
    (hJointK : ∀ s t, J.kernel s t = degenerateUnequalPairKernel R hE n (t-s))
    (hLowerFDD : ∀ᵐ x ∂μ.map (degenerateUnequalUpperLabel x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((degenerateUnequalLink a b n x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (degenerateUnequalPairObservation z₀)
      (degenerateUnequalLink a b n ∘ₘ μ.map (degenerateUnequalUpperLabel x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  obtain ⟨ρ,Lb,_,_,hρ,hb,hNoise⟩ := hYW.pinnedCompatibility
  obtain ⟨ρd,Ly,_,_,hρd,hyb,hNoiseD⟩ := hYWD.pinnedCompatibility
  have hbnd := hE.interlacing_nonregular_bounds R
  have hNorm : ∀ x', 0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
      (degenerateDualWeight a b n ∘ liveYProjection) x' ∧
      kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
        (degenerateDualWeight a b n ∘ liveYProjection) x' < ∞ := by
    rw [degenerate_unequal_normalizer R]
    exact degeneratePrimalWeight_pos_finite R hE (n+1)
  have hLowerK' : ∀ s t, s ≤ t → M.kernel s t =
      actualFellerKMDoobKernel (degenerateDualFamily R) R.dual
        constructedScalarFiltration_null_initial (by norm_num)
        (one_div_pos.mpr (mul_pos (R.positive 1 (by norm_num)) (show (0 : ℝ) < 1 from (by norm_num))))
        (t-s) (fellerDoobEigenvalue 0 (t-s)) (degenerateDualWeight a b n) := by
    intro s t hst
    simpa only [fellerDoobEigenvalue_zero_rate, degenerateDualDoobKernel] using hLowerK s t hst
  unfold degenerateUnequalUpperLabel at hLowerFDD
  have hOut := canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    (degeneratePrimalFamily R) (degenerateDualFamily R) R
    constructedScalarFiltration_null_initial (by norm_num) (by norm_num) 0
    (degenerateDualWeight a b n) (by norm_num) hbnd.1 hbnd.2.1
    Lb Ly 2 hb hyb hρ (fun s hs r hr _ => hNoise s hs r hr)
    (measurable_degenerateDualWeight a b n) (degenerateDualWeight_pos_finite R hE n)
    (degenerate_unequal_lower_eigen R hE n) hNorm
    μ hSDER x₀ y₀ z₀ hInitial hY hInc κ hPath hFresh hIndependent M J hLowerK'
    (by simpa only [degenerateUnequalPairKernel, actualUnequalFellerYDoobKernel, fellerDoobEigenvalue_zero_rate] using hJointK)
    (by simpa only [← degenerateUnequalLink_eq_actual a b n, degenerateUnequalUpperLabel] using hLowerFDD)
  unfold degenerateUnequalUpperLabel degenerateUnequalPairObservation
  simpa only [← degenerateUnequalLink_eq_actual a b n] using hOut


/-- The actual lower path conditioned on the upper initial row has the
proved lower Doob transitions. The remaining reverse Gibbs premise says
that the upper initial label depends on the lower path through time zero. -/
theorem degenerateUnequal_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → DegenerateUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hMarkov : HasMarkovLaw (P.map path) (fun t f => observationIn y₀ id (f t))
      (degenerateDualSemigroup R hE n))
    (reverse : Kernel (interiorStrictChamber (Ioi 0) (n+1))
      (interiorStrictChamber (Ioi 0) (n+2))) [IsSFiniteKernel reverse]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((degenerateUnequalLink a b n).map liveYProjection) P)
    (hReverse : HasCondDistrib label path
      (reverse.comap (fun f : DegenerateUnequalLowerPath n => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
            (ContinuousMap.measurable_eval 0))) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (DegenerateUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((degenerateUnequalLink a b n x).map liveYProjection)
        (degenerateDualSemigroup R hE n).transitionFamily := by
  have hNorm : ∀ x', 0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
      (degenerateDualWeight a b n ∘ liveYProjection) x' ∧
      kernelNormalizer (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed (Ioi 0) a b 1 1))
        (degenerateDualWeight a b n ∘ liveYProjection) x' < ∞ := by
    rw [degenerate_unequal_normalizer R]
    exact degeneratePrimalWeight_pos_finite R hE (n+1)
  have hM : HasNaturalMarkovProperty (P.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval t)).stronglyMeasurable)
      (degenerateDualSemigroup R hE n).transitionFamily := by
    intro s t hst f hf C hBound
    exact hMarkov.condExp_bounded f hf C hBound hst
  have he := normalizedUnequal_lowerPath_markovFDD_of_gibbs (k := 1)
    R (by norm_num) (degenerateDualWeight a b n)
    P path hPath label y₀ (degenerateDualSemigroup R hE n).transitionFamily
    (measurable_degenerateDualWeight a b n) hNorm hM reverse
    (by simpa only [← degenerateUnequalLink_eq_actual a b n] using hLink) hReverse
  simpa only [← degenerateUnequalLink_eq_actual a b n] using he


/-- The supplied autonomous lower law and its actual initial Gibbs link
produce the conditional continuous lower-path kernel needed by the
arbitrary-upper-start canonical theorem. No reverse path law is assumed. -/
theorem degenerateUnequal_lowerPath_markovFDD_of_autonomous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {a b : ℝ → ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioi 0)) (hE : EntranceZeroNaturalInfinity a b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → DegenerateUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2)) (hLabel : Measurable label)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hPhysical : ∀ᵐ ω ∂P, ∀ t, path ω t ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hAut : HasMarkovLawIn P (fun t ω => observationIn y₀ id (path ω t))
      (degenerateDualSemigroup R hE n)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (path ω t)) s ⊔
        MeasurableSpace.comap label inferInstance))
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((degenerateUnequalLink a b n).map liveYProjection) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (DegenerateUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((degenerateUnequalLink a b n x).map liveYProjection)
        (degenerateDualSemigroup R hE n).transitionFamily := by
  let : Nonempty (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) := ⟨x₀⟩
  let : StandardBorelSpace (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) :=
    (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet.standardBorel
  let obs : Time → DegenerateUnequalLowerPath n → interiorStrictChamber (Ioi 0) (n+1) :=
    fun t f => observationIn y₀ id (f t)
  have hObs (t : Time) : Measurable (obs t) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet
      y₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  let init : Ω → interiorStrictChamber (Ioi 0) (n+1) := fun ω => obs 0 (path ω)
  have hInit : Measurable init := (hObs 0).comp hPath
  let reverse := condDistrib label init P
  let : IsMarkovKernel reverse := inferInstance
  have hInitialReverse : HasCondDistrib label init reverse P :=
    ⟨(hInit.prodMk hLabel).aemeasurable,
      (compProd_map_condDistrib hInit.aemeasurable hLabel.aemeasurable).symm⟩
  have hRead : ∀ᵐ ω ∂P, ∀ t, (obs t (path ω)).val = path ω t := by
    filter_upwards [hPhysical] with ω hh t
    exact observationIn_coe_of_mem y₀ id _ (hh t)
  have hReverse := HasMarkovLawIn.hasCondDistrib_initial_label_given_path
    P path hPath label hLabel obs hObs Subtype.val measurable_subtype_coe hRead
    (degenerateDualSemigroup R hE n) hAut reverse hInitialReverse
  have hM : HasMarkovLaw (P.map path) obs (degenerateDualSemigroup R hE n) :=
    hasMarkovLaw_map_observation path hPath obs hObs (hAut.mono fun _ => le_sup_left)
  exact degenerateUnequal_lowerPath_markovFDD_of_gibbs R hE P path hPath label y₀ hM
    reverse hLink hReverse

/-- Arbitrary upper starts require no conditional-path or joint-family
premises once the actual canonical SDER, lower autonomy and Gibbs initial
readout are supplied. The pinned reference and disintegration do the rest. -/
theorem degenerateUnequal_canonical_randomUpper_of_autonomous
    {n : ℕ} {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioi 0))
    (hE : EntranceZeroNaturalInfinity a b)
    (hYW : YamadaWatanabe a b) (hYWD : YamadaWatanabe a (fun z => deriv a z-b z))
    (μ : Measure (DegenerateUnequalBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ a b (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : DegenerateUnequalPair n)
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : DegenerateUnequalBundle n => (degenerateUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (degenerateDualSemigroup R hE n)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (degenerateUnequalUpperLabel x₀) inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (degenerateUnequalUpperLabel x₀)
      ((degenerateUnequalLink a b n).map liveYProjection) μ) :
    HasMarkovFiniteDimensionalLaws μ (degenerateUnequalPairObservation z₀)
      (degenerateUnequalLink a b n ∘ₘ μ.map (degenerateUnequalUpperLabel x₀))
      (degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  have hPath : Measurable (fun f : DegenerateUnequalBundle n => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := Time)).measurable
  have hLabel : Measurable (degenerateUnequalUpperLabel x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  obtain ⟨κ,hκ,hCond,hFDD⟩ := degenerateUnequal_lowerPath_markovFDD_of_autonomous R hE
    μ _ hPath (degenerateUnequalUpperLabel x₀) hLabel x₀ y₀ hY hAut hLink
  let : IsMarkovKernel κ := hκ
  exact degenerateUnequal_canonical_randomUpper_markovFDD R hE hYW hYWD μ hSDER x₀ y₀ z₀
    hInitial hY hInc κ hCond hFresh hIndependent
    (degenerateDualSemigroup R hE n).transitionFamily
    (degenerateUnequalPairTransitionFamily R hE hYW hYWD x₀)
    (fun _ _ _ => rfl) (degenerateUnequalPairTransitionFamily_kernel R hE hYW hYWD x₀) hFDD


end MatrixBMDrift
