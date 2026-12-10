module

public import MatrixBMDrift.BesqSection4UnequalDensity
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalUnequalLaw

/-! Arbitrary-upper-start canonical unequal paths: the pinned disintegration
and fixed-start supplied-law proof, specialized to actual wide-BESQ data.
The actual canonical SDER and the lower conditional path law are inputs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

abbrev BesqUnequalBundle (n : ℕ) := C(Time,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))
abbrev BesqUnequalLowerPath (n : ℕ) := C(Time,Row (n+1))

def wideBesqUnequalUpperLabel {n : ℕ} (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (f : BesqUnequalBundle n) := observationIn x₀ Prod.fst (f 0).1

def wideBesqUnequalPairObservation {n : ℕ} (z₀ : BesqUnequalLive (n+1))
    (t : Time) (f : BesqUnequalBundle n) := observationIn z₀ id (f t).1

/-- The actual lower Doob kernel in the unequal coupling. -/
def wideBesqUnequalLowerKernel {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (rate : Row m) (t : Time) :=
  actualFellerKMDoobKernel (wideBesqDualFamily hν hθ) (wideBesqDual_regularOn hν hθ)
    constructedScalarFiltration_null_initial zero_lt_one (by norm_num : (0 : ℝ) < 1/2)
    t (fellerDoobEigenvalue (∑ i, (rate i - θ)) t)
    (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))

/-- The actual lower KM Doob kernels form their homogeneous semigroup. -/
theorem wideBesqUnequalLowerKernel_semigroup {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hrate : orderedParametersBelow rate θ) :
    wideBesqUnequalLowerKernel hν hrate.1 rate 0 = Kernel.id ∧
      (∀ t, IsMarkovKernel (wideBesqUnequalLowerKernel hν hrate.1 rate t)) ∧
      ∀ s t, wideBesqUnequalLowerKernel hν hrate.1 rate (s+t) =
        wideBesqUnequalLowerKernel hν hrate.1 rate t ∘ₖ wideBesqUnequalLowerKernel hν hrate.1 rate s := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  exact actualFellerKMDoobKernel_semigroup (wideBesqDualFamily hν hrate.1)
    (wideBesqDual_regularOn hν hrate.1) constructedScalarFiltration_null_initial zero_lt_one
    (by norm_num : (0 : ℝ) < 1/2) (fellerDoobEigenvalue (∑ i, (rate i - θ)))
    (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val)) hh hPos
    (fellerDoobEigenvalue_pos_finite _) (fellerDoobEigenvalue_zero _)
    (fellerDoobEigenvalue_add _) (wideBesqUnequal_KM_eigenintegral hν rate hrate)

def wideBesqUnequalLowerSemigroup {m : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row m) (hrate : orderedParametersBelow rate θ) :
    MarkovSemigroup (interiorStrictChamber (Ioi 0) m) where
  kernel := wideBesqUnequalLowerKernel hν hrate.1 rate
  isMarkov := (wideBesqUnequalLowerKernel_semigroup hν rate hrate).2.1
  zero := (wideBesqUnequalLowerKernel_semigroup hν rate hrate).1
  add := (wideBesqUnequalLowerKernel_semigroup hν rate hrate).2.2

/-- The exact pin's arbitrary-upper-start theorem applies with every
coefficient, endpoint, spectral and normalization premise proved for BESQ. -/
theorem wideBesqUnequal_canonical_randomUpper_markovFDD
    {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν) (rate : Row (n+1))
    (hrate : orderedParametersBelow rate θ)
    (μ : Measure (BesqUnequalBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ (fun z => 2*z)
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ)) (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : BesqUnequalLive (n+1))
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (BesqUnequalLowerPath n)) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f)
      (wideBesqUnequalUpperLabel x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : BesqUnequalBundle n => (wideBesqUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily (interiorStrictChamber (Ioi 0) (n+1)))
    (J : MarkovTransitionFamily (BesqUnequalLive (n+1)))
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = wideBesqUnequalLowerKernel hν hrate.1 rate (t-s))
    (hJointK : ∀ s t, J.kernel s t = wideBesqUnequalPairKernel hν hrate.1 rate (t-s))
    (hLowerFDD : ∀ᵐ x ∂μ.map (wideBesqUnequalUpperLabel x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((wideBesqUnequalLink ν rate θ x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (wideBesqUnequalPairObservation z₀)
      (wideBesqUnequalLink ν rate θ ∘ₘ μ.map (wideBesqUnequalUpperLabel x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    (yamadaWatanabe_wideBessel hν hrate.1).1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    (yamadaWatanabe_wideBessel hν hrate.1).2.pinnedCompatibility
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hEigen : ∀ t x, ∫⁻ y, ENNReal.ofReal (wideBesqUnequalWeight ν rate θ y.val)
      ∂actualFellerKMKernel (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1).dual
        constructedScalarFiltration_null_initial zero_lt_one
        (one_div_pos.mpr (mul_pos ((wideBesq_regularOn hν hrate.1).positive 1 zero_lt_one)
          (show (0 : ℝ) < 1 from zero_lt_one))) t x =
      fellerDoobEigenvalue (∑ i, (rate i - θ)) t * ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val) := by
    intro t x
    simpa only [show (1 : ℝ)/((2*1)*1) = 1/2 by norm_num] using
      wideBesqUnequal_KM_eigenintegral hν rate hrate t x
  have hLowerK' : ∀ s t, s ≤ t → M.kernel s t =
      actualFellerKMDoobKernel (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1).dual
        constructedScalarFiltration_null_initial zero_lt_one
        (one_div_pos.mpr (mul_pos ((wideBesq_regularOn hν hrate.1).positive 1 zero_lt_one)
          (show (0 : ℝ) < 1 from zero_lt_one))) (t-s)
        (fellerDoobEigenvalue (∑ i, (rate i - θ)) (t-s))
        (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val)) := by
    intro s t hst
    simpa only [wideBesqUnequalLowerKernel,show (1 : ℝ)/((2*1)*1) = 1/2 by norm_num] using hLowerK s t hst
  exact canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    (wideBesqPrimalLifetimeFamily hν hrate.1) (wideBesqDualFamily hν hrate.1)
    (wideBesq_regularOn hν hrate.1) constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) (∑ i, (rate i - θ))
    (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))
    zero_lt_one (wideBesqUnequal_lowerSigma hν hrate.1) (wideBesqUnequal_upperSigma hν hrate.1)
    Lb Ly 2 hb hyb hρ (fun s hs r hr _ => hNoise s hs r hr) hh hPos hEigen hNorm
    μ hSDER x₀ y₀ z₀ hInitial hY hInc κ hPath hFresh hIndependent M J hLowerK' hJointK hLowerFDD


/-- The actual lower path conditioned on the upper initial row has the
proved lower Doob transitions. The remaining reverse Gibbs premise says
that the upper initial label depends on the lower path through time zero. -/
theorem wideBesqUnequal_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → BesqUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hMarkov : HasMarkovLaw (P.map path) (fun t f => observationIn y₀ id (f t))
      (wideBesqUnequalLowerSemigroup hν rate hrate))
    (reverse : Kernel (interiorStrictChamber (Ioi 0) (n+1))
      (interiorStrictChamber (Ioi 0) (n+2))) [IsSFiniteKernel reverse]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((wideBesqUnequalLink ν rate θ).map liveYProjection) P)
    (hReverse : HasCondDistrib label path
      (reverse.comap (fun f : BesqUnequalLowerPath n => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
            (ContinuousMap.measurable_eval 0))) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (BesqUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((wideBesqUnequalLink ν rate θ x).map liveYProjection)
        (wideBesqUnequalLowerSemigroup hν rate hrate).transitionFamily := by
  obtain ⟨hh,hPos,hNorm⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hM : HasNaturalMarkovProperty (P.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval t)).stronglyMeasurable)
      (wideBesqUnequalLowerSemigroup hν rate hrate).transitionFamily := by
    intro s t hst f hf C hBound
    exact hMarkov.condExp_bounded f hf C hBound hst
  exact normalizedUnequal_lowerPath_markovFDD_of_gibbs (k := 1)
    (wideBesq_regularOn hν hrate.1) zero_lt_one
    (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))
    P path hPath label y₀ (wideBesqUnequalLowerSemigroup hν rate hrate).transitionFamily
    hh hNorm hM reverse hLink hReverse


/-- The supplied autonomous lower law and its actual initial Gibbs link
produce the conditional continuous lower-path kernel needed by the
arbitrary-upper-start canonical theorem. No reverse path law is assumed. -/
theorem wideBesqUnequal_lowerPath_markovFDD_of_autonomous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → BesqUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2)) (hLabel : Measurable label)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hPhysical : ∀ᵐ ω ∂P, ∀ t, path ω t ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hAut : HasMarkovLawIn P (fun t ω => observationIn y₀ id (path ω t))
      (wideBesqUnequalLowerSemigroup hν rate hrate)
      (fun s => naturalPast (fun t ω => observationIn y₀ id (path ω t)) s ⊔
        MeasurableSpace.comap label inferInstance))
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((wideBesqUnequalLink ν rate θ).map liveYProjection) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (BesqUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((wideBesqUnequalLink ν rate θ x).map liveYProjection)
        (wideBesqUnequalLowerSemigroup hν rate hrate).transitionFamily := by
  let : Nonempty (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) := ⟨x₀⟩
  let : StandardBorelSpace (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) :=
    (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet.standardBorel
  let obs : Time → BesqUnequalLowerPath n → interiorStrictChamber (Ioi 0) (n+1) :=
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
    (wideBesqUnequalLowerSemigroup hν rate hrate) hAut reverse hInitialReverse
  have hM : HasMarkovLaw (P.map path) obs (wideBesqUnequalLowerSemigroup hν rate hrate) :=
    hasMarkovLaw_map_observation path hPath obs hObs (hAut.mono fun _ => le_sup_left)
  exact wideBesqUnequal_lowerPath_markovFDD_of_gibbs hν rate hrate P path hPath label y₀ hM
    reverse hLink hReverse

end MatrixBMDrift
