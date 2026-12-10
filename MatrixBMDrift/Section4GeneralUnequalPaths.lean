module

public import MatrixBMDrift.Section4GeneralUnequalDensity
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import MatrixBMDrift.BaseKilledKarlinMcGregor
public import MatrixBMDrift.BesqSection4UnequalAutonomy
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCanonicalUnequalLaw

/-! Arbitrary-upper-start canonical unequal paths: the pinned disintegration
and fixed-start supplied-law proof, applied to the actual general scalar families.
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

abbrev GeneralUnequalBundle (n : ℕ) := C(Time,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))
abbrev GeneralUnequalLowerPath (n : ℕ) := C(Time,Row (n+1))

def generalUnequalUpperLabel {n : ℕ} (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (f : GeneralUnequalBundle n) := observationIn x₀ Prod.fst (f 0).1

def generalUnequalPairObservation {n : ℕ} (z₀ : GeneralUnequalLive (n+1))
    (t : Time) (f : GeneralUnequalBundle n) := observationIn z₀ id (f t).1

/-- The exact pin's arbitrary-upper-start theorem applies with every
coefficient, endpoint, spectral and normalization premise proved for the general family. -/
theorem generalUnequal_canonical_randomUpper_markovFDD
    {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (μ : Measure (GeneralUnequalBundle n)) [IsProbabilityMeasure μ]
    (hSDER : HasCanonicalReflectedSDER μ D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0)
      (InterlacingWallIndices.unequal (n+1)))
    (x₀ : interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1)) (z₀ : GeneralUnequalLive (n+1))
    (hInitial : ∀ᵐ f ∂μ, (f 0).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2))
    (hY : ∀ᵐ f ∂μ, ∀ t, (f t).1.2 ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hInc : ∀ᵐ f ∂μ, ∀ t,
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (InterlacingWallIndices.unequal (n+1)).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k))
    (κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (GeneralUnequalLowerPath n)) [IsMarkovKernel κ]
    (hPath : HasCondDistrib (fun f => canonicalReflectedLowerRow.comp f)
      (generalUnequalUpperLabel x₀) κ μ)
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : GeneralUnequalBundle n => (generalUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (M : MarkovTransitionFamily (interiorStrictChamber (Ioi 0) (n+1)))
    (J : MarkovTransitionFamily (GeneralUnequalLive (n+1)))
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = h.unequalLowerKernel (t-s))
    (hJointK : ∀ s t, J.kernel s t = h.unequalPairKernel (t-s))
    (hLowerFDD : ∀ᵐ x ∂μ.map (generalUnequalUpperLabel x₀),
      HasMarkovFiniteDimensionalLaws (κ x) (fun t f => observationIn y₀ id (f t))
        ((generalUnequalLink D rate θ x).map liveYProjection) M) :
    HasMarkovFiniteDimensionalLaws μ (generalUnequalPairObservation z₀)
      (generalUnequalLink D rate θ ∘ₘ μ.map (generalUnequalUpperLabel x₀)) J ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    h.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    h.2.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨hh,hPos,hNorm⟩ := h.unequal_static_inputs
  have hEigen := h.unequal_lower_eigen
  have hLowerK' : ∀ s t, s ≤ t → M.kernel s t =
      actualFellerKMDoobKernel h.scalarDualFamily h.primal_regularOn.dual
        constructedScalarFiltration_null_initial zero_lt_one
        (one_div_pos.mpr (mul_pos (h.primal_regularOn.positive 1 zero_lt_one)
          (show (0 : ℝ) < 1 from zero_lt_one))) (t-s)
        (fellerDoobEigenvalue (∑ i, (rate i - θ)) (t-s))
        (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val)) := by
    intro s t hst
    exact hLowerK s t hst
  exact canonicalUnequalDoob_randomUpper_markovFDD_of_nonregular_BC
    h.scalarPrimalFamily h.scalarDualFamily
    h.primal_regularOn constructedScalarFiltration_null_initial zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one) (∑ i, (rate i - θ))
    (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val))
    zero_lt_one h.unequal_lower_nonarrival h.unequal_upper_nonarrival
    Lb Ly 2 hb hyb hρ (fun s hs r hr _ => hNoise s hs r hr) hh hPos hEigen hNorm
    μ hSDER x₀ y₀ z₀ hInitial hY hInc κ hPath hFresh hIndependent M J hLowerK' hJointK hLowerFDD


/-- The actual lower path conditioned on the upper initial row has the
proved lower Doob transitions. The remaining reverse Gibbs premise says
that the upper initial label depends on the lower path through time zero. -/
theorem generalUnequal_lowerPath_markovFDD_of_gibbs
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → GeneralUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2))
    (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hMarkov : HasMarkovLaw (P.map path) (fun t f => observationIn y₀ id (f t))
      h.unequalLowerSemigroup)
    (reverse : Kernel (interiorStrictChamber (Ioi 0) (n+1))
      (interiorStrictChamber (Ioi 0) (n+2))) [IsSFiniteKernel reverse]
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((generalUnequalLink D rate θ).map liveYProjection) P)
    (hReverse : HasCondDistrib label path
      (reverse.comap (fun f : GeneralUnequalLowerPath n => observationIn y₀ id (f 0))
        ((measurable_observationIn
          (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
            (ContinuousMap.measurable_eval 0))) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (GeneralUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((generalUnequalLink D rate θ x).map liveYProjection)
        h.unequalLowerSemigroup.transitionFamily := by
  obtain ⟨hh,hPos,hNorm⟩ := h.unequal_static_inputs
  have hM : HasNaturalMarkovProperty (P.map path)
      (fun t f => observationIn y₀ id (f t))
      (fun t => ((measurable_observationIn
        (isOpen_interiorStrictChamber isOpen_Ioi (n+1)).measurableSet y₀ measurable_id).comp
          (ContinuousMap.measurable_eval t)).stronglyMeasurable)
      h.unequalLowerSemigroup.transitionFamily := by
    intro s t hst f hf C hBound
    exact hMarkov.condExp_bounded f hf C hBound hst
  exact normalizedUnequal_lowerPath_markovFDD_of_gibbs (k := 1)
    h.primal_regularOn zero_lt_one
    (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val))
    P path hPath label y₀ h.unequalLowerSemigroup.transitionFamily
    hh hNorm hM reverse hLink hReverse


/-- The supplied autonomous lower law and its actual initial Gibbs link
produce the conditional continuous lower-path kernel needed by the
arbitrary-upper-start canonical theorem. No reverse path law is assumed. -/
theorem generalUnequal_lowerPath_markovFDD_of_autonomous
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (path : Ω → GeneralUnequalLowerPath n) (hPath : Measurable path)
    (label : Ω → interiorStrictChamber (Ioi 0) (n+2)) (hLabel : Measurable label)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) (y₀ : interiorStrictChamber (Ioi 0) (n+1))
    (hPhysical : ∀ᵐ ω ∂P, ∀ t, path ω t ∈ interiorStrictChamber (Ioi 0) (n+1))
    (hAut : HasMarkovLawIn P (fun t ω => observationIn y₀ id (path ω t))
      h.unequalLowerSemigroup
      (fun s => naturalPast (fun t ω => observationIn y₀ id (path ω t)) s ⊔
        MeasurableSpace.comap label inferInstance))
    (hLink : HasCondDistrib (fun ω => observationIn y₀ id (path ω 0)) label
      ((generalUnequalLink D rate θ).map liveYProjection) P) :
    ∃ κ : Kernel (interiorStrictChamber (Ioi 0) (n+2)) (GeneralUnequalLowerPath n),
      IsMarkovKernel κ ∧ HasCondDistrib path label κ P ∧
      ∀ᵐ x ∂P.map label, HasMarkovFiniteDimensionalLaws (κ x)
        (fun t f => observationIn y₀ id (f t))
        ((generalUnequalLink D rate θ x).map liveYProjection)
        h.unequalLowerSemigroup.transitionFamily := by
  let : Nonempty (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) := ⟨x₀⟩
  let : StandardBorelSpace (interiorStrictChamber (Ioi (0 : ℝ)) (n+2)) :=
    (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet.standardBorel
  let obs : Time → GeneralUnequalLowerPath n → interiorStrictChamber (Ioi 0) (n+1) :=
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
    h.unequalLowerSemigroup hAut reverse hInitialReverse
  have hM : HasMarkovLaw (P.map path) obs h.unequalLowerSemigroup :=
    hasMarkovLaw_map_observation path hPath obs hObs (hAut.mono fun _ => le_sup_left)
  exact generalUnequal_lowerPath_markovFDD_of_gibbs h P path hPath label y₀ hM
    reverse hLink hReverse

end MatrixBMDrift
