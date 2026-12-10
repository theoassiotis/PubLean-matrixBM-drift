module

public import MatrixBMDrift.BesqSection4UnequalLowerLaw

/-! One checked fixed-upper reference provides the actual joint transition
family; the arbitrary-upper theorem then uses autonomy and initial Gibbs. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- A single authentic fixed-upper reference coupling supplies the joint
Markov family with exactly the actual pair Doob elapsed kernels. -/
theorem exists_wideBesqUnequalPairTransitionFamily {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) :
    ∃ J : MarkovTransitionFamily (BesqUnequalLive (n+1)),
      ∀ s t, J.kernel s t = wideBesqUnequalPairKernel hν hrate.1 rate (t-s) := by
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
  let ι := Fin (n+2) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let D : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (D i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (D i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => D i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨C,μ,F,hμ,hSDER,_,hInd,hFresh,hRank,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,
      ⟨J,hJm,hJK,hJM⟩,hXM,hYM⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC (wideBesqPrimalLifetimeFamily hν hrate.1)
      (wideBesqDualFamily hν hrate.1) (wideBesq_regularOn hν hrate.1)
      constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
      P D hD hDm hDi x₀ (∑ i, (rate i - θ))
      (fun x => ENNReal.ofReal (wideBesqUnequalWeight ν rate θ x.val))
      zero_lt_one (wideBesqUnequal_lowerSigma hν hrate.1) (wideBesqUnequal_upperSigma hν hrate.1)
      Lb Ly 2 hb hyb hρ (fun s hs r hr _ => hNoise s hs r hr) hh hPos hEigen hNorm
  exact ⟨J,hJK⟩

/-- The actual joint transition family selected from one checked reference. -/
def wideBesqUnequalPairTransitionFamily {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) : MarkovTransitionFamily (BesqUnequalLive (n+1)) :=
  (exists_wideBesqUnequalPairTransitionFamily hν rate hrate x₀).choose

theorem wideBesqUnequalPairTransitionFamily_kernel {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row (n+1)) (hrate : orderedParametersBelow rate θ)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) (s t : Time) :
    (wideBesqUnequalPairTransitionFamily hν rate hrate x₀).kernel s t =
      wideBesqUnequalPairKernel hν hrate.1 rate (t-s) :=
  (exists_wideBesqUnequalPairTransitionFamily hν rate hrate x₀).choose_spec s t

/-- Arbitrary upper starts require no conditional-path or joint-family
premises once the actual canonical SDER, lower autonomy and Gibbs initial
readout are supplied. The pinned reference and disintegration do the rest. -/
theorem wideBesqUnequal_canonical_randomUpper_of_autonomous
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
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : BesqUnequalBundle n => (wideBesqUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      (wideBesqUnequalLowerSemigroup hν rate hrate)
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (wideBesqUnequalUpperLabel x₀) inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (wideBesqUnequalUpperLabel x₀)
      ((wideBesqUnequalLink ν rate θ).map liveYProjection) μ) :
    HasMarkovFiniteDimensionalLaws μ (wideBesqUnequalPairObservation z₀)
      (wideBesqUnequalLink ν rate θ ∘ₘ μ.map (wideBesqUnequalUpperLabel x₀))
      (wideBesqUnequalPairTransitionFamily hν rate hrate x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  have hPath : Measurable (fun f : BesqUnequalBundle n => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := Time)).measurable
  have hLabel : Measurable (wideBesqUnequalUpperLabel x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  obtain ⟨κ,hκ,hCond,hFDD⟩ := wideBesqUnequal_lowerPath_markovFDD_of_autonomous hν rate hrate
    μ _ hPath (wideBesqUnequalUpperLabel x₀) hLabel x₀ y₀ hY hAut hLink
  let : IsMarkovKernel κ := hκ
  exact wideBesqUnequal_canonical_randomUpper_markovFDD hν rate hrate μ hSDER x₀ y₀ z₀
    hInitial hY hInc κ hCond hFresh hIndependent
    (wideBesqUnequalLowerSemigroup hν rate hrate).transitionFamily
    (wideBesqUnequalPairTransitionFamily hν rate hrate x₀)
    (fun _ _ _ => rfl) (wideBesqUnequalPairTransitionFamily_kernel hν rate hrate x₀) hFDD

end MatrixBMDrift
