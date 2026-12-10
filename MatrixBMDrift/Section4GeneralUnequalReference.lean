module

public import MatrixBMDrift.Section4GeneralUnequalPaths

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
theorem exists_generalUnequalPairTransitionFamily {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) :
    ∃ J : MarkovTransitionFamily (GeneralUnequalLive (n+1)),
      ∀ s t, J.kernel s t = h.unequalPairKernel (t-s) := by
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    h.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    h.2.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨hh,hPos,hNorm⟩ := h.unequal_static_inputs
  have hEigen := h.unequal_lower_eigen
  let ι := Fin (n+2) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let Brown : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (Brown i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (Brown i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => Brown i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨C,μ,F,hμ,hSDER,_,hInd,hFresh,hRank,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,
      ⟨J,hJm,hJK,hJM⟩,hXM,hYM⟩ :=
    actualFellerUnequalContinuousCoupling_nonregular_BC h.scalarPrimalFamily
      h.scalarDualFamily h.primal_regularOn
      constructedScalarFiltration_null_initial zero_lt_one (show (0 : ℝ) < 1 from zero_lt_one)
      P Brown hD hDm hDi x₀ (∑ i, (rate i - θ))
      (fun x => ENNReal.ofReal (dualWeight D.a D.b D.eigenfunction rate θ x.val))
      zero_lt_one h.unequal_lower_nonarrival h.unequal_upper_nonarrival
      Lb Ly 2 hb hyb hρ (fun s hs r hr _ => hNoise s hs r hr) hh hPos hEigen hNorm
  exact ⟨J,hJK⟩

/-- The actual joint transition family selected from one checked reference. -/
def generalUnequalPairTransitionFamily {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) : MarkovTransitionFamily (GeneralUnequalLive (n+1)) :=
  (exists_generalUnequalPairTransitionFamily h x₀).choose

theorem generalUnequalPairTransitionFamily_kernel {n : ℕ} {D : DiffusionFamily} {θ : ℝ} {rate : Row (n+1)}
    {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)
    (x₀ : interiorStrictChamber (Ioi 0) (n+2)) (s t : Time) :
    (generalUnequalPairTransitionFamily h x₀).kernel s t =
      h.unequalPairKernel (t-s) :=
  (exists_generalUnequalPairTransitionFamily h x₀).choose_spec s t

/-- Arbitrary upper starts require no conditional-path or joint-family
premises once the actual canonical SDER, lower autonomy and Gibbs initial
readout are supplied. The pinned reference and disintegration do the rest. -/
theorem generalUnequal_canonical_randomUpper_of_autonomous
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
    (hFresh : IndepFun (fun f i => (canonicalReflectedDriver i).comp f)
      (fun f : GeneralUnequalBundle n => (generalUnequalUpperLabel x₀ f,canonicalReflectedLowerRow.comp f)) μ)
    (hIndependent : iIndepFun (fun i f => (canonicalReflectedDriver i).comp f) μ)
    (hAut : HasMarkovLawIn μ (fun t f => observationIn y₀ id (f t).1.2)
      h.unequalLowerSemigroup
      (fun s => naturalPast (fun t f => observationIn y₀ id (f t).1.2) s ⊔
        MeasurableSpace.comap (generalUnequalUpperLabel x₀) inferInstance))
    (hLink : HasCondDistrib (fun f => observationIn y₀ id (f 0).1.2) (generalUnequalUpperLabel x₀)
      ((generalUnequalLink D rate θ).map liveYProjection) μ) :
    HasMarkovFiniteDimensionalLaws μ (generalUnequalPairObservation z₀)
      (generalUnequalLink D rate θ ∘ₘ μ.map (generalUnequalUpperLabel x₀))
      (generalUnequalPairTransitionFamily h x₀) ∧
      (∀ᵐ f ∂μ, ∀ t, (f t).1.1 ∈ interiorStrictChamber (Ioi 0) (n+2)) := by
  have hPath : Measurable (fun f : GeneralUnequalBundle n => canonicalReflectedLowerRow.comp f) :=
    (canonicalReflectedLowerRow.continuous_postcomp (X := Time)).measurable
  have hLabel : Measurable (generalUnequalUpperLabel x₀) :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioi (n+2)).measurableSet
      x₀ measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval 0))
  obtain ⟨κ,hκ,hCond,hFDD⟩ := generalUnequal_lowerPath_markovFDD_of_autonomous h
    μ _ hPath (generalUnequalUpperLabel x₀) hLabel x₀ y₀ hY hAut hLink
  let : IsMarkovKernel κ := hκ
  exact generalUnequal_canonical_randomUpper_markovFDD h μ hSDER x₀ y₀ z₀
    hInitial hY hInc κ hCond hFresh hIndependent
    h.unequalLowerSemigroup.transitionFamily
    (generalUnequalPairTransitionFamily h x₀)
    (fun _ _ _ => rfl) (generalUnequalPairTransitionFamily_kernel h x₀) hFDD

end MatrixBMDrift
