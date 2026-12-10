module

public import MatrixBMDrift.Section4RetainedInitial
public import MatrixBMDrift.TwoLevel
public import InterlacingDiffusions.Kernel.MultilevelDriverGlue

/-! Constructive adjacent inputs from the initial Gibbs product and a
completed lower prefix's own causal factor. No finished reflected array
is assumed. Repeated adjacent row widths are permitted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

/-- Initial Gibbs sampling and independent driver blocks give the exact
next link, retained-label lower autonomy, and fresh next driving block
before the next upper row has been constructed. -/
theorem initialGibbs_causal_lower_inputs
    {Ω : Type*} [MeasurableSpace Ω]
    {Row Noise : ℕ → Type*} [∀ j, MeasurableSpace (Row j)] [∀ j, MeasurableSpace (Noise j)]
    [∀ j, StandardBorelSpace (Row j)] [∀ j, Nonempty (Row j)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ∀ j, Ω → Row j) (hξ : ∀ j, Measurable (ξ j))
    (link : ∀ j, Kernel (Row (j+1)) (Row j)) [∀ j, IsMarkovKernel (link j)]
    (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : P.map (fun ω => (ξ N ω,lowerRowsAt (fun j _ => ξ j) 0 N ω))=
      ν ⊗ₘ lowerRowsLink link N)
    (noise : ∀ j, Ω → Noise j)
    (hNoise : ∀ j : Fin (N+1), AEMeasurable (noise j.val) P)
    (hNoiseInd : iIndepFun (fun j : Fin (N+1) => noise j.val) P)
    (hInitialNoise : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun j _ => ξ j) 0 N ω))
      (fun ω (j : Fin (N+1)) => noise j.val ω) P)
    (j : ℕ) (hj : j < N)
    [TopologicalSpace (Row j)] [MetrizableSpace (Row j)] [SecondCountableTopology (Row j)]
    [BorelSpace (Row j)]
    (X : Time → Ω → Row j) (Q : MarkovSemigroup (Row j)) (hMarkov : HasMarkovLaw P X Q)
    (read : (Row j × LowerRows Row j) × DriverPrefix Noise j → (Time → Row j))
    (hRead : Measurable read)
    (hPath : (fun ω => read ((ξ j ω,lowerRowsAt (fun k _ => ξ k) 0 j ω),
      driverPrefixAt noise j ω)) =ᵐ[P] fun ω t => X t ω)
    (hStart : X 0 =ᵐ[P] ξ j) :
    HasCondDistrib (X 0) (ξ (j+1)) (link j) P ∧
      HasMarkovLawIn P X Q (fun s => naturalPast X s ⊔
        MeasurableSpace.comap (ξ (j+1)) inferInstance) ∧
      IndepFun (noise (j+1)) (fun ω => (ξ (j+1) ω,fun t => X t ω)) P := by
  obtain ⟨hForward,hReverse,hFresh⟩ := gibbs_adjacent_initial_path_driver P ξ hξ link N ν hInit
    noise hNoise hNoiseInd hInitialNoise j hj (fun ω t => X t ω) read hRead hPath
    (fun p : Time → Row j => p 0) (measurable_pi_apply _) hStart
  exact ⟨hForward,hMarkov.retain_initial_label (ξ (j+1)) (hξ (j+1))
    (adjacentInitialReverse P ξ link j) hReverse,hFresh⟩

end MatrixBMDrift
