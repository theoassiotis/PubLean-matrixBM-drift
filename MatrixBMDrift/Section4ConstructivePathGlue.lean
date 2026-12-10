module

public import MatrixBMDrift.Section4StrongBesqArrayInputs

/-! Reindexing of the original constructive Gibbs inputs before the
next BESQ row has been constructed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel

namespace MatrixBMDrift

theorem initialGibbs_causal_lower_inputs_reindexed
    {Ω : Type*} [MeasurableSpace Ω]
    {Row Noise : ℕ → Type*} [∀ j, MeasurableSpace (Row j)] [∀ j, MeasurableSpace (Noise j)]
    [∀ j, StandardBorelSpace (Row j)] [∀ j, Nonempty (Row j)]
    {E F U : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace U]
    [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ∀ j, Ω → Row j) (hξ : ∀ j, Measurable (ξ j))
    (link : ∀ j, Kernel (Row (j+1)) (Row j)) [∀ j, IsMarkovKernel (link j)]
    (N : ℕ) (ν : Measure (Row N)) [IsProbabilityMeasure ν]
    (hInit : P.map (fun ω => (ξ N ω, lowerRowsAt (fun j _ => ξ j) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink link N)
    (noise : ∀ j, Ω → Noise j)
    (hNoise : ∀ j : Fin (N+1), AEMeasurable (noise j.val) P)
    (hNoiseInd : iIndepFun (fun j : Fin (N+1) => noise j.val) P)
    (hInitialNoise : IndepFun (fun ω => (ξ N ω,lowerRowsAt (fun j _ => ξ j) 0 N ω))
      (fun ω (j : Fin (N+1)) => noise j.val ω) P)
    (j : ℕ) (hj : j < N) (e : Row j ≃ᵐ E) (g : Row (j+1) ≃ᵐ F)
    (driverMap : Noise (j+1) → U) (hDriverMap : Measurable driverMap)
    (X : Time → Ω → Row j) (Q : MarkovSemigroup E)
    (hMarkov : HasMarkovLaw P (fun t ω => e (X t ω)) Q)
    (read : (Row j × LowerRows Row j) × DriverPrefix Noise j → Time → Row j)
    (hRead : Measurable read)
    (hPath : (fun ω => read ((ξ j ω,lowerRowsAt (fun k _ => ξ k) 0 j ω),
      driverPrefixAt noise j ω)) =ᵐ[P] fun ω t => X t ω)
    (hStart : X 0 =ᵐ[P] ξ j) :
    HasCondDistrib (X 0) (ξ (j+1)) (link j) P ∧
      HasMarkovLawIn P (fun t ω => e (X t ω)) Q (fun s =>
        naturalPast (fun t ω => e (X t ω)) s ⊔ MeasurableSpace.comap (g ∘ ξ (j+1)) inferInstance) ∧
      IndepFun (driverMap ∘ noise (j+1)) (fun ω => (g (ξ (j+1) ω),fun t => e (X t ω))) P := by
  obtain ⟨hForward,hReverse,hFresh⟩ := gibbs_adjacent_initial_path_driver P ξ hξ link N ν hInit
    noise hNoise hNoiseInd hInitialNoise j hj (fun ω t => X t ω) read hRead hPath
    (fun p : Time → Row j => p 0) (measurable_pi_apply _) hStart
  let pathEquiv := MeasurableEquiv.piCongrRight (fun _ : Time => e)
  exact ⟨hForward,
    hMarkov.retain_initial_label_reindexed e g _ (hξ (j+1))
      (adjacentInitialReverse P ξ link j) hReverse,
    hFresh.comp hDriverMap (g.measurable.prodMap pathEquiv.measurable)⟩

end MatrixBMDrift
