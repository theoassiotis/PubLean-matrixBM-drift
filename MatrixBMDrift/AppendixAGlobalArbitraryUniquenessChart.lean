module
public import MatrixBMDrift.AppendixAGlobalArbitraryUniquenessStopped
public import MatrixBougerol.ContinuousPredictableL2

/-! # Actual compact solutions belong to the local-canonical solution class -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal MatrixBougerol.ContinuousPredictableL2
namespace MatrixBMDrift

/-- The old compact certificate's terminal integral classes and the genuine
local Itô integral coincide. No new stochastic representation premise is used. -/
theorem AppendixChartSystem.localCanonical
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : Set (Row n)} {ξ : Ω → Row n}
    (S : AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ K ξ) :
    IsAppendixLocalCanonicalSolution B hB ℱ hBa hind S.b S.σ ξ S.Y := by
  have hb : Continuous S.b := continuous_pi (fun i => (S.b_lipschitz i).continuous)
  have hσ : Continuous S.σ := continuous_pi (fun i => (S.σ_lipschitz i).continuous)
  have hσa (i) : StronglyAdapted ℱ (fun t ω => S.σ (S.Y t ω) i) := fun t =>
    ((continuous_apply i).comp hσ).comp_stronglyMeasurable (S.solution.1 t)
  have hσc (i) : ∀ᵐ ω ∂P, Continuous (fun t => S.σ (S.Y t ω) i) :=
    S.solution.2.1.mono (fun _ h => ((continuous_apply i).comp hσ).comp h)
  refine ⟨S.solution.1,S.solution.2.1,S.solution.2.2.2.1,
    fun i => S.solution.2.1.mono (fun _ h => ((continuous_apply i).comp hb).comp h),hσa,hσc,?_⟩
  intro i T
  let Kσ := fun t ω => S.σ (S.Y t ω) i
  have hbound : ∀ᵐ ω ∂P, ∀ t, ‖Kσ t ω‖ ≤ (S.Cσ:ℝ) := ae_of_all _ (fun ω t => S.σ_bound _ i)
  have hLp := horizonIntegrand_memLp_two ℱ Kσ (hσa i) (hσc i) S.Cσ T hbound
  have hlocal := continuousLocalIto_terminal_of_memLp (hB i) ℱ (hBa i) (hind i)
    Kσ (hσa i) (hσc i) T hLp
  obtain ⟨H,hH,hI⟩ := S.solution.2.2.2.2 i T
  have heq : H = continuousPredictableL2Input ℱ Kσ (hσa i) (hσc i) T hLp := by
    apply Subtype.ext
    apply Lp.ext
    exact hH.trans (continuousPredictableL2Input_coeFn ℱ Kσ (hσa i) (hσc i) T hLp).symm
  rw [← heq] at hlocal
  exact hI.trans hlocal.symm

end MatrixBMDrift
