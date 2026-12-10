module
public import MatrixBMDrift.AppendixAGlobalNonexplosion
public import MatrixBMDrift.AppendixAGlobalStoppedComparison
public import LaguerreEvolution.Internal.ScalarItoFormula
public import LaguerreEvolution.Internal.SynchronousItoDifference

/-! # Genuine locally canonical solutions without raw state moment assumptions -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The natural continuous adapted local-canonical equation. The drift and
diffusion are continuous along paths, and the noise is the actual clipped-limit
Itô integral. No deterministic-horizon L² condition is imposed on the state or
on the unbounded diffusion integrand. -/
structure IsAppendixLocalCanonicalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (b σ : Row n → Row n) (ξ : Ω → Row n) (Y : Time → Ω → Row n) : Prop where
  adapted : StronglyAdapted ℱ Y
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)
  initial : Y 0 =ᵐ[P] ξ
  drift_continuous : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => b (Y t ω) i)
  diffusion_adapted : ∀ i, StronglyAdapted ℱ (fun t ω => σ (Y t ω) i)
  diffusion_continuous : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => σ (Y t ω) i)
  equation : ∀ i T, (fun ω => Y T ω i-Y 0 ω i-
      ∫ r in Ioc (0:ℝ) (T:ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
    continuousLocalIto (hB i) ℱ (hBa i) (hind i) (fun t ω => σ (Y t ω) i)
      (diffusion_adapted i) (diffusion_continuous i) T

/-- Clipping the actual local Itô noise yields a globally bounded-integrand
canonical equation and agrees with the original process on every prefix on
which the original diffusion remains within the clipping amplitude. This is
an extraction theorem, not an assumed local-to-chart identification. -/
theorem IsAppendixLocalCanonicalSolution.bounded_integrand_realization
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b σ : Row n → Row n} {ξ : Ω → Row n} {Y : Time → Ω → Row n}
    (hY : IsAppendixLocalCanonicalSolution B hB ℱ hBa hind b σ ξ Y) (i : Fin n) (k : ℕ) :
    ∃ Z : Time → Ω → ℝ, StronglyAdapted ℱ Z ∧
      (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) ∧
      (Z 0 =ᵐ[P] (fun ω => Y 0 ω i)) ∧
      (∀ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ×Ω→ℝ) =ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => realAmplitudeClip k (σ (Y t ω) i)) T ∧
        (fun ω => Z T ω-Z 0 ω-
          ∫ r in Ioc (0:ℝ) (T:ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ T, (∀ s ≤ T, ‖σ (Y s ω) i‖ ≤ (k:ℝ)) →
        ∀ t ≤ T, Z t ω = Y t ω i) := by
  let K := fun t ω => σ (Y t ω) i
  let M := continuousLocalIto (hB i) ℱ (hBa i) (hind i) K
    (hY.diffusion_adapted i) (hY.diffusion_continuous i)
  obtain ⟨hMa,hMc,I,hIf,hchar⟩ := continuousLocalIto_spec (hB i) ℱ (hBa i) (hind i)
    K (hY.diffusion_adapted i) (hY.diffusion_continuous i)
  let Z := fun t ω => Y t ω i-M t ω+I k t ω
  have hM0 : M 0 =ᵐ[P] 0 := continuousLocalIto_zero_time (hB i) ℱ (hBa i) (hind i)
    K (hY.diffusion_adapted i) (hY.diffusion_continuous i)
  have hI0 : I k 0 =ᵐ[P] 0 := by
    obtain ⟨H,hH,hI⟩ := (hIf k).2.2.2.2 0
    exact hI.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
  have hZ0 : Z 0 =ᵐ[P] (fun ω => Y 0 ω i) := by
    filter_upwards [hM0,hI0] with ω hm hi
    simp only [Z,hm,hi,Pi.zero_apply,sub_zero,add_zero]
  refine ⟨Z,(fun t => (((continuous_apply i).comp_stronglyMeasurable (hY.adapted t)).sub (hMa t)).add ((hIf k).1 t)),
    ?_,hZ0,?_,?_⟩
  · filter_upwards [hY.continuous,hMc,(hIf k).2.2.1] with ω hy hm hi
    exact (((continuous_apply i).comp hy).sub hm).add hi
  · intro T
    obtain ⟨H,hH,hI⟩ := (hIf k).2.2.2.2 T
    refine ⟨H,hH,?_⟩
    filter_upwards [hY.equation i T,hM0,hI0,hI] with ω he hm hi hit
    change Y T ω i-Y 0 ω i-_ = M T ω at he
    change M 0 ω = 0 at hm
    change I k 0 ω = 0 at hi
    dsimp only [Z]
    linarith only [he,hm,hi,hit]
  · filter_upwards [hchar] with ω hc T hb t ht
    dsimp only [Z]
    rw [← hc T k hb t ht]
    ring

end MatrixBMDrift
