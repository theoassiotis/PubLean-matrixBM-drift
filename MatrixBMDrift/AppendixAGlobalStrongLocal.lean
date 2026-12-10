module
public import MatrixBMDrift.AppendixAGlobalNoiseConsistency

/-! # A strongly adapted same-basis local solution obtained by exact gluing -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Both glued state and glued canonical noise are strongly adapted in the
original filtration. Their entire prefixes equal actual compact strong
solutions, and their original-coefficient equation holds before lifetime. -/
theorem appendix_adapted_glued_local_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : ℕ → Set (Row n)} {ξ : Ω → Row n}
    (S : ∀ k, AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ (K k) ξ)
    (hK : ∀ k, IsClosed (K k)) (hmono : Monotone K) (hξK : ∀ k, ∀ᵐ ω ∂P, ξ ω ∈ K k)
    (hcons : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (S k).Y (k+1) ω, (S k).Y t ω = (S l).Y t ω) :
    let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
    let Y := appendixAdaptedGluedPath K (fun k => (S k).Y)
    let I := appendixAdaptedChartProcess K (fun k => (S k).Y) (fun k => (S k).J)
    StronglyAdapted ℱ Y ∧ StronglyAdapted ℱ I ∧
    ∀ᵐ ω ∂P,
      (∀ t : Time, (t:ℝ≥0∞) < appendixLifetime τ ω →
        ContinuousAt (fun s => Y s ω) t ∧ ContinuousAt (fun s => I s ω) t) ∧
      ∀ T : Time, (T:ℝ≥0∞) < appendixLifetime τ ω → ∃ k, T < τ k ω ∧
        (∀ s ≤ T, Y s ω = (S k).Y s ω ∧ I s ω = (S k).J s ω ∧
          (S k).Y s ω ∈ K k ∧ (S k).σ (Y s ω) = σ₀ (Y s ω)) ∧
        ∀ i, Y T ω i = ξ ω i + (∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (Y r.toNNReal ω) i)+I T ω i := by
  dsimp only
  let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
  let Y := appendixAdaptedGluedPath K (fun k => (S k).Y)
  let I := appendixAdaptedChartProcess K (fun k => (S k).Y) (fun k => (S k).J)
  refine ⟨appendixAdaptedGluedPath_stronglyAdapted ℱ K _ (fun k => (S k).solution.1),
    appendixAdaptedChartProcess_stronglyAdapted ℱ K _ _ (fun k => (S k).solution.1) (fun k => (S k).J_adapted),?_⟩
  have hJcons := appendix_chart_integrals_consistent S hK hmono hξK hcons
  have hYe := appendixAdaptedGluedPath_indistinguishable K _ (fun k => (S k).solution.2.1) hcons
  have hIe := appendixAdaptedChartProcess_indistinguishable K _ _ (fun k => (S k).solution.2.1) hJcons
  have hraw := appendix_glued_local_equation S hK hξK hcons
  have hJc := ae_all_iff.mpr (fun k => (S k).J_continuous)
  filter_upwards [hYe,hIe,hraw,hJcons,hJc] with ω hy hi hr hjcons hjc
  have hYfun : (fun t => Y t ω) = fun t => appendixGluedPath (fun k => (S k).Y) τ t ω := funext hy
  have hIfun : (fun t => I t ω) = fun t => appendixGluedPath (fun k => (S k).J) τ t ω := funext hi
  refine ⟨?_,?_⟩
  · intro t ht
    constructor
    · rw [hYfun]
      exact hr.1 t ht
    · rw [hIfun]
      exact appendixGluedPath_continuousAt _ τ ω hjcons hjc t ht
  · intro T hT
    obtain ⟨k,hk,hprefix,heq⟩ := hr.2 T hT
    have hIprefix := appendixGluedPath_prefix (fun k => (S k).J) τ ω hjcons k T hk
    refine ⟨k,hk,?_,?_⟩
    · intro s hs
      refine ⟨(hy s).trans (hprefix s hs).1,(hi s).trans (hIprefix s hs),(hprefix s hs).2.1,?_⟩
      rw [hy s]
      exact (hprefix s hs).2.2
    · intro i
      rw [hy T,hi T,hIprefix T le_rfl]
      have hint : (∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (Y r.toNNReal ω) i) =
          ∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (appendixGluedPath (fun k => (S k).Y) τ r.toNNReal ω) i := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r _
        exact congrArg (fun x => b₀ x i) (hy r.toNNReal)
      rw [hint]
      exact heq i

end MatrixBMDrift
