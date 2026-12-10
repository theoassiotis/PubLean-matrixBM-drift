module
public import MatrixBMDrift.AppendixAGlobalPathGluing

/-! # The exact original equation on every prefix of the glued lifetime -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- Gluing actual compact systems gives a continuous path on its lifetime and
the exact original drift equation there. The noise is the retained genuine
canonical integral from any chart containing the prefix. This result does not
assert that the lifetime is infinite or introduce a new stochastic integral. -/
theorem appendix_glued_local_equation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {B : Fin n → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {ℱ : Filtration Time mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {b₀ σ₀ : Row n → Row n} {K : ℕ → Set (Row n)} {ξ : Ω → Row n}
    (S : ∀ k, AppendixChartSystem B hB ℱ hBa hind b₀ σ₀ (K k) ξ)
    (hK : ∀ k, IsClosed (K k)) (hξK : ∀ k, ∀ᵐ ω ∂P, ξ ω ∈ K k)
    (hcons : ∀ᵐ ω ∂P, ∀ k l : ℕ, k ≤ l →
      ∀ t ≤ appendixCompactExit (K k) (S k).Y (k+1) ω, (S k).Y t ω = (S l).Y t ω) :
    let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
    let Y := appendixGluedPath (fun k => (S k).Y) τ
    ∀ᵐ ω ∂P,
      (∀ t : Time, (t:ℝ≥0∞) < appendixLifetime τ ω → ContinuousAt (fun s => Y s ω) t) ∧
      ∀ T : Time, (T:ℝ≥0∞) < appendixLifetime τ ω → ∃ k, T < τ k ω ∧
        (∀ s ≤ T, Y s ω = (S k).Y s ω ∧ (S k).Y s ω ∈ K k ∧
          (S k).σ (Y s ω) = σ₀ (Y s ω)) ∧
        ∀ i, Y T ω i = ξ ω i + (∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (Y r.toNNReal ω) i)+(S k).J T ω i := by
  dsimp only
  let τ := fun k => appendixCompactExit (K k) (S k).Y (k+1)
  let Y := appendixGluedPath (fun k => (S k).Y) τ
  have hcont := ae_all_iff.mpr (fun k => (S k).solution.2.1)
  have hinit := ae_all_iff.mpr (fun k => (S k).solution.2.2.2.1)
  have hstart := ae_all_iff.mpr hξK
  have heq := ae_all_iff.mpr (fun k => (S k).prefix_equation)
  filter_upwards [hcons,hcont,hinit,hstart,heq] with ω hc hcontinuous hi hs he
  refine ⟨fun t ht => appendixGluedPath_continuousAt _ τ ω hc hcontinuous t ht,?_⟩
  intro T hT
  obtain ⟨k,hk⟩ := (lt_appendixLifetime_iff τ ω T).mp hT
  have hp := appendixGluedPath_prefix (fun k => (S k).Y) τ ω hc k T hk
  have hstay := appendixCompactExit_prefix (K k) (hK k) (S k).Y (k+1) ω (hcontinuous k) ((hi k) ▸ hs k)
  have hmem (s : Time) (hsT : s ≤ T) := hstay s (hsT.trans hk.le)
  refine ⟨k,hk,(fun s hsT => ⟨hp s hsT,hmem s hsT,?_⟩),?_⟩
  · rw [hp s hsT]
    exact (S k).σ_eq (hmem s hsT)
  · intro i
    rw [hp T le_rfl]
    have hint : (∫ r in Ioc (0:ℝ) (T:ℝ), b₀ (Y r.toNNReal ω) i) =
        ∫ r in Ioc (0:ℝ) (T:ℝ), b₀ ((S k).Y r.toNNReal ω) i := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact congrArg (fun x => b₀ x i) (hp r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))
    rw [hint]
    exact he k T hmem i

end MatrixBMDrift
