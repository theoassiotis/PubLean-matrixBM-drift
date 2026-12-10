module
public import MatrixBMDrift.AppendixAGlobalExitConsistency

/-! # Same-basis compact-chart consistency with actual Itô equations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

/-- The same compact chart produces the same stopped path and the same actual
exit clock for any two bounded extensions agreeing on that chart. -/
theorem appendix_compact_extensions_consistent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (b₁ σ₁ b₂ σ₂ : Row n → Row n)
    (hb₂ : Continuous b₂) (hσ₂ : Continuous σ₂)
    (C₁ C₂ : ℝ≥0) (hC₁ : ∀ x i, ‖σ₁ x i‖ ≤ (C₁:ℝ))
    (hC₂ : ∀ x i, ‖σ₂ x i‖ ≤ (C₂:ℝ))
    (Lb Lσ : ℝ≥0) (hbL : ∀ i, LipschitzWith Lb (fun x => b₁ x i))
    (hσL : ∀ i, LipschitzWith Lσ (fun x => σ₁ x i))
    (K : Set (Row n)) (hK : IsCompact K) (hbEq : EqOn b₂ b₁ K) (hσEq : EqOn σ₂ σ₁ K)
    (ξ : Ω → Row n) (hξK : ∀ᵐ ω ∂P, ξ ω ∈ K) (X Y : Time → Ω → Row n)
    (hX : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b₁ σ₁ ξ X)
    (hY : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b₂ σ₂ ξ Y) (T : Time) :
    ∀ᵐ ω ∂P, appendixCompactExit K X T ω = appendixCompactExit K Y T ω ∧
      ∀ s ≤ appendixCompactExit K X T ω, X s ω = Y s ω := by
  let f := fun t ω => min (Metric.infDist (X t ω) Kᶜ) (Metric.infDist (Y t ω) Kᶜ)
  have hfa : StronglyAdapted ℱ f := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((Metric.continuous_infDist_pt Kᶜ).comp_stronglyMeasurable (hX.1 t)).prodMk
        ((Metric.continuous_infDist_pt Kᶜ).comp_stronglyMeasurable (hY.1 t)))
  have hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω) := by
    filter_upwards [hX.2.1,hY.2.1] with ω hx hy
    exact ((Metric.continuous_infDist_pt Kᶜ).comp hx).min ((Metric.continuous_infDist_pt Kᶜ).comp hy)
  have hstay : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, X s ω ∈ K ∧ Y s ω ∈ K := by
    filter_upwards [hX.2.1,hY.2.1,hX.2.2.2.1,hY.2.2.2.1,hξK] with ω hx hy hx0 hy0 hξ s hs
    rw [appendix_boundedExit_min] at hs
    exact ⟨appendixCompactExit_prefix K hK.isClosed X T ω hx (hx0 ▸ hξ) s (hs.trans (min_le_left _ _)),
      appendixCompactExit_prefix K hK.isClosed Y T ω hy (hy0 ▸ hξ) s (hs.trans (min_le_right _ _))⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Row n => x) K)
  have hbound : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω, ∀ i,
      ‖X s ω i‖ ≤ (C.toNNReal:ℝ) ∧ ‖Y s ω i‖ ≤ (C.toNNReal:ℝ) := by
    filter_upwards [hstay] with ω hω s hs i
    exact ⟨((norm_le_pi_norm _ i).trans (hC _ (hω s hs).1)).trans (Real.le_coe_toNNReal C),
      ((norm_le_pi_norm _ i).trans (hC _ (hω s hs).2)).trans (Real.le_coe_toNNReal C)⟩
  have hcoeff : ∀ᵐ ω ∂P, ∀ s ≤ boundedClosedExitTime f T ω,
      b₁ (X s ω) = b₁ (X s ω) ∧ b₂ (Y s ω) = b₁ (Y s ω) ∧
      σ₁ (X s ω) = σ₁ (X s ω) ∧ σ₂ (Y s ω) = σ₁ (Y s ω) := by
    filter_upwards [hstay] with ω hω s hs
    exact ⟨rfl,hbEq (hω s hs).2,rfl,hσEq (hω s hs).2⟩
  have he := appendix_actual_stopped_uniqueness B hB ℱ hBa hind b₁ σ₁ b₂ σ₂ b₁ σ₁
    (continuous_pi (fun i => (hbL i).continuous)) hb₂
    (continuous_pi (fun i => (hσL i).continuous)) hσ₂ C₁ C₂ hC₁ hC₂ Lb Lσ hbL hσL
    ξ X Y hX hY f hfa hfc T C.toNNReal hbound hcoeff
  filter_upwards [he,hX.2.1,hY.2.1] with ω he hx hy
  apply appendixCompactExit_eq_and_prefix K X Y T ω hx hy
  intro s hs
  apply he s
  rw [appendix_boundedExit_min]
  exact hs

end MatrixBMDrift
