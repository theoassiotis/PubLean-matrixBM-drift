module
public import MatrixBMDrift.AppendixAGlobalMaximalUniqueness
public import LaguerreEvolution.Internal.ContinuousVectorItoFormula
public import LaguerreEvolution.Internal.FiniteDriverItoSum

/-! # Actual C² test martingales for compact Appendix-A SDE extensions -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
namespace MatrixBMDrift

def appendixItoGenerator {n : ℕ} (b σ : Row n → Row n) (f : Row n → ℝ) (x : Row n) : ℝ :=
  (∑ i, vectorPartial f i x * b x i)+(1/2:ℝ)*(∑ i, vectorSecondPartial f i i x*(σ x i)^2)

/-- The vector test martingale is constructed from the actual independent
Brownian drivers and canonical compact-solution integrals. -/
theorem appendixStrongSolution_testIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (b σ : Row n → Row n) (hb : Continuous b) (hσ : Continuous σ)
    (Cσ : ℝ≥0) (hCσ : ∀ x i, ‖σ x i‖ ≤ (Cσ:ℝ)) (ξ : Ω → Row n) (X : Time → Ω → Row n)
    (hX : IsAppendixDiagonalStrongSolution B hB ℱ hBa hind b σ ξ X)
    (f : Row n → ℝ) (hf : ContDiff ℝ 2 f) (C₁ C₂ : ℝ≥0)
    (h₁ : ∀ x i, ‖vectorPartial f i x‖ ≤ (C₁:ℝ))
    (h₂ : ∀ x i j, ‖vectorSecondPartial f i j x‖ ≤ (C₂:ℝ)) :
    ∃ M : Time → Ω → ℝ, StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (∀ T, ∫ ω, M T ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, ∀ T, f (X T ω)-f (X 0 ω) = M T ω+
        ∫ r in Ioc (0:ℝ) (T:ℝ), appendixItoGenerator b σ f (X r.toNNReal ω) := by
  let A := fun t ω => b (X t ω)
  let N := fun t ω => σ (X t ω)
  have ha (i : Fin n) : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => A r.toNNReal ω i) volume s t := by
    filter_upwards [hX.2.1] with ω hc s t
    exact ((((continuous_apply i).comp (hb.comp hc)).comp continuous_real_toNNReal).intervalIntegrable s t)
  have hNa (i) : StronglyAdapted ℱ (fun t ω => N t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hσ.comp_stronglyMeasurable (hX.1 t))
  have hNc (i) : ∀ᵐ ω ∂P, Continuous (fun t => N t ω i) :=
    hX.2.1.mono (fun _ hc => (continuous_apply i).comp (hσ.comp hc))
  obtain ⟨I,hI,hF⟩ := vector_ito_C2_bounded_continuous B hB ℱ hBa hind hcross hjoint
    X A N hX.1 hX.2.1 ha hNa hNc (fun _ => Cσ) (fun i => ae_of_all _ (fun ω t => hCσ _ i))
    hX.2.2.2.2 f hf C₁ C₂ (ae_of_all _ (fun ω t i => h₁ _ i))
      (ae_of_all _ (fun ω t i j => h₂ _ i j))
  let M := finiteItoDriverSum I Finset.univ
  have hMm : Martingale M ℱ P := finiteItoDriverSum_martingale ℱ I (fun i => (hI i).2.1) _
  have hMa : StronglyAdapted ℱ M := hMm.stronglyAdapted
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := finiteItoDriverSum_continuous I (fun i => (hI i).2.2.1) _
  have hM0 : M 0 =ᵐ[P] (fun _ => 0) := by
    have hz (i : Fin n) : I i 0 =ᵐ[P] (fun _ => 0) := by
      obtain ⟨H,hH,he⟩ := (hI i).2.2.2.2 0
      exact he.trans (ito_terminal_cutoff_zero (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) _ H hH)
    filter_upwards [ae_all_iff.mpr hz] with ω hω
    simp only [M,finiteItoDriverSum,Finset.sum_apply,hω,Finset.sum_const_zero]
  have hmean (T) : ∫ ω, M T ω ∂P = 0 := by
    have hm := hMm.setIntegral_eq (show (0:Time) ≤ T from bot_le) (s := univ) MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.symm.trans ((integral_congr_ae hM0).trans (integral_zero Ω ℝ))
  refine ⟨M,hMa,hMm,hMc,finiteItoDriverSum_memLp_two I (fun i => (hI i).2.2.2.1) _,hmean,?_⟩
  filter_upwards [hF,hX.2.1] with ω hω hc T
  let D := fun i (r : ℝ) => vectorPartial f i (X r.toNNReal ω)*A r.toNNReal ω i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (X r.toNNReal ω)*N r.toNNReal ω i^2
  have hD (i : Fin n) : IntegrableOn (D i) (Ioc (0:ℝ) (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((vectorPartial_continuous f hf i).comp hc).mul ((continuous_apply i).comp (hb.comp hc))).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hQ (i : Fin n) : IntegrableOn (Q i) (Ioc (0:ℝ) (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((vectorSecondPartial_continuous f hf i i).comp hc).mul (((continuous_apply i).comp (hσ.comp hc)).pow 2)).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have he := hω T
  have hDs := integrable_finsetSum Finset.univ (fun i _ => hD i)
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  change _ = (∑ i, I i T ω)+(∑ i, ∫ r in Ioc (0:ℝ) (T:ℝ), D i r)+(1/2:ℝ)*(∑ i, ∫ r in Ioc (0:ℝ) (T:ℝ), Q i r) at he
  simp only [M,finiteItoDriverSum,Finset.sum_apply]
  change _ = (∑ i, I i T ω)+∫ r in Ioc (0:ℝ) (T:ℝ), (∑ i,D i r)+(1/2:ℝ)*(∑ i,Q i r)
  rw [integral_add hDs (hQs.const_mul _),integral_const_mul,
    integral_finsetSum _ (fun i _ => hD i),integral_finsetSum _ (fun i _ => hQ i)]
  simpa only [add_assoc] using he

end MatrixBMDrift
