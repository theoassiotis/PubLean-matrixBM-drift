module
public import MatrixBMDrift.AppendixAGlobalConditionedOptionalSampling

/-! # Actual local physical gauge martingales from finite tensor cutoffs -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

theorem appendix_martingale_fintype_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (c : ι → ℝ) (M : ι → Time → Ω → ℝ) (hM : ∀ i, Martingale (M i) ℱ P) :
    Martingale (fun t w => ∑ i, c i * M i t w) ℱ P := by
  classical
  have hs (S : Finset ι) : Martingale (fun t w => ∑ i ∈ S, c i * M i t w) ℱ P := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using martingale_const ℱ P (0 : ℝ)
    | @insert i S hi ih =>
      rw [show (fun t w => ∑ k ∈ insert i S, c k*M k t w) =
          ((c i) • M i + fun t w => ∑ k ∈ S, c k*M k t w) by
        funext t w
        simp only [Finset.sum_insert hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]]
      exact ((hM i).smul (c i)).add ih
  exact hs Finset.univ

/-- A genuine globally defined continuous martingale coincides with the
physical running-weight tensor compensator through the joint compact exit.
Every scalar cutoff and each martingale identity is constructed from hD. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixPhysicalWeightedTensor_local_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let q := appendixCompactExit K observe T
    ∃ M : Time → EnsemblePath n → ℝ,
      Martingale M (appendixObservationFiltration n) P ∧
      (∀ w, Continuous (fun t => M t w)) ∧
      (∀ᵐ w ∂P, ∀ t ≤ q w, M t w = appendixPhysicalWeightedTensorCompensator D rate x f t w) := by
  dsimp only
  classical
  let P := independentLaw (fun i => D.paths (rate i)) x
  let q := appendixCompactExit K observe T
  have hx : ∀ i, x i ∈ D.interval := (hKreg hxK).1
  let := independentLaw_isProbabilityMeasure hD hr hx
  let L := fun σ i => Classical.choice
    (hD.exists_appendixGaugeTensor_localizations rate l u hr hlu hseg f hf σ i)
  let F := fun σ i => (L σ i).test
  let G := fun σ i => diffusionGenerator D.a
    (wideDrift D.a D.b (D.eigenfunction (rate i))) (F σ i)
  let c := fun σ : Equiv.Perm (Fin n) => (↑(Equiv.Perm.sign σ) : ℝ)
  let N := fun t w => ∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorCompensator (F σ) (G σ) t w
  let M := fun t w => N t w / survivalQuotient D rate x
  have hGc (σ) (i) : Continuous (G σ i) :=
    continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
      (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn (L σ i).smooth (L σ i).support
  have hNM : Martingale N (appendixObservationFiltration n) P :=
    appendix_martingale_fintype_sum P (appendixObservationFiltration n) c _ (fun σ =>
      hD.appendixIndependent_tensor_test_martingale rate x hr hx (F σ)
        (fun i => (L σ i).smooth) (fun i => (L σ i).compact) (fun i => (L σ i).support))
  have hMM : Martingale M (appendixObservationFiltration n) P := by
    rw [show M = (survivalQuotient D rate x)⁻¹ • N by
      funext t w
      simp only [M,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]]
    exact hNM.smul (survivalQuotient D rate x)⁻¹
  have hNc (w : EnsemblePath n) : Continuous (fun t => N t w) :=
    continuous_finsetSum _ (fun σ _ => continuous_const.mul
      (continuous_appendixTensorCompensator_path (F σ) (G σ) (fun i => (L σ i).smooth.continuous) (hGc σ) w))
  refine ⟨M,hMM,fun w => (hNc w).div_const _,?_⟩
  filter_upwards [independentLaw_ae_start hD hr hx] with w hw t ht
  have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
    (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
  have htest (y : Row n) (hy : y ∈ K) :
      (∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorTest (F σ) y) =
        survivalQuotient D rate y * appendixTensorTest f y :=
    (appendixGaugeTensor_localization_germ D rate l u f L y (hKbox y hy)).eq_of_nhds
  have hgen (y : Row n) (hy : y ∈ K) :
      (∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorGenerator (F σ) (G σ) y) =
        survivalQuotient D rate y * appendixSingularTensorGenerator D rate f y :=
    (appendixGaugeTensor_localized_generator D rate l u f L y (hKbox y hy)).trans
      (hD.appendixGaugeTensor_generator_conjugation rate hr f hf y (hKreg hy))
  have hN : N t w = appendixGaugeWeightedTensorCompensator D rate f t w := by
    dsimp only [N]
    rw [appendixTensorCompensator_sum c F G (fun σ i => (L σ i).smooth.continuous) hGc]
    rw [htest _ (hstay t ht),htest _ (hstay 0 bot_le)]
    unfold appendixGaugeWeightedTensorCompensator
    congr 1
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le t.coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    exact hgen _ (hstay _ (hrt.trans ht))
  dsimp only [M]
  rw [hN]
  exact (appendixPhysicalWeightedTensorCompensator_eq_on_prefix D rate x f t w
    (fun s hs => hKch (hstay s (hs.trans ht)))).symm

/-- Every earlier stopped-history event sees the actual physical weighted
compensator identity between any two bounded chart-prefix stopping times. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_physicalWeightedTensor_optional_setIntegral
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T : Time) (q₀ q₁ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (hqK : ∀ w, q₁ w ≤ appendixCompactExit K observe T w)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[hq₀.measurableSpace] A) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    Integrable (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q₀ w) w) P ∧
      Integrable (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q₁ w) w) P ∧
      (∫ w in A, appendixPhysicalWeightedTensorCompensator D rate x f (q₀ w) w ∂P) =
        ∫ w in A, appendixPhysicalWeightedTensorCompensator D rate x f (q₁ w) w ∂P := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let := independentLaw_isProbabilityMeasure hD hr (hKreg hxK).1
  obtain ⟨M,hM,hMc,hMe⟩ := hD.exists_appendixPhysicalWeightedTensor_local_martingale rate x l u hr hlu hseg
    K hK hxK hKbox hKreg hKch f hf T
  obtain ⟨hi₀,hi₁,he⟩ := appendix_continuous_martingale_optional_setIntegral P (appendixObservationFiltration n)
    M hM (ae_of_all _ hMc) q₀ q₁ hq₀ hq₁ hqq T (fun w => (hqK w).trans (appendixCompactExit_le K observe T w)) A hA
  have he₀ := hMe.mono (fun w hw => hw (q₀ w) ((hqq w).trans (hqK w)))
  have he₁ := hMe.mono (fun w hw => hw (q₁ w) (hqK w))
  refine ⟨hi₀.congr he₀,hi₁.congr he₁,?_⟩
  exact (setIntegral_congr_ae (hq₀.measurableSpace_le A hA) (he₀.mono (fun _ h _ => h))).symm.trans
    (he.trans (setIntegral_congr_ae (hq₀.measurableSpace_le A hA) (he₁.mono (fun _ h _ => h))))

end MatrixBMDrift
