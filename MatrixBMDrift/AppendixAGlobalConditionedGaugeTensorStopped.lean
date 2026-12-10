module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorGenerator

/-! # Actual stopped gauge-times-tensor equations on compact row charts -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A finite sum of tensor compensators is the compensator of the actual sum
of the state tensors, with its sum-of-factor generator. -/
theorem appendixTensorCompensator_sum {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → ℝ) (F G : ι → Fin n → ℝ → ℝ)
    (hF : ∀ k i, Continuous (F k i)) (hG : ∀ k i, Continuous (G k i))
    (t : Time) (w : EnsemblePath n) :
    (∑ k, c k * appendixTensorCompensator (F k) (G k) t w) =
      (∑ k, c k * appendixTensorTest (F k) (observe t w)) -
      (∑ k, c k * appendixTensorTest (F k) (observe 0 w)) -
        ∫ r in (0 : ℝ)..(t : ℝ), ∑ k, c k * appendixTensorGenerator (F k) (G k) (observe r.toNNReal w) := by
  classical
  have hi (k : ι) : IntervalIntegrable (fun r : ℝ =>
      c k * appendixTensorGenerator (F k) (G k) (observe r.toNNReal w)) volume 0 t :=
    (continuous_const.mul ((continuous_appendixTensorGenerator (F k) (G k) (hF k) (hG k)).comp
      (continuous_pi (fun i => (w i).property.comp continuous_real_toNNReal)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  simp only [appendixTensorCompensator,mul_sub,Finset.sum_sub_distrib,intervalIntegral.integral_const_mul]

/-- The literal gauge-times-tensor test, compensated by the actual independent
wide row generator. -/
def appendixGaugeTensorCompensator {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (f : Fin n → ℝ → ℝ) (t : Time) (w : EnsemblePath n) : ℝ :=
  survivalQuotient D rate (observe t w) * appendixTensorTest f (observe t w) -
    survivalQuotient D rate (observe 0 w) * appendixTensorTest f (observe 0 w) -
      ∫ r in (0 : ℝ)..(t : ℝ), appendixWideRowGenerator D.a D.b D.eigenfunction rate
        (fun y => survivalQuotient D rate y * appendixTensorTest f y) (observe r.toNNReal w)

/-- Genuine scalar compact cutoffs and the independently established tensor
martingales prove the local gauge-times-test equation under the actual law.
The test factors themselves need only be smooth: localization is constructed,
not postulated, and the exit includes the terminal chart boundary. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_gauge_tensor_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let q := appendixCompactExit K observe T
    Integrable (fun w => appendixGaugeTensorCompensator D rate f (q w) w) P ∧
      (∫ w, appendixGaugeTensorCompensator D rate f (q w) w ∂P) = 0 := by
  dsimp only
  classical
  let P := independentLaw (fun i => D.paths (rate i)) x
  let q := appendixCompactExit K observe T
  have hx : ∀ i, x i ∈ D.interval := fun i => hseg i (hKbox x hxK i)
  let := independentLaw_isProbabilityMeasure hD hr hx
  let L := fun σ i => Classical.choice
    (hD.exists_appendixGaugeTensor_localizations rate l u hr hlu hseg f hf σ i)
  let F := fun σ i => (L σ i).test
  let G := fun σ i => diffusionGenerator D.a
    (wideDrift D.a D.b (D.eigenfunction (rate i))) (F σ i)
  let c := fun σ : Equiv.Perm (Fin n) => (↑(Equiv.Perm.sign σ) : ℝ)
  have hGc (σ) (i) : Continuous (G σ i) :=
    continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
      (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn (L σ i).smooth (L σ i).support
  have hmean (σ : Equiv.Perm (Fin n)) :
      Integrable (fun w => appendixTensorCompensator (F σ) (G σ) (q w) w) P ∧
        (∫ w, appendixTensorCompensator (F σ) (G σ) (q w) w ∂P) = 0 :=
    hD.appendixIndependent_stopped_tensor_test_mean rate x hr hx (F σ)
      (fun i => (L σ i).smooth) (fun i => (L σ i).compact) (fun i => (L σ i).support) K T
  let Z := fun w => ∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorCompensator (F σ) (G σ) (q w) w
  have hZi : Integrable Z P := integrable_finsetSum _ (fun σ _ => (hmean σ).1.const_mul (c σ))
  have hZe : (∫ w, Z w ∂P) = 0 := by
    rw [integral_finsetSum _ (fun σ _ => (hmean σ).1.const_mul (c σ))]
    simp only [integral_const_mul,(hmean _).2,mul_zero,Finset.sum_const_zero]
  have heq : Z =ᵐ[P] (fun w => appendixGaugeTensorCompensator D rate f (q w) w) := by
    filter_upwards [independentLaw_ae_start hD hr hx] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have htest (y : Row n) (hy : y ∈ K) :
        (∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorTest (F σ) y) =
          survivalQuotient D rate y * appendixTensorTest f y :=
      (appendixGaugeTensor_localization_germ D rate l u f L y (hKbox y hy)).eq_of_nhds
    have hgen (y : Row n) (hy : y ∈ K) :
        (∑ σ : Equiv.Perm (Fin n), c σ * appendixTensorGenerator (F σ) (G σ) y) =
          appendixWideRowGenerator D.a D.b D.eigenfunction rate
            (fun z => survivalQuotient D rate z * appendixTensorTest f z) y :=
      appendixGaugeTensor_localized_generator D rate l u f L y (hKbox y hy)
    change (∑ σ, c σ * appendixTensorCompensator (F σ) (G σ) (q w) w) = _
    rw [appendixTensorCompensator_sum c F G (fun σ i => (L σ i).smooth.continuous) hGc]
    rw [htest _ (hstay _ le_rfl),htest _ (hstay (0 : Time) bot_le)]
    unfold appendixGaugeTensorCompensator
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (q w).coe_nonneg] at hr
    have hrt : r.toNNReal ≤ q w := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    exact hgen _ (hstay _ hrt)
  exact ⟨hZi.congr heq,(integral_congr_ae heq).symm.trans hZe⟩

end MatrixBMDrift
