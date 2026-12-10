module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorStopped

/-! # Stopped physical gauge equations with equation-(50)'s generator -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Equation (50)'s literal singular generator on a tensor state test. -/
def appendixSingularTensorGenerator {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (f : Fin n → ℝ → ℝ) (y : Row n) : ℝ :=
  ∑ i, (D.a (y i) * appendixSecondPartial (appendixTensorTest f) i y +
    appendixSingularDrift D rate y i * appendixPartial (appendixTensorTest f) i y)



theorem DiffusionFamily.IsAdmissible.appendixGaugeTensor_generator_conjugation
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (y : Row n) (hy : y ∈ appendixRegularDomain D rate) :
    appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun z => survivalQuotient D rate z * appendixTensorTest f z) y =
        survivalQuotient D rate y * appendixSingularTensorGenerator D rate f y := by
  have ht (i : Fin n) : ContDiffAt ℝ 2
      (fun z => appendixTensorTest f (Function.update y i z)) (y i) := by
    simp only [appendixTensorTest_update]
    exact contDiffAt_const.mul ((hf i).of_le (by simp)).contDiffAt
  have hq : survivalQuotient D rate y ≠ 0 := div_ne_zero hy.2
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ((hD.2 _ (hr i)).2.2.1 _ (hy.1 i)).ne'))
  have h := hD.appendixA_wide_generator_formula rate y hr hy.1 hy.2 (appendixTensorTest f) ht
  change appendixWideRowGenerator D.a D.b D.eigenfunction rate
    (fun z => survivalQuotient D rate z * appendixTensorTest f z) y /
      survivalQuotient D rate y = appendixSingularTensorGenerator D rate f y at h
  exact (div_eq_iff hq).mp h |>.trans (mul_comm _ _)

/-- The precise local physical weighted test equation under the independent
law, with the actual equation-(50) generator inside the time integral. -/
def appendixGaugeWeightedTensorCompensator {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (f : Fin n → ℝ → ℝ) (t : Time) (w : EnsemblePath n) : ℝ :=
  survivalQuotient D rate (observe t w) * appendixTensorTest f (observe t w) -
    survivalQuotient D rate (observe 0 w) * appendixTensorTest f (observe 0 w) -
      ∫ r in (0 : ℝ)..(t : ℝ), survivalQuotient D rate (observe r.toNNReal w) *
        appendixSingularTensorGenerator D rate f (observe r.toNNReal w)

/-- On a genuine compact chart in the determinant's regular set, the stopped
physical gauge-times-test equation has the literal singular generator. This
is proved under the actual independent path law from the scalar martingale
problems and compact scalar cutoffs. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_gauge_weighted_tensor_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let q := appendixCompactExit K observe T
    Integrable (fun w => appendixGaugeWeightedTensorCompensator D rate f (q w) w) P ∧
      (∫ w, appendixGaugeWeightedTensorCompensator D rate f (q w) w ∂P) = 0 := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let q := appendixCompactExit K observe T
  have hx : ∀ i, x i ∈ D.interval := (hKreg hxK).1
  obtain ⟨hi,he⟩ := hD.appendixIndependent_stopped_gauge_tensor_mean rate x l u hr hlu hseg
    K hK hxK hKbox f hf T
  have heq : (fun w => appendixGaugeTensorCompensator D rate f (q w) w) =ᵐ[P]
      (fun w => appendixGaugeWeightedTensorCompensator D rate f (q w) w) := by
    filter_upwards [independentLaw_ae_start hD hr hx] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    unfold appendixGaugeTensorCompensator appendixGaugeWeightedTensorCompensator
    congr 1
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le (q w).coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ q w := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    exact hD.appendixGaugeTensor_generator_conjugation rate hr f hf _ (hKreg (hstay _ hrt))
  exact ⟨hi.congr heq,(integral_congr_ae heq).symm.trans he⟩

end MatrixBMDrift
