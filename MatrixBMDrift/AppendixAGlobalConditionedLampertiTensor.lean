module

public import MatrixBMDrift.AppendixAGlobalConditionedLampertiPath
public import MatrixBMDrift.AppendixAGlobalConditionedComplexTensorGenerator
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorCutoffs

/-! The normalized exponential tensor and its exact singular generator. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped NNReal ENNReal Topology BigOperators

namespace MatrixBMDrift

/-- Smooth bounded global representatives of the physical characteristic tests
on the chosen local coordinate intervals. -/
theorem DiffusionFamily.IsAdmissible.exists_appendix_lampertiExponential_localizations
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (x θ l u : Row n)
    (hx : x ∈ orderedIn D.interval n) (hlu : ∀ i, l i ≤ u i)
    (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval) :
    ∃ f : Fin n → ℝ → ℂ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) ∧
      (∀ i z, ‖f i z‖ = 1) ∧
      (∀ i z, z ∈ Icc (l i) (u i) → f i =ᶠ[𝓝 z] appendixLampertiExponential D.a (x i) (θ i)) := by
  let g i := Classical.choice (exists_appendixScalarLocalization D.isOpen_interval (hlu i) (hseg i)
    _ (hD.appendix_lampertiPrimitive_smooth (x i) (hx.1 i)))
  let f (i : Fin n) (z : ℝ) := Complex.exp (((θ i * (g i).test z : ℝ) : ℂ) * Complex.I)
  refine ⟨f,fun i => ?_,fun i z => ?_, fun i z hz => ?_⟩
  · unfold f
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (g i).smooth)).mul contDiff_const).cexp
  · simp [f,Complex.norm_exp,Complex.mul_re]
  · filter_upwards [(g i).local_eq z hz] with w hw
    simp only [f,appendixLampertiExponential,hw]

/-- The physical Lamperti characteristic tensor has the expected generator
on any chart where the scalar factors have the physical germs. -/
theorem DiffusionFamily.IsAdmissible.appendix_lampertiTensor_generator
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ} (rate x θ y : Row n)
    (hx : x ∈ orderedIn D.interval n) (hy : y ∈ orderedIn D.interval n)
    (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, f i =ᶠ[𝓝 (y i)] appendixLampertiExponential D.a (x i) (θ i)) :
    appendixComplexSingularTensorGenerator D rate f y =
      (-(↑((∑ i, θ i ^ 2) / 2 : ℝ) : ℂ) +
        ((∑ i, θ i * appendixLampertiDrift D rate x y i : ℝ) : ℂ) * Complex.I) *
      ∏ i, f i (y i) := by
  classical
  unfold appendixComplexSingularTensorGenerator
  have he (i : Fin n) :
      (D.a (y i) : ℂ) * iteratedDeriv 2 (f i) (y i) +
        (appendixSingularDrift D rate y i : ℂ) * deriv (f i) (y i) =
      (-(θ i ^ 2 / 2 : ℝ) + ((θ i * appendixLampertiDrift D rate x y i : ℝ) : ℂ) * Complex.I) *
        f i (y i) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 (hf i), (hf i).deriv_eq, (hf i).eq_of_nhds]
    exact hD.appendix_lampertiExponential_generator (θ i) (appendixSingularDrift D rate y i) (hx.1 i) (hy.1 i)
  simp_rw [he]
  have hprod (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, f j (y j)) * f i (y i) = ∏ j, f j (y j) :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  calc
    _ = ∑ i, ((-(θ i ^ 2 / 2 : ℝ) : ℂ) +
        ((θ i * appendixLampertiDrift D rate x y i : ℝ) : ℂ) * Complex.I) * ∏ j, f j (y j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hprod i]
      ring
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]

/-- The tensor at a chart point is the exponential of its full real
Lamperti linear projection. -/
theorem appendix_lampertiTensor_value
    {D : DiffusionFamily} {n : ℕ} (x θ y : Row n) (f : Fin n → ℝ → ℂ)
    (hf : ∀ i, f i =ᶠ[𝓝 (y i)] appendixLampertiExponential D.a (x i) (θ i)) :
    (∏ i, f i (y i)) =
      Complex.exp (((∑ i, θ i * scalarLampertiPrimitive D.a (x i) (y i) : ℝ) : ℂ) * Complex.I) := by
  simp_rw [fun i => (hf i).eq_of_nhds,appendixLampertiExponential,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

end MatrixBMDrift
