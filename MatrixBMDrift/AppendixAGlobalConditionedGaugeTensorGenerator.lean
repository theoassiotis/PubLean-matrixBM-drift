module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorCutoffs

/-! # Literal row generators for localized finite gauge tensors -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The local wide row generator depends only on coordinate germs. -/
theorem appendixWideRowGenerator_congr_germs {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (F G : Row n → ℝ) (y : Row n)
    (he : ∀ i, (fun z => F (Function.update y i z)) =ᶠ[𝓝 (y i)]
      (fun z => G (Function.update y i z))) :
    appendixWideRowGenerator D.a D.b D.eigenfunction rate F y =
      appendixWideRowGenerator D.a D.b D.eigenfunction rate G y := by
  apply Finset.sum_congr rfl
  intro i _
  unfold diffusionGenerator
  rw [(he i).iteratedDeriv_eq 2,(he i).deriv_eq]

/-- The scalar generator commutes with a genuine finite smooth sum. -/
theorem diffusionGenerator_finset_sum {ι : Type*} (s : Finset ι)
    (a b : ℝ → ℝ) (F : ι → ℝ → ℝ) (x : ℝ)
    (hF : ∀ k ∈ s, ContDiffAt ℝ 2 (F k) x) :
    diffusionGenerator a b (fun z => ∑ k ∈ s, F k z) x =
      ∑ k ∈ s, diffusionGenerator a b (F k) x := by
  unfold diffusionGenerator
  rw [iteratedDeriv_fun_sum hF,deriv_fun_sum (fun k hk => (hF k hk).differentiableAt (by norm_num))]
  simp only [Finset.sum_add_distrib,Finset.mul_sum]

/-- Finite signed tensor sums have exactly the sum of their tensor generators. -/
theorem appendixWideRowGenerator_tensor_sum {ι : Type*} [Fintype ι] {n : ℕ}
    (D : DiffusionFamily) (rate : Row n) (c : ι → ℝ)
    (F : ι → Fin n → ℝ → ℝ)
    (hF : ∀ k i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (F k i)) (y : Row n) :
    appendixWideRowGenerator D.a D.b D.eigenfunction rate
      (fun z => ∑ k, c k * appendixTensorTest (F k) z) y =
      ∑ k, c k * appendixTensorGenerator (F k) (fun i => diffusionGenerator D.a
        (wideDrift D.a D.b (D.eigenfunction (rate i))) (F k i)) y := by
  classical
  unfold appendixWideRowGenerator appendixTensorGenerator
  simp only [appendixTensorTest_update]
  have hscalar (i : Fin n) : diffusionGenerator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i)))
      (fun z => ∑ k, c k * ((∏ j ∈ Finset.univ.erase i, F k j (y j))*F k i z)) (y i) =
        ∑ k, c k * ((∏ j ∈ Finset.univ.erase i, F k j (y j))*
          diffusionGenerator D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (F k i) (y i)) := by
    rw [diffusionGenerator_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [← mul_assoc,diffusionGenerator_const_mul]
    · intro k _
      exact contDiffAt_const.mul (contDiffAt_const.mul ((hF k i).of_le (by simp)).contDiffAt)
  simp_rw [hscalar,Finset.mul_sum]
  exact Finset.sum_comm

/-- A finite family of genuine scalar localizations has exactly the gauge-times-
tensor germ on the closed coordinate chart, including its boundary. -/
theorem appendixGaugeTensor_localization_germ {n : ℕ} (D : DiffusionFamily)
    (rate l u : Row n) (f : Fin n → ℝ → ℝ)
    (L : (σ : Equiv.Perm (Fin n)) → (i : Fin n) → AppendixScalarLocalization D.interval
      (l i) (u i) (fun z => appendixGaugeTensorFactor D rate σ i z * f i z))
    (y : Row n) (hy : ∀ i, y i ∈ Icc (l i) (u i)) :
    (fun z => ∑ σ : Equiv.Perm (Fin n), (↑(Equiv.Perm.sign σ) : ℝ) *
      appendixTensorTest (fun i => (L σ i).test) z) =ᶠ[𝓝 y]
        (fun z => survivalQuotient D rate z * appendixTensorTest f z) := by
  classical
  have he : ∀ᶠ z in 𝓝 y, ∀ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      (L σ i).test (z i) = appendixGaugeTensorFactor D rate σ i (z i) * f i (z i) := by
    apply Filter.eventually_all.mpr
    intro σ
    apply Filter.eventually_all.mpr
    intro i
    exact ((L σ i).local_eq _ (hy i)).comp_tendsto (continuous_apply i).continuousAt.tendsto
  filter_upwards [he] with z hz
  rw [survivalQuotient_mul_tensor_eq_sum]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  exact Finset.prod_congr rfl (fun i _ => hz σ i)

/-- The actual localized sum generator is the wide generator of the literal
physical gauge times the test tensor on every point of the chart. -/
theorem appendixGaugeTensor_localized_generator {n : ℕ} (D : DiffusionFamily)
    (rate l u : Row n) (f : Fin n → ℝ → ℝ)
    (L : (σ : Equiv.Perm (Fin n)) → (i : Fin n) → AppendixScalarLocalization D.interval
      (l i) (u i) (fun z => appendixGaugeTensorFactor D rate σ i z * f i z))
    (y : Row n) (hy : ∀ i, y i ∈ Icc (l i) (u i)) :
    (∑ σ : Equiv.Perm (Fin n), (↑(Equiv.Perm.sign σ) : ℝ) *
      appendixTensorGenerator (fun i => (L σ i).test) (fun i => diffusionGenerator D.a
        (wideDrift D.a D.b (D.eigenfunction (rate i))) (L σ i).test) y) =
      appendixWideRowGenerator D.a D.b D.eigenfunction rate
        (fun z => survivalQuotient D rate z * appendixTensorTest f z) y := by
  rw [← appendixWideRowGenerator_tensor_sum D rate _ _ (fun σ i => (L σ i).smooth)]
  apply appendixWideRowGenerator_congr_germs
  intro i
  exact (appendixGaugeTensor_localization_germ D rate l u f L y hy).comp_tendsto
    (by simpa only [Function.update_eq_self] using (hasDerivAt_update y i (y i)).continuousAt.tendsto)

end MatrixBMDrift
