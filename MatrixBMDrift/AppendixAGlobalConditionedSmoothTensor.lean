module
public import MatrixBMDrift.AppendixAGlobalConditionedGeneratorHistory

/-! # Smooth local tensor tests, including coordinate products -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Scalar germ localizations preserve the full tensor germ on a coordinate chart. -/
theorem appendixTensor_localization_germ {n : ℕ} {I : Set ℝ} (l u : Row n)
    (f : Fin n → ℝ → ℝ)
    (L : (i : Fin n) → AppendixScalarLocalization I (l i) (u i) (f i))
    (y : Row n) (hy : ∀ i, y i ∈ Icc (l i) (u i)) :
    appendixTensorTest (fun i => (L i).test) =ᶠ[𝓝 y] appendixTensorTest f := by
  have he : ∀ᶠ z in 𝓝 y, ∀ i : Fin n, (L i).test (z i) = f i (z i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((L i).local_eq _ (hy i)).comp_tendsto (continuous_apply i).continuousAt.tendsto
  filter_upwards [he] with z hz
  exact Finset.prod_congr rfl (fun i _ => hz i)

/-- The literal singular row generator depends only on the full tensor germ. -/
theorem appendixSingularTensorGenerator_congr_germ {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (f g : Fin n → ℝ → ℝ) (y : Row n)
    (he : appendixTensorTest f =ᶠ[𝓝 y] appendixTensorTest g) :
    appendixSingularTensorGenerator D rate f y = appendixSingularTensorGenerator D rate g y := by
  unfold appendixSingularTensorGenerator
  apply Finset.sum_congr rfl
  intro i _
  have hc := he.comp_tendsto (by simpa only [Function.update_eq_self] using
    (hasDerivAt_update y i (y i)).continuousAt.tendsto)
  simp only [Function.comp_def] at hc
  unfold appendixPartial appendixSecondPartial
  rw [hc.iteratedDeriv_eq 2,hc.deriv_eq]

/-- Genuine scalar cutoffs preserve the entire canonical stopped compensator,
not just its expectation, on a closed row chart. -/
theorem appendixCanonicalStoppedTensorCompensator_localization {n : ℕ}
    (D : DiffusionFamily) (rate x l u : Row n) (K : Set (Row n)) (hK : IsClosed K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (f : Fin n → ℝ → ℝ)
    (L : (i : Fin n) → AppendixScalarLocalization D.interval (l i) (u i) (f i)) (T : Time) :
    appendixCanonicalStoppedTensorCompensator D rate x (fun i => (L i).test) K T =
      appendixCanonicalStoppedTensorCompensator D rate x f K T := by
  classical
  let q := appendixCompactExit K observe T
  have htest (y : Row n) (hy : y ∈ K) : appendixTensorTest (fun i => (L i).test) y = appendixTensorTest f y :=
    (appendixTensor_localization_germ l u f L y (hKbox y hy)).eq_of_nhds
  have hgen (y : Row n) (hy : y ∈ K) : appendixSingularTensorGenerator D rate (fun i => (L i).test) y =
      appendixSingularTensorGenerator D rate f y :=
    appendixSingularTensorGenerator_congr_germ D rate _ f y (appendixTensor_localization_germ l u f L y (hKbox y hy))
  funext t w
  by_cases hw : observe 0 w = x
  · have hstay := appendixCompactExit_prefix K hK observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have hwE : w ∈ {w : EnsemblePath n | observe 0 w = x} := hw
    simp only [appendixCanonicalStoppedTensorCompensator,indicator_of_mem hwE,
      appendixStoppedSingularTensorCompensator,appendixStoppedRowTestCompensator,appendixRowTestCompensator]
    rw [htest _ (hstay _ (min_le_right t (q w))),htest x hxK]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hrr
    rw [uIcc_of_le (min t (q w)).coe_nonneg] at hrr
    have hrt : r.toNNReal ≤ q w := by
      have hh : r.toNNReal ≤ min t (q w) := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
      exact hh.trans (min_le_right t (q w))
    exact hgen _ (hstay _ hrt)
  · have hwE : w ∉ {w : EnsemblePath n | observe 0 w = x} := hw
    simp only [appendixCanonicalStoppedTensorCompensator,indicator_of_notMem hwE]

/-- Every globally smooth scalar tensor is an actual stopped martingale test
on compact charts. The necessary compact scalar cutoffs are constructed from
its germs, so the original tests need not be globally bounded or compactly supported. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_smooth_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCompensator D rate x f K T) (appendixObservationFiltration n) Q ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x f K T t w =
        appendixStoppedSingularTensorCompensator D rate x f K T t w) := by
  dsimp only
  classical
  let L := fun i => Classical.choice (exists_appendixScalarLocalization D.isOpen_interval
    (hlu i) (hseg i) (f i) (hf i).contDiffOn)
  obtain ⟨hM,_⟩ := hD.appendixConditioned_stopped_tensor_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch (fun i => (L i).test) (fun i => (L i).smooth) (fun i => (L i).compact) T
  have hloc := appendixCanonicalStoppedTensorCompensator_localization D rate x l u K hK.isClosed hxK hKbox f L T
  refine ⟨hloc ▸ hM,?_⟩
  have hstart : ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [hstart] with w hw t
  exact indicator_of_mem (show w ∈ {w : EnsemblePath n | observe 0 w = x} from hw)
    (appendixStoppedSingularTensorCompensator D rate x f K T t)

/-- The literal smooth tensor compensator has full deterministic-history
martingale identities under the actual conditioned law. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_smooth_tensor_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T s t : Time) (hst : s ≤ t) (A : Set (EnsemblePath n)) (hA : MeasurableSet[naturalPast observe s] A) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let U := appendixStoppedSingularTensorCompensator D rate x f K T
    Integrable (U s) Q ∧ Integrable (U t) Q ∧
      (∫ w in A, U s w ∂Q) = ∫ w in A, U t w ∂Q := by
  dsimp only
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  obtain ⟨hM,hEq⟩ := hD.appendixConditioned_stopped_smooth_tensor_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch f hf T
  have hs := hEq.mono (fun w hw => hw s)
  have ht := hEq.mono (fun w hw => hw t)
  refine ⟨(hM.integrable s).congr hs,(hM.integrable t).congr ht,?_⟩
  exact (setIntegral_congr_ae (naturalPast_observe_le s A hA) (hs.mono (fun _ h _ => h))).symm.trans
    ((hM.setIntegral_eq hst hA).trans
      (setIntegral_congr_ae (naturalPast_observe_le s A hA) (ht.mono (fun _ h _ => h))))

end MatrixBMDrift
