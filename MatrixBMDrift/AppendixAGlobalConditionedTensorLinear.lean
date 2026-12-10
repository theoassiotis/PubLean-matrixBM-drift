module
public import MatrixBMDrift.AppendixAGlobalConditionedLocalSmoothTensor

/-! # Finite real linear combinations of local smooth tensor generator tests -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The explicit canonical finite real tensor-test combination. -/
def appendixCanonicalStoppedTensorCombination {ι : Type*} [Fintype ι] {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (c : ι → ℝ) (f : ι → Fin n → ℝ → ℝ)
    (K : Set (Row n)) (T : Time) (t : Time) (w : EnsemblePath n) : ℝ :=
  ∑ i, c i * appendixCanonicalStoppedTensorCompensator D rate x (f i) K T t w

/-- The literal finite real combination, with no off-support modification. -/
def appendixStoppedSingularTensorCombination {ι : Type*} [Fintype ι] {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (c : ι → ℝ) (f : ι → Fin n → ℝ → ℝ)
    (K : Set (Row n)) (T : Time) (t : Time) (w : EnsemblePath n) : ℝ :=
  ∑ i, c i * appendixStoppedSingularTensorCompensator D rate x (f i) K T t w

/-- Every finite real linear combination of interval-smooth scalar tensor
compensators is an actual continuous stopped martingale in the full row
history under eternal conditioning. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_localSmooth_tensor_sum_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Fin n → ℝ → ℝ)
    (hf : ∀ k i, ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f k i) D.interval) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCombination D rate x c f K T) (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedTensorCombination D rate x c f K T t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCombination D rate x c f K T t w =
        appendixStoppedSingularTensorCombination D rate x c f K T t w) := by
  dsimp only
  classical
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  have hM (k) := hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch (f k) (hf k) T
  refine ⟨appendix_martingale_fintype_sum Q (appendixObservationFiltration n) c _ (fun k => (hM k).1),?_,?_⟩
  · intro w
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul ((hM k).2.1 w))
  · have hstart : ∀ᵐ w ∂Q, observe 0 w = x :=
      (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
    filter_upwards [hstart] with w hw t
    unfold appendixCanonicalStoppedTensorCombination appendixStoppedSingularTensorCombination
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact indicator_of_mem (show w ∈ {w : EnsemblePath n | observe 0 w = x} from hw)
      (appendixStoppedSingularTensorCompensator D rate x (f k) K T t)

/-- Literal finite tensor combinations have integrability and exact identities
on every event of the deterministic natural row history. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_localSmooth_tensor_sum_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Fin n → ℝ → ℝ)
    (hf : ∀ k i, ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f k i) D.interval)
    (T s t : Time) (hst : s ≤ t) (A : Set (EnsemblePath n)) (hA : MeasurableSet[naturalPast observe s] A) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let U := appendixStoppedSingularTensorCombination D rate x c f K T
    Integrable (U s) Q ∧ Integrable (U t) Q ∧
      (∫ w in A, U s w ∂Q) = ∫ w in A, U t w ∂Q := by
  dsimp only
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  obtain ⟨hM,_,hEq⟩ := hD.appendixConditioned_stopped_localSmooth_tensor_sum_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch c f hf T
  have hs := hEq.mono (fun w hw => hw s)
  have ht := hEq.mono (fun w hw => hw t)
  refine ⟨(hM.integrable s).congr hs,(hM.integrable t).congr ht,?_⟩
  exact (setIntegral_congr_ae (naturalPast_observe_le s A hA) (hs.mono (fun _ h _ => h))).symm.trans
    ((hM.setIntegral_eq hst hA).trans
      (setIntegral_congr_ae (naturalPast_observe_le s A hA) (ht.mono (fun _ h _ => h))))

end MatrixBMDrift
