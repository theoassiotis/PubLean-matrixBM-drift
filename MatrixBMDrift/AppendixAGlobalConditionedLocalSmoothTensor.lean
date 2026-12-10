module
public import MatrixBMDrift.AppendixAGlobalConditionedSmoothTensor

/-! # Local C∞ tensor tests in the actual conditioned stopped martingale problem -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The explicit canonical stopped compensator has continuous trajectories
for every canonical ensemble path. Outside its initial-state event it is zero. -/
theorem DiffusionFamily.IsAdmissible.continuous_appendixCanonicalStoppedTensorCompensator_path
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (x : Row n)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K) (hKreg : K ⊆ appendixRegularDomain D rate)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) (T : Time)
    (w : EnsemblePath n) : Continuous (fun t => appendixCanonicalStoppedTensorCompensator D rate x f K T t w) := by
  classical
  obtain ⟨G,hG,_,heG⟩ := appendix_exists_bounded_continuous_extension K hK
    (appendixSingularTensorGenerator D rate f)
      ((hD.appendixSingularTensorGenerator_continuousOn rate hr f hf).mono hKreg)
  let q := appendixCompactExit K observe T
  by_cases hw : observe 0 w = x
  · have hwE : w ∈ {w : EnsemblePath n | observe 0 w = x} := hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    have heval : (fun t => appendixCanonicalStoppedTensorCompensator D rate x f K T t w) =
        (fun t => appendixStoppedRowTestCompensator (appendixTensorTest f) G x q t w) := by
      funext t
      simp only [appendixCanonicalStoppedTensorCompensator,indicator_of_mem hwE,
        appendixStoppedSingularTensorCompensator,appendixStoppedRowTestCompensator,appendixRowTestCompensator]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hrr
      rw [uIcc_of_le (min t (q w)).coe_nonneg] at hrr
      have hrt : r.toNNReal ≤ q w := by
        have hh : r.toNNReal ≤ min t (q w) := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
        exact hh.trans (min_le_right t (q w))
      exact (heG (hstay _ hrt)).symm
    rw [heval]
    exact (continuous_appendixRowTestCompensator_path _ G x
      (continuous_appendixTensorTest f (fun i => (hf i).continuous)) hG w).comp (continuous_id.min continuous_const)
  · have hwE : w ∉ {w : EnsemblePath n | observe 0 w = x} := hw
    simp only [appendixCanonicalStoppedTensorCompensator,indicator_of_notMem hwE]
    exact continuous_const

/-- Local C∞ regularity on the scalar state interval suffices for actual
conditioned stopped tensor martingales. Genuine compact scalar tests preserve
each original germ on the chart, even when the given functions are singular
or nonmeasurable outside the state interval. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_localSmooth_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i) D.interval) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCompensator D rate x f K T) (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedTensorCompensator D rate x f K T t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x f K T t w =
        appendixStoppedSingularTensorCompensator D rate x f K T t w) := by
  dsimp only
  classical
  let L := fun i => Classical.choice (exists_appendixScalarLocalization D.isOpen_interval
    (hlu i) (hseg i) (f i) (hf i))
  obtain ⟨hM,_⟩ := hD.appendixConditioned_stopped_tensor_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch (fun i => (L i).test) (fun i => (L i).smooth) (fun i => (L i).compact) T
  have hc := hD.continuous_appendixCanonicalStoppedTensorCompensator_path rate hr x K hK hxK hKreg
    (fun i => (L i).test) (fun i => (L i).smooth) T
  have hloc := appendixCanonicalStoppedTensorCompensator_localization D rate x l u K hK.isClosed hxK hKbox f L T
  refine ⟨hloc ▸ hM,hloc ▸ hc,?_⟩
  have hstart : ∀ᵐ w ∂ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [hstart] with w hw t
  exact indicator_of_mem (show w ∈ {w : EnsemblePath n | observe 0 w = x} from hw)
    (appendixStoppedSingularTensorCompensator D rate x f K T t)

/-- Literal local-smooth tensor tests have full natural-history martingale
identities under actual conditioning. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_localSmooth_tensor_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i) D.interval)
    (T s t : Time) (hst : s ≤ t) (A : Set (EnsemblePath n)) (hA : MeasurableSet[naturalPast observe s] A) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let U := appendixStoppedSingularTensorCompensator D rate x f K T
    Integrable (U s) Q ∧ Integrable (U t) Q ∧
      (∫ w in A, U s w ∂Q) = ∫ w in A, U t w ∂Q := by
  dsimp only
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  obtain ⟨hM,_,hEq⟩ := hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch f hf T
  have hs := hEq.mono (fun w hw => hw s)
  have ht := hEq.mono (fun w hw => hw t)
  refine ⟨(hM.integrable s).congr hs,(hM.integrable t).congr ht,?_⟩
  exact (setIntegral_congr_ae (naturalPast_observe_le s A hA) (hs.mono (fun _ h _ => h))).symm.trans
    ((hM.setIntegral_eq hst hA).trans
      (setIntegral_congr_ae (naturalPast_observe_le s A hA) (ht.mono (fun _ h _ => h))))

end MatrixBMDrift
