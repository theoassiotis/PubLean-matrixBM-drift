module
public import MatrixBMDrift.AppendixAGlobalConditionedStoppedMartingale

/-! # Literal equation-(50) tensor martingales on the actual conditioned path law -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The literal stopped singular-generator tensor compensator. -/
def appendixStoppedSingularTensorCompensator {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (f : Fin n → ℝ → ℝ) (K : Set (Row n)) (T : Time) : Time → EnsemblePath n → ℝ :=
  appendixStoppedRowTestCompensator (appendixTensorTest f) (appendixSingularTensorGenerator D rate f)
    x (appendixCompactExit K observe T)

/-- A canonical everywhere measurable version: paths outside the deterministic
initial-state event are assigned zero. That event has actual conditioned
probability one, so this agrees with the literal process for all times a.s. -/
def appendixCanonicalStoppedTensorCompensator {n : ℕ} (D : DiffusionFamily) (rate x : Row n)
    (f : Fin n → ℝ → ℝ) (K : Set (Row n)) (T : Time) (t : Time) : EnsemblePath n → ℝ :=
  {w | observe 0 w = x}.indicator (appendixStoppedSingularTensorCompensator D rate x f K T t)

/-- The canonical version of the literal stopped tensor compensator is adapted
in the uncompleted original observation filtration, using actual chart extensions. -/
theorem DiffusionFamily.IsAdmissible.stronglyAdapted_appendixCanonicalStoppedTensorCompensator
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate : Row n) (hr : ∀ i, 0 ≤ rate i) (x : Row n)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K) (hKreg : K ⊆ appendixRegularDomain D rate)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i)) (T : Time) :
    StronglyAdapted (appendixObservationFiltration n) (appendixCanonicalStoppedTensorCompensator D rate x f K T) := by
  classical
  obtain ⟨G,hG,_,heG⟩ := appendix_exists_bounded_continuous_extension K hK
    (appendixSingularTensorGenerator D rate f)
      ((hD.appendixSingularTensorGenerator_continuousOn rate hr f hf).mono hKreg)
  let q := appendixCompactExit K observe T
  let E := {w : EnsemblePath n | observe 0 w = x}
  have hE (t : Time) : MeasurableSet[naturalPast observe t] E :=
    measurableSet_eq_fun (measurable_observe_naturalPast (bot_le : (0 : Time) ≤ t)) measurable_const
  have ha := stronglyAdapted_appendixStoppedRowTestCompensator (appendixTensorTest f) G x
    (continuous_appendixTensorTest f (fun i => (hf i).continuous)) hG q (appendixCompactExit_isStoppingTime K T)
  intro t
  have heq : appendixCanonicalStoppedTensorCompensator D rate x f K T t =
      E.indicator (appendixStoppedRowTestCompensator (appendixTensorTest f) G x q t) := by
    funext w
    by_cases hw : w ∈ E
    · have hstart : observe 0 w = x := hw
      have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
        (continuous_pi (fun i => (w i).property)) (hstart ▸ hxK)
      simp only [appendixCanonicalStoppedTensorCompensator,show {w | observe 0 w = x} = E from rfl,
        indicator_of_mem hw,appendixStoppedSingularTensorCompensator,
        appendixStoppedRowTestCompensator,appendixRowTestCompensator]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hrr
      rw [uIcc_of_le (min t (q w)).coe_nonneg] at hrr
      have hrt : r.toNNReal ≤ q w := by
        have hh : r.toNNReal ≤ min t (q w) := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
        exact hh.trans (min_le_right t (q w))
      exact (heG (hstay _ hrt)).symm
    · simp only [appendixCanonicalStoppedTensorCompensator,show {w | observe 0 w = x} = E from rfl,
        indicator_of_notMem hw]
  rw [heq]
  exact (ha t).indicator (hE t)

/-- Every compact smooth scalar tensor gives a genuine stopped martingale
under the actual eternally conditioned law and the full original natural row
history. The version is explicit and equals the literal compensator a.s. for all times. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCompensator D rate x f K T) (appendixObservationFiltration n) Q ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x f K T t w =
        appendixStoppedSingularTensorCompensator D rate x f K T t w) := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  obtain ⟨M,hM,_,hMe⟩ := hD.exists_appendixConditioned_stopped_tensor_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch f hf hcompact T
  have hstart : ∀ᵐ w ∂Q, observe 0 w = x :=
    (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  have hcanon : ∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x f K T t w =
      appendixStoppedSingularTensorCompensator D rate x f K T t w := by
    filter_upwards [hstart] with w hw t
    exact indicator_of_mem (show w ∈ {w : EnsemblePath n | observe 0 w = x} from hw) (appendixStoppedSingularTensorCompensator D rate x f K T t)
  refine ⟨hM.congr (hD.stronglyAdapted_appendixCanonicalStoppedTensorCompensator rate hr x K hK hxK hKreg f hf T)
    (fun t => ?_),hcanon⟩
  filter_upwards [hMe,hcanon] with w hm hc
  exact (hm t).trans (hc t).symm

/-- The literal stopped compensator itself has exact set-integral identities
on every deterministic natural-history event of the actual conditioned law. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_tensor_generator_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (T s t : Time) (hst : s ≤ t)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[naturalPast observe s] A) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let U := appendixStoppedSingularTensorCompensator D rate x f K T
    Integrable (U s) Q ∧ Integrable (U t) Q ∧
      (∫ w in A, U s w ∂Q) = ∫ w in A, U t w ∂Q := by
  dsimp only
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  obtain ⟨hM,hEq⟩ := hD.appendixConditioned_stopped_tensor_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch f hf hcompact T
  have hs := hEq.mono (fun w hw => hw s)
  have ht := hEq.mono (fun w hw => hw t)
  refine ⟨(hM.integrable s).congr hs,(hM.integrable t).congr ht,?_⟩
  exact (setIntegral_congr_ae (naturalPast_observe_le s A hA) (hs.mono (fun _ h _ => h))).symm.trans
    ((hM.setIntegral_eq hst hA).trans
      (setIntegral_congr_ae (naturalPast_observe_le s A hA) (ht.mono (fun _ h _ => h))))

/-- The literal equation-(50) compensator has event-wise optional sampling
between arbitrary ordered bounded stopping times before the compact chart exit. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_tensor_generator_optional_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (T : Time)
    (q₀ q₁ : EnsemblePath n → Time)
    (hq₀ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₀ w : WithTop Time)))
    (hq₁ : IsStoppingTime (appendixObservationFiltration n) (fun w => (q₁ w : WithTop Time)))
    (hqq : ∀ w, q₀ w ≤ q₁ w) (hqK : ∀ w, q₁ w ≤ appendixCompactExit K observe T w)
    (A : Set (EnsemblePath n)) (hA : MeasurableSet[hq₀.measurableSpace] A) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let U := appendixRowTestCompensator (appendixTensorTest f) (appendixSingularTensorGenerator D rate f) x
    Integrable (fun w => U (q₀ w) w) Q ∧ Integrable (fun w => U (q₁ w) w) Q ∧
      (∫ w in A, U (q₀ w) w ∂Q) = ∫ w in A, U (q₁ w) w ∂Q := by
  dsimp only
  let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  obtain ⟨M,hM,hMc,hEq⟩ := hD.exists_appendixConditioned_stopped_tensor_martingale hAO rate horder hr x l u hlu hseg
    K hK hxK hKbox hKreg hKch f hf hcompact T
  obtain ⟨hi₀,hi₁,he⟩ := appendix_continuous_martingale_optional_setIntegral Q (appendixObservationFiltration n)
    M hM (ae_of_all _ hMc) q₀ q₁ hq₀ hq₁ hqq T
      (fun w => (hqK w).trans (appendixCompactExit_le K observe T w)) A hA
  have he₀ := hEq.mono (fun w hw => by simpa only [min_eq_left ((hqq w).trans (hqK w))] using hw (q₀ w))
  have he₁ := hEq.mono (fun w hw => by simpa only [min_eq_left (hqK w)] using hw (q₁ w))
  refine ⟨hi₀.congr he₀,hi₁.congr he₁,?_⟩
  exact (setIntegral_congr_ae (hq₀.measurableSpace_le A hA) (he₀.mono (fun _ h _ => h))).symm.trans
    (he.trans (setIntegral_congr_ae (hq₀.measurableSpace_le A hA) (he₁.mono (fun _ h _ => h))))

end MatrixBMDrift
