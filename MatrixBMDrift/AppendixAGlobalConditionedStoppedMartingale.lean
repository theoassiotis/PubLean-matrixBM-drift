module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorOptional

/-! # Actual conditioned stopped tensor martingales in the full row history -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The chart-local tensor generator identity is a genuine martingale in the
full original natural observation filtration under the actual conditioned law.
The generator extension is used only off the stopped chart. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_tensor_chart_stopped_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (CF : ℝ) (hCF : ∀ y, ‖appendixTensorTest f y‖ ≤ CF)
    (G H : Row n → ℝ) (hG : Continuous G) (hH : Continuous H)
    (CG CH : ℝ) (hCG : ∀ y, ‖G y‖ ≤ CG) (hCH : ∀ y, ‖H y‖ ≤ CH)
    (heG : EqOn G (appendixSingularTensorGenerator D rate f) K)
    (heH : ∀ y ∈ K, H y = survivalQuotient D rate y / survivalQuotient D rate x)
    (T : Time) :
    Martingale (appendixStoppedRowTestCompensator (appendixTensorTest f) G x (appendixCompactExit K observe T))
      (appendixObservationFiltration n)
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)) := by
  classical
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let ℱ := appendixObservationFiltration n
  let q := appendixCompactExit K observe T
  let U := appendixRowTestCompensator (appendixTensorTest f) G x
  let M := appendixStoppedRowTestCompensator (appendixTensorTest f) G x q
  let τ := fun t w => min (q w) t
  have hq := appendixCompactExit_isStoppingTime K T
  have hτ (t) : IsStoppingTime ℱ (fun w => (τ t w : WithTop Time)) := by
    simpa only [τ,WithTop.coe_min] using hq.min_const t
  have hτq (t) (w) : τ t w ≤ q w := min_le_left _ _
  have hMτ (t : Time) (w : EnsemblePath n) : M t w = U (τ t w) w := by
    simp only [M,U,appendixStoppedRowTestCompensator,τ,min_comm]
  have hFc := continuous_appendixTensorTest f (fun i => (hf i).continuous)
  let := independentLaw_isProbabilityMeasure hD hr (hKch hxK).1
  let := hD.appendixConditioned_probability hAO rate horder hr x (hKch hxK)
  have ha : StronglyAdapted ℱ M := stronglyAdapted_appendixStoppedRowTestCompensator _ G x hFc hG q hq
  have hi (t) : Integrable (M t) Q := by
    have hh := (hD.appendixConditioned_tensor_chart_optional hAO rate horder hr x l u hlu hseg K hK hxK
      hKbox hKreg hKch f hf CF hCF G H hG hH CG CH hCG hCH heG heH T (τ t) (τ t)
        (hτ t) (hτ t) (fun _ => le_rfl) (hτq t) univ MeasurableSet.univ).1
    have hh2 : Integrable (fun w => U (τ t w) w) Q := hh
    have heval : (fun w => U (τ t w) w) = M t := funext (fun w => (hMτ t w).symm)
    rwa [heval] at hh2
  have hhistory (s t : Time) (hst : s ≤ t) (A : Set (EnsemblePath n))
      (hA : MeasurableSet[ℱ s] A) : (∫ w in A, M s w ∂Q) = ∫ w in A, M t w ∂Q := by
    let B := A ∩ {w | s < q w}
    have hB₀ := appendix_surviving_history_event ℱ q hq s A hA
    have hB : MeasurableSet[(hτ s).measurableSpace] B := by
      apply (hτ s).measurableSet B |>.mpr
      obtain ⟨hBm,hBr⟩ := (hq.min_const s).measurableSet B |>.mp hB₀
      refine ⟨hBm,fun r => ?_⟩
      simpa only [τ,WithTop.coe_min] using hBr r
    have hAm := ℱ.le s A hA
    have hBm := (hτ s).measurableSpace_le B hB
    have hBE := (hD.appendixConditioned_tensor_chart_optional hAO rate horder hr x l u hlu hseg K hK hxK
      hKbox hKreg hKch f hf CF hCF G H hG hH CG CH hCG hCH heG heH T (τ s) (τ t)
        (hτ s) (hτ t) (fun w => min_le_min_left _ hst) (hτq t) B hB).2.2
    have hBE' : (∫ w in B, M s w ∂Q) = ∫ w in B, M t w ∂Q := by
      simpa only [M,U,appendixStoppedRowTestCompensator,τ,min_comm,Q,P] using hBE
    have hind : A.indicator (fun w => M s w-M t w) = B.indicator (fun w => M s w-M t w) := by
      funext w
      by_cases hwA : w ∈ A
      · by_cases hsq : s < q w
        · have hwB : w ∈ B := ⟨hwA,hsq⟩
          simp only [indicator_of_mem hwA,indicator_of_mem hwB]
        · have hqs : q w ≤ s := le_of_not_gt hsq
          have hqt : q w ≤ t := hqs.trans hst
          have hwB : w ∉ B := fun h => hsq h.2
          simp only [indicator_of_mem hwA,indicator_of_notMem hwB,M,
            appendixStoppedRowTestCompensator,min_eq_right hqs,min_eq_right hqt,sub_self]
      · have hwB : w ∉ B := fun h => hwA h.1
        simp only [indicator_of_notMem hwA,indicator_of_notMem hwB]
    have hz : (∫ w in A, M s w-M t w ∂Q) = 0 := by
      rw [← integral_indicator hAm,hind,integral_indicator hBm,
        integral_sub (hi s).integrableOn (hi t).integrableOn,hBE',sub_self]
    rw [integral_sub (hi s).integrableOn (hi t).integrableOn] at hz
    exact sub_eq_zero.mp hz
  refine ⟨ha,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) _ (ha s).aestronglyMeasurable
  intro A hA _
  exact hhistory s t hst A hA

/-- The actual conditioned law has a continuous full-history martingale version
of the literal stopped equation-(50) tensor compensator. All chart extensions
are constructed; no weighted martingale assumption remains. -/
theorem DiffusionFamily.IsAdmissible.exists_appendixConditioned_stopped_tensor_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval)
    let q := appendixCompactExit K observe T
    ∃ M : Time → EnsemblePath n → ℝ,
      Martingale M (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => M t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, M t w = appendixRowTestCompensator (appendixTensorTest f)
        (appendixSingularTensorGenerator D rate f) x (min t (q w)) w) := by
  dsimp only
  classical
  let P := independentLaw (fun i => D.paths (rate i)) x
  let Q := ProbabilityTheory.cond P (noCollision D.interval)
  let q := appendixCompactExit K observe T
  have hb (i) : ∃ C : ℝ, ∀ z, ‖f i z‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((hcompact i).isCompact_range (hf i).continuous).isBounded.exists_norm_le
    exact ⟨C,fun z => hC _ (mem_range_self z)⟩
  choose C hC using hb
  obtain ⟨G,hG,⟨CG,hCG⟩,heG⟩ := appendix_exists_bounded_continuous_extension K hK
    (appendixSingularTensorGenerator D rate f)
      ((hD.appendixSingularTensorGenerator_continuousOn rate hr f hf).mono hKreg)
  obtain ⟨H,hH,⟨CH,hCH⟩,heH⟩ := appendix_exists_bounded_continuous_extension K hK
    (fun y => survivalQuotient D rate y / survivalQuotient D rate x)
      (((hD.survivalQuotient_continuousOn_regular rate hr).mono hKreg).div_const _)
  let M := appendixStoppedRowTestCompensator (appendixTensorTest f) G x q
  have hM := hD.appendixConditioned_tensor_chart_stopped_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch f hf (∏ i, C i) (norm_appendixTensorTest_le f C hC)
      G H hG hH CG CH hCG hCH heG heH T
  refine ⟨M,hM,fun w => (continuous_appendixRowTestCompensator_path _ G x
    (continuous_appendixTensorTest f (fun i => (hf i).continuous)) hG w).comp (continuous_id.min continuous_const),?_⟩
  have hstartQ : ∀ᵐ w ∂Q, observe 0 w = x :=
    (independentLaw_ae_start hD hr (hKch hxK).1).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [hstartQ] with w hw t
  have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
    (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
  unfold M appendixStoppedRowTestCompensator appendixRowTestCompensator
  congr 1
  apply intervalIntegral.integral_congr
  intro r hrr
  rw [uIcc_of_le (min t (q w)).coe_nonneg] at hrr
  have hrt : r.toNNReal ≤ q w := by
    have hh : r.toNNReal ≤ min t (q w) := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrr.2
    exact hh.trans (min_le_right t (q w))
  exact heG (hstay _ hrt)

end MatrixBMDrift
