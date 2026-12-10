module
public import MatrixBMDrift.AppendixAGlobalConditionedTensor

/-! # Full row-history martingales for genuine compact tensor tests -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The actual coupled tensor generator-test compensator is a martingale on
all events of the natural row history, obtained by extending the independently
proved deterministic rectangle identities. -/
theorem independent_tensor_martingale {n : ℕ}
    (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (a b f : Fin n → ℝ → ℝ)
    (hM : ∀ i, HasDiffusionTestMartingaleIdentities (μ i) (a i) (b i) (f i))
    (hf : ∀ i, Continuous (f i)) (hG : ∀ i, Continuous (diffusionGenerator (a i) (b i) (f i)))
    (C B : Fin n → ℝ) (hC : ∀ i x, ‖f i x‖ ≤ C i)
    (hB : ∀ i x, ‖diffusionGenerator (a i) (b i) (f i) x‖ ≤ B i) :
    Martingale (appendixTensorCompensator f (fun i => diffusionGenerator (a i) (b i) (f i)))
      (appendixObservationFiltration n) (Measure.pi μ) := by
  classical
  let G := fun i => diffusionGenerator (a i) (b i) (f i)
  let U := appendixTensorCompensator f G
  have hi (t) : Integrable (U t) (Measure.pi μ) :=
    integrable_appendixTensorCompensator μ f G hf hG C B hC hB t
  have ha : StronglyAdapted (appendixObservationFiltration n) U := fun t =>
    (measurable_appendixTensorCompensator f G hf hG t).stronglyMeasurable
  have hhistory (s t : Time) (hst : s ≤ t) {A : Set (EnsemblePath n)}
      (hA : MeasurableSet[naturalPast observe s] A) :
      (∫ w in A, U t w ∂Measure.pi μ) = ∫ w in A, U s w ∂Measure.pi μ := by
    let C₀ : Set (Set (EnsemblePath n)) := univ.pi '' univ.pi
      (fun _ : Fin n => {V : Set RealPath | MeasurableSet[naturalPast scalarObservation s] V})
    have hgen : naturalPast (observe (n:=n)) s = MeasurableSpace.generateFrom C₀ := by
      rw [naturalPast_observe_eq_pi]
      let : MeasurableSpace RealPath := naturalPast scalarObservation s
      exact generateFrom_pi.symm
    have hpi : IsPiSystem C₀ := by
      let : MeasurableSpace RealPath := naturalPast scalarObservation s
      exact isPiSystem_pi
    have hrect (V : Fin n → Set RealPath)
        (hV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i)) :
        (∫ w in univ.pi V, U t w ∂Measure.pi μ) = ∫ w in univ.pi V, U s w ∂Measure.pi μ :=
      independent_tensor_history_rectangle μ a b f hM hf hG C B hC hB s t hst V hV
    have htotal : (∫ w, U t w ∂Measure.pi μ) = ∫ w, U s w ∂Measure.pi μ := by
      simpa only [pi_univ,setIntegral_univ] using hrect (fun _ => univ) (fun _ => MeasurableSet.univ)
    induction A,hA using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic A hA =>
      obtain ⟨V,hV,rfl⟩ := hA
      exact hrect V (fun i => hV i (mem_univ i))
    | compl A hA ih =>
      have h₁ := integral_add_compl (naturalPast_observe_le s A hA) (hi t)
      have h₂ := integral_add_compl (naturalPast_observe_le s A hA) (hi s)
      linarith only [h₁,h₂,ih,htotal]
    | iUnion V hdisj hV ih =>
      rw [integral_iUnion (fun j => naturalPast_observe_le s _ (hV j)) hdisj (hi t).integrableOn,
        integral_iUnion (fun j => naturalPast_observe_le s _ (hV j)) hdisj (hi s).integrableOn]
      exact tsum_congr ih
  refine ⟨ha,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (naturalPast_observe_le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) _ (ha s).aestronglyMeasurable
  intro A hA _
  exact (hhistory s t hst hA).symm

/-- Compact scalar tests have compactly supported diffusion generators, even
when the coefficients are only regular on the state interval. -/
theorem hasCompactSupport_diffusionGenerator (a b f : ℝ → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (diffusionGenerator a b f) := by
  have hdd : HasCompactSupport (iteratedDeriv 2 f) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hf.deriv.deriv
  exact (hdd.mul_left).add (hf.deriv.mul_left)




theorem DiffusionFamily.IsAdmissible.appendixIndependent_tensor_test_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (hsupport : ∀ i, tsupport (f i) ⊆ D.interval) :
    Martingale (appendixTensorCompensator f (fun i => diffusionGenerator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)))
      (appendixObservationFiltration n) (independentLaw (fun i => D.paths (rate i)) x) := by
  let μ := fun i => D.paths (rate i) (x i)
  let (i : Fin n) : IsProbabilityMeasure (μ i) := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.1.1
  let b := fun i => wideDrift D.a D.b (D.eigenfunction (rate i))
  have hG (i) : Continuous (diffusionGenerator D.a (b i) (f i)) :=
    continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
      (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn (hf i) (hsupport i)
  have hCf (i) : ∃ C : ℝ, ∀ y, ‖f i y‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((hcompact i).isCompact_range (hf i).continuous).isBounded.exists_norm_le
    exact ⟨C,fun y => hC _ (mem_range_self y)⟩
  have hCG (i) : ∃ B : ℝ, ∀ y, ‖diffusionGenerator D.a (b i) (f i) y‖ ≤ B := by
    obtain ⟨B,hB⟩ := ((hasCompactSupport_diffusionGenerator D.a (b i) (f i) (hcompact i)).isCompact_range
      (hG i)).isBounded.exists_norm_le
    exact ⟨B,fun y => hB _ (mem_range_self y)⟩
  choose C hC using hCf
  choose B hB using hCG
  apply independent_tensor_martingale μ (fun _ => D.a) b f _ (fun i => (hf i).continuous) hG C B hC hB
  intro i
  have hMP := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.2.1
  exact hMP.test_martingale_identities (f i) (hf i) (hcompact i) (hsupport i)

/-- Every event of the natural row history sees the exact coupled test identity
under the same independent path law used in Section 3. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_tensor_test_history
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (hsupport : ∀ i, tsupport (f i) ⊆ D.interval)
    (s t : Time) (hst : s ≤ t) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    (∫ w in A, appendixTensorCompensator f (fun i => diffusionGenerator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)) t w
        ∂independentLaw (fun i => D.paths (rate i)) x) =
      ∫ w in A, appendixTensorCompensator f (fun i => diffusionGenerator D.a
        (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)) s w
          ∂independentLaw (fun i => D.paths (rate i)) x := by
  let := independentLaw_isProbabilityMeasure hD hr hx
  exact (hD.appendixIndependent_tensor_test_martingale rate x hr hx f hf hcompact hsupport).setIntegral_eq hst hA |>.symm

/-- Joint row-chart closed exits consume the genuine coupled tensor martingale,
not merely the previously available coordinate martingales. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_tensor_test_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (hsupport : ∀ i, tsupport (f i) ⊆ D.interval)
    (K : Set (Row n)) (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let q := appendixCompactExit K observe T
    let G := fun i => diffusionGenerator D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)
    Integrable (fun w => appendixTensorCompensator f G (q w) w) P ∧
      (∫ w, appendixTensorCompensator f G (q w) w ∂P) = 0 := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let := independentLaw_isProbabilityMeasure hD hr hx
  let G := fun i => diffusionGenerator D.a (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i)
  let M := appendixTensorCompensator f G
  let sensor := fun t (w : EnsemblePath n) => Metric.infDist (observe t w) Kᶜ
  have hsa : StronglyAdapted (appendixObservationFiltration n) sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable
      (measurable_observe_naturalPast (n:=n) le_rfl).stronglyMeasurable
  have hsc : ∀ᵐ w ∂P, Continuous (fun t => sensor t w) := ae_of_all _ (fun w =>
    (Metric.continuous_infDist_pt _).comp (continuous_pi (fun j => (w j).property)))
  have hG (i) : Continuous (G i) :=
    continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
      (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn (hf i) (hsupport i)
  have hmc : ∀ᵐ w ∂P, Continuous (fun t => M t w) := ae_of_all _
    (continuous_appendixTensorCompensator_path f G (fun i => (hf i).continuous) hG)
  have hm := hD.appendixIndependent_tensor_test_martingale rate x hr hx f hf hcompact hsupport
  obtain ⟨hi,_,he⟩ := continuous_martingale_closed_exit_mean
    (appendixObservationFiltration n) sensor hsa hsc M hm hmc T
  exact ⟨hi,he.trans (by simp [M,appendixTensorCompensator])⟩

end MatrixBMDrift
