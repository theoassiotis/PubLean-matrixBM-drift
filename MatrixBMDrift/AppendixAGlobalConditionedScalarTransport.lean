module
public import MatrixBMDrift.AppendixAGlobalConditionedGenerator
public import MatrixBMDrift.DiffusionMartingaleCutoffs
public import MatrixBMDrift.IndependentDiffusionMarkov
public import MatrixBMDrift.AppendixAGlobalStopped

/-! # Scalar generator tests on the actual independent ensemble path law -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- A scalar generator-test identity transports to every rectangle of the full
independent ensemble history. Integrability is transported from the actual
scalar path law, with no Brownian realization assumption. -/
theorem HasDiffusionTestMartingaleIdentities.independent_history_rectangle
    {n : ℕ} (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities (μ i) a b f)
    (s t : Time) (hst : s ≤ t) (V : Fin n → Set RealPath)
    (hV : ∀ j, MeasurableSet[naturalPast scalarObservation s] (V j)) :
    Integrable (fun w : EnsemblePath n => diffusionTestCompensator a b f t (w i)) (Measure.pi μ) ∧
      (∫ w in univ.pi V, diffusionTestCompensator a b f t (w i) ∂Measure.pi μ) =
        ∫ w in univ.pi V, diffusionTestCompensator a b f s (w i) ∂Measure.pi μ := by
  classical
  refine ⟨integrable_comp_eval (hM.1 t),?_⟩
  rw [Measure.restrict_pi_pi]
  have he (r : Time) (w : EnsemblePath n) : diffusionTestCompensator a b f r (w i) =
      ∏ j : Fin n, if j=i then diffusionTestCompensator a b f r (w j) else 1 := by simp
  simp_rw [he]
  have hp (r : Time) : (∫ w : EnsemblePath n,
      ∏ j : Fin n, if j=i then diffusionTestCompensator a b f r (w j) else 1
        ∂Measure.pi (fun j => (μ j).restrict (V j))) =
      ∏ j : Fin n, ∫ z, (if j=i then diffusionTestCompensator a b f r z else 1)
        ∂(μ j).restrict (V j) :=
    integral_fintype_prod_eq_prod (fun j z => if j=i then diffusionTestCompensator a b f r z else 1)
  rw [hp t,hp s]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hji : j=i
  · subst j
    simpa only [ite_true] using hM.2 s t (V i) hst (hV i)
  · simp only [hji,ite_false]

/-- The transported coordinate compensator is measurable in the full ensemble
observation history, rather than merely in an ambient path sigma algebra. -/
theorem measurable_independent_diffusionTestCompensator {n : ℕ} (i : Fin n)
    (a b f : ℝ → ℝ) (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f)) (t : Time) :
    Measurable[naturalPast (observe (n:=n)) t]
      (fun w : EnsemblePath n => diffusionTestCompensator a b f t (w i)) := by
  rw [naturalPast_observe_eq_pi]
  have hm : Measurable[naturalPast scalarObservation t] (diffusionTestCompensator a b f t) :=
    (stronglyMeasurable_diffusionTestCompensator a b f hf hG t).measurable
  exact hm.comp (@measurable_pi_apply (Fin n) (fun _ => RealPath)
    (fun _ => naturalPast scalarObservation t) i)

/-- Independence extends the scalar test identity from rectangles to every
measurable event of the full row observation history. -/
theorem HasDiffusionTestMartingaleIdentities.independent_history
    {n : ℕ} (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities (μ i) a b f)
    (s t : Time) (hst : s ≤ t) {A : Set (EnsemblePath n)}
    (hA : MeasurableSet[naturalPast observe s] A) :
    (∫ w in A, diffusionTestCompensator a b f t (w i) ∂Measure.pi μ) =
      ∫ w in A, diffusionTestCompensator a b f s (w i) ∂Measure.pi μ := by
  classical
  let C : Set (Set (EnsemblePath n)) := univ.pi '' univ.pi
    (fun _ : Fin n => {V : Set RealPath | MeasurableSet[naturalPast scalarObservation s] V})
  have hgen : naturalPast (observe (n:=n)) s = MeasurableSpace.generateFrom C := by
    rw [naturalPast_observe_eq_pi]
    let : MeasurableSpace RealPath := naturalPast scalarObservation s
    exact generateFrom_pi.symm
  have hpi : IsPiSystem C := by
    let : MeasurableSpace RealPath := naturalPast scalarObservation s
    exact isPiSystem_pi
  have ht : Integrable (fun w : EnsemblePath n => diffusionTestCompensator a b f t (w i)) (Measure.pi μ) :=
    integrable_comp_eval (hM.1 t)
  have hs : Integrable (fun w : EnsemblePath n => diffusionTestCompensator a b f s (w i)) (Measure.pi μ) :=
    integrable_comp_eval (hM.1 s)
  have htotal : (∫ w : EnsemblePath n, diffusionTestCompensator a b f t (w i) ∂Measure.pi μ) =
      ∫ w : EnsemblePath n, diffusionTestCompensator a b f s (w i) ∂Measure.pi μ := by
    simpa only [pi_univ,setIntegral_univ] using
      (hM.independent_history_rectangle μ i s t hst (fun _ => univ) (fun _ => MeasurableSet.univ)).2
  induction A,hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic A hA =>
    obtain ⟨V,hV,rfl⟩ := hA
    exact (hM.independent_history_rectangle μ i s t hst V (fun j => hV j (mem_univ j))).2
  | compl A hA ih =>
    have h₁ := integral_add_compl (naturalPast_observe_le s A hA) ht
    have h₂ := integral_add_compl (naturalPast_observe_le s A hA) hs
    linarith only [h₁,h₂,ih,htotal]
  | iUnion V hdisj hV ih =>
    rw [integral_iUnion (fun j => naturalPast_observe_le s _ (hV j)) hdisj ht.integrableOn,
      integral_iUnion (fun j => naturalPast_observe_le s _ (hV j)) hdisj hs.integrableOn]
    exact tsum_congr ih

/-- The actual scalar martingale becomes a genuine martingale in the full
independent ensemble observation filtration. -/
theorem HasDiffusionTestMartingaleIdentities.independent_martingale
    {n : ℕ} (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) {a b f : ℝ → ℝ}
    (hM : HasDiffusionTestMartingaleIdentities (μ i) a b f)
    (hf : Continuous f) (hG : Continuous (diffusionGenerator a b f)) :
    Martingale (fun t (w : EnsemblePath n) => diffusionTestCompensator a b f t (w i))
      (appendixObservationFiltration n) (Measure.pi μ) := by
  have ha : StronglyAdapted (appendixObservationFiltration n)
      (fun t (w : EnsemblePath n) => diffusionTestCompensator a b f t (w i)) := fun t =>
    (measurable_independent_diffusionTestCompensator i a b f hf hG t).stronglyMeasurable
  refine ⟨ha,fun s t hst => ?_⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (naturalPast_observe_le s)
    (integrable_comp_eval (hM.1 t))
    (fun _ _ _ => (integrable_comp_eval (hM.1 s)).integrableOn) _ (ha s).aestronglyMeasurable
  intro A hA _
  exact (hM.independent_history μ i s t hst hA).symm




theorem DiffusionFamily.IsAdmissible.appendixIndependent_test_rectangle
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (i : Fin n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) (hsupport : tsupport f ⊆ D.interval)
    (s t : Time) (hst : s ≤ t) (V : Fin n → Set RealPath)
    (hV : ∀ j, MeasurableSet[naturalPast scalarObservation s] (V j)) :
    let b := wideDrift D.a D.b (D.eigenfunction (rate i))
    Integrable (fun w : EnsemblePath n => diffusionTestCompensator D.a b f t (w i))
      (independentLaw (fun j => D.paths (rate j)) x) ∧
      (∫ w in univ.pi V, diffusionTestCompensator D.a b f t (w i)
        ∂independentLaw (fun j => D.paths (rate j)) x) =
      ∫ w in univ.pi V, diffusionTestCompensator D.a b f s (w i)
        ∂independentLaw (fun j => D.paths (rate j)) x := by
  dsimp only
  let μ := fun j => D.paths (rate j) (x j)
  let (j : Fin n) : IsProbabilityMeasure (μ j) :=
    ((hD.2 _ (hr j)).2.2.2 _ (hx j)).2.1.1
  have hMP := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.2.1
  exact (hMP.test_martingale_identities f hf hcompact hsupport).independent_history_rectangle
    μ i s t hst V hV

/-- Every compactly supported smooth scalar generator test is an actual
full-observation-history martingale under Section 3's independent ensemble law. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_test_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (i : Fin n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) (hsupport : tsupport f ⊆ D.interval) :
    Martingale (fun t (w : EnsemblePath n) => diffusionTestCompensator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) f t (w i))
      (appendixObservationFiltration n) (independentLaw (fun j => D.paths (rate j)) x) := by
  let μ := fun j => D.paths (rate j) (x j)
  let (j : Fin n) : IsProbabilityMeasure (μ j) := ((hD.2 _ (hr j)).2.2.2 _ (hx j)).2.1.1
  have hMP := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.2.1
  apply (hMP.test_martingale_identities f hf hcompact hsupport).independent_martingale μ i hf.continuous
  exact continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
    (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn hf hsupport

/-- The scalar martingale problem remains exact when stopped at a genuine
joint row-chart closed exit. This supplies actual compact-prefix scalar test
identities on the independent ensemble before changing measure. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_test_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (i : Fin n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f)
    (hcompact : HasCompactSupport f) (hsupport : tsupport f ⊆ D.interval)
    (K : Set (Row n)) (T : Time) :
    let P := independentLaw (fun j => D.paths (rate j)) x
    let q := appendixCompactExit K observe T
    let b := wideDrift D.a D.b (D.eigenfunction (rate i))
    Integrable (fun w : EnsemblePath n => diffusionTestCompensator D.a b f (q w) (w i)) P ∧
      (∫ w, diffusionTestCompensator D.a b f (q w) (w i) ∂P) = 0 := by
  dsimp only
  let P := independentLaw (fun j => D.paths (rate j)) x
  let := independentLaw_isProbabilityMeasure hD hr hx
  let b := wideDrift D.a D.b (D.eigenfunction (rate i))
  let M := fun t (w : EnsemblePath n) => diffusionTestCompensator D.a b f t (w i)
  let sensor := fun t (w : EnsemblePath n) => Metric.infDist (observe t w) Kᶜ
  have hsa : StronglyAdapted (appendixObservationFiltration n) sensor := fun t =>
    (Metric.continuous_infDist_pt _).comp_stronglyMeasurable
      (measurable_observe_naturalPast (n:=n) le_rfl).stronglyMeasurable
  have hsc : ∀ᵐ w ∂P, Continuous (fun t => sensor t w) := ae_of_all _ (fun w =>
    (Metric.continuous_infDist_pt _).comp (continuous_pi (fun j => (w j).property)))
  have hG := continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
    (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn hf hsupport
  have hmc : ∀ᵐ w ∂P, Continuous (fun t => M t w) := ae_of_all _ (fun w =>
    continuous_diffusionTestCompensator_path D.a b f hf.continuous hG (w i))
  have hm := hD.appendixIndependent_test_martingale rate x hr hx i f hf hcompact hsupport
  obtain ⟨hi,_,he⟩ := continuous_martingale_closed_exit_mean
    (appendixObservationFiltration n) sensor hsa hsc M hm hmc T
  exact ⟨hi,he.trans (by simp [M,diffusionTestCompensator])⟩

end MatrixBMDrift
