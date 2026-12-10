module
public import MatrixBMDrift.AppendixAGlobalConditionedScalarTransport

/-! # Products of independent coordinate martingales in the full row history -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Products of actual scalar martingales on independent coordinates are true
martingales in the full ensemble observation filtration. Integrability comes
from product Fubini and the history enlargement is proved by a π-system argument. -/
theorem independent_product_martingale {n : ℕ}
    (μ : Fin n → Measure RealPath) [∀ i, IsProbabilityMeasure (μ i)]
    (M : Fin n → Time → RealPath → ℝ)
    (hM : ∀ i, Martingale (M i) diffusionPathHistory (μ i)) :
    Martingale (fun t (w : EnsemblePath n) => ∏ i, M i t (w i))
      (appendixObservationFiltration n) (Measure.pi μ) := by
  classical
  let U := fun t (w : EnsemblePath n) => ∏ i, M i t (w i)
  have hi (t) : Integrable (U t) (Measure.pi μ) :=
    Integrable.fintype_prod (fun i => (hM i).integrable t)
  have ha : StronglyAdapted (appendixObservationFiltration n) U := by
    intro t
    apply Measurable.stronglyMeasurable
    rw [show appendixObservationFiltration n t = naturalPast observe t from rfl,naturalPast_observe_eq_pi]
    apply Finset.measurable_prod
    intro i _
    have hm : Measurable[naturalPast scalarObservation t] (M i t) := ((hM i).stronglyAdapted t).measurable
    exact hm.comp (@measurable_pi_apply (Fin n) (fun _ => RealPath)
      (fun _ => naturalPast scalarObservation t) i)
  have hhistory (s t : Time) (hst : s ≤ t) {A : Set (EnsemblePath n)}
      (hA : MeasurableSet[naturalPast observe s] A) :
      (∫ w in A, U t w ∂Measure.pi μ) = ∫ w in A, U s w ∂Measure.pi μ := by
    let C : Set (Set (EnsemblePath n)) := univ.pi '' univ.pi
      (fun _ : Fin n => {V : Set RealPath | MeasurableSet[naturalPast scalarObservation s] V})
    have hgen : naturalPast (observe (n:=n)) s = MeasurableSpace.generateFrom C := by
      rw [naturalPast_observe_eq_pi]
      let : MeasurableSpace RealPath := naturalPast scalarObservation s
      exact generateFrom_pi.symm
    have hpi : IsPiSystem C := by
      let : MeasurableSpace RealPath := naturalPast scalarObservation s
      exact isPiSystem_pi
    have hrect (V : Fin n → Set RealPath)
        (hV : ∀ i, MeasurableSet[naturalPast scalarObservation s] (V i)) :
        (∫ w in univ.pi V, U t w ∂Measure.pi μ) = ∫ w in univ.pi V, U s w ∂Measure.pi μ := by
      dsimp only [U]
      rw [Measure.restrict_pi_pi]
      rw [integral_fintype_prod_eq_prod (fun i => M i t),integral_fintype_prod_eq_prod (fun i => M i s)]
      apply Finset.prod_congr rfl
      intro i _
      exact (hM i).setIntegral_eq hst (hV i) |>.symm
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




theorem DiffusionFamily.IsAdmissible.appendixIndependent_product_test_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x : Row n) (hr : ∀ i, 0 ≤ rate i) (hx : ∀ i, x i ∈ D.interval)
    (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (hcompact : ∀ i, HasCompactSupport (f i)) (hsupport : ∀ i, tsupport (f i) ⊆ D.interval) :
    Martingale (fun t (w : EnsemblePath n) => ∏ i, diffusionTestCompensator D.a
      (wideDrift D.a D.b (D.eigenfunction (rate i))) (f i) t (w i))
      (appendixObservationFiltration n) (independentLaw (fun i => D.paths (rate i)) x) := by
  let μ := fun i => D.paths (rate i) (x i)
  let (i : Fin n) : IsProbabilityMeasure (μ i) := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.1.1
  apply independent_product_martingale μ
  intro i
  have hMP := ((hD.2 _ (hr i)).2.2.2 _ (hx i)).2.2.1
  apply (hMP.test_martingale_identities (f i) (hf i) (hcompact i) (hsupport i)).martingale (hf i).continuous
  exact continuous_diffusionGenerator_of_support D.isOpen_interval hD.1.2.1.continuousOn
    (hD.1.wideDrift_contDiffOn (hD.2 _ (hr i)) (hr i)).continuousOn (hf i) (hsupport i)

end MatrixBMDrift
