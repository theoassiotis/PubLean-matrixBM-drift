module
public import MatrixBMDrift.AppendixAGlobalConditionedGaugeTensorConjugation

/-! # Stopped tests weighted by the actual physical survival likelihood -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- The actual finite-history physical likelihood weights the terminal test
and weights its singular generator at the running time. -/
def appendixPhysicalWeightedTensorCompensator {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (f : Fin n → ℝ → ℝ) (t : Time) (w : EnsemblePath n) : ℝ :=
  appendixPhysicalSurvivalLikelihood D rate x t w * appendixTensorTest f (observe t w) -
    appendixPhysicalSurvivalLikelihood D rate x 0 w * appendixTensorTest f (observe 0 w) -
      ∫ r in (0 : ℝ)..(t : ℝ), appendixPhysicalSurvivalLikelihood D rate x r.toNNReal w *
        appendixSingularTensorGenerator D rate f (observe r.toNNReal w)

/-- Before the genuine joint chart exit, every physical likelihood in the test
is exactly the normalized survival gauge at that running time. -/
theorem appendixPhysicalWeightedTensorCompensator_eq_on_prefix {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (f : Fin n → ℝ → ℝ)
    (t : Time) (w : EnsemblePath n)
    (hstay : ∀ s ≤ t, observe s w ∈ orderedIn D.interval n) :
    appendixPhysicalWeightedTensorCompensator D rate x f t w =
      appendixGaugeWeightedTensorCompensator D rate f t w / survivalQuotient D rate x := by
  have he (s : Time) (hs : s ≤ t) : appendixPhysicalSurvivalLikelihood D rate x s w =
      survivalQuotient D rate (observe s w) / survivalQuotient D rate x := by
    apply indicator_of_mem
    exact fun r hr => hstay r (hr.trans hs)
  unfold appendixPhysicalWeightedTensorCompensator appendixGaugeWeightedTensorCompensator
  rw [he t le_rfl,he 0 bot_le]
  have hi : (∫ r in (0 : ℝ)..(t : ℝ), appendixPhysicalSurvivalLikelihood D rate x r.toNNReal w *
      appendixSingularTensorGenerator D rate f (observe r.toNNReal w)) =
        (∫ r in (0 : ℝ)..(t : ℝ), survivalQuotient D rate (observe r.toNNReal w) *
          appendixSingularTensorGenerator D rate f (observe r.toNNReal w)) / survivalQuotient D rate x := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hrt : r.toNNReal ≤ t := by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
    dsimp only
    rw [he _ hrt]
    ring
  rw [hi]
  ring

/-- The exact local physical weighted tensor equation is derived under the
actual independent law. It uses the existing finite-history likelihood itself,
with no assumed weighted martingale or independent Brownian realization. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_physical_weighted_tensor_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (f i))
    (T : Time) :
    let P := independentLaw (fun i => D.paths (rate i)) x
    let q := appendixCompactExit K observe T
    Integrable (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q w) w) P ∧
      (∫ w, appendixPhysicalWeightedTensorCompensator D rate x f (q w) w ∂P) = 0 := by
  dsimp only
  let P := independentLaw (fun i => D.paths (rate i)) x
  let q := appendixCompactExit K observe T
  obtain ⟨hi,he⟩ := hD.appendixIndependent_stopped_gauge_weighted_tensor_mean rate x l u hr hlu hseg
    K hK hxK hKbox hKreg f hf T
  have heq : (fun w => appendixPhysicalWeightedTensorCompensator D rate x f (q w) w) =ᵐ[P]
      (fun w => appendixGaugeWeightedTensorCompensator D rate f (q w) w / survivalQuotient D rate x) := by
    filter_upwards [independentLaw_ae_start hD hr (hKreg hxK).1] with w hw
    have hstay := appendixCompactExit_prefix K hK.isClosed observe T w
      (continuous_pi (fun i => (w i).property)) (hw ▸ hxK)
    exact appendixPhysicalWeightedTensorCompensator_eq_on_prefix D rate x f (q w) w
      (fun s hs => hKch (hstay s hs))
  refine ⟨(hi.div_const _).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_div,he,zero_div]

/-- Tensor representation of one coordinate, allowing the smooth unbounded
coordinate itself to be localized by the constructed scalar cutoffs. -/
def appendixCoordinateTensor {n : ℕ} (i : Fin n) (j : Fin n) (z : ℝ) : ℝ :=
  if j=i then z else 1

theorem appendixTensorTest_coordinate {n : ℕ} (i : Fin n) (y : Row n) :
    appendixTensorTest (appendixCoordinateTensor i) y = y i := by
  classical
  simp [appendixTensorTest,appendixCoordinateTensor]

theorem appendixSingularTensorGenerator_coordinate {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (i : Fin n) (y : Row n) :
    appendixSingularTensorGenerator D rate (appendixCoordinateTensor i) y = appendixSingularDrift D rate y i := by
  classical
  have ht : appendixTensorTest (appendixCoordinateTensor i) = (fun y : Row n => y i) :=
    funext (appendixTensorTest_coordinate i)
  have hp (j : Fin n) : appendixPartial (fun y : Row n => y i) j y = if j=i then 1 else 0 := by
    by_cases hj : j=i
    · subst j
      simp [appendixPartial]
    · simp [appendixPartial,Function.update_of_ne (Ne.symm hj),hj]
  have hpp (j : Fin n) : appendixSecondPartial (fun y : Row n => y i) j y = 0 := by
    by_cases hj : j=i
    · subst j
      simp only [appendixSecondPartial,Function.update_self]
      rw [iteratedDeriv_succ,iteratedDeriv_one]
      simp
    · simp [appendixSecondPartial,Function.update_of_ne (Ne.symm hj),iteratedDeriv_const]
  simp only [appendixSingularTensorGenerator,ht,hp,hpp,mul_zero,zero_add]
  simp

/-- In particular, the gauge-times-coordinate stopped drift equation has the
literal equation-(50) drift, under the actual independent scalar path law. -/
theorem DiffusionFamily.IsAdmissible.appendixIndependent_stopped_gauge_coordinate_mean
    {D : DiffusionFamily} (hD : D.IsAdmissible) {n : ℕ}
    (rate x l u : Row n) (hr : ∀ i, 0 ≤ rate i)
    (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (i : Fin n) (T : Time) :
    let P := independentLaw (fun j => D.paths (rate j)) x
    let q := appendixCompactExit K observe T
    let Z := fun w => survivalQuotient D rate (observe (q w) w) * observe (q w) w i -
      survivalQuotient D rate (observe 0 w) * observe 0 w i -
      ∫ r in (0 : ℝ)..(q w : ℝ), survivalQuotient D rate (observe r.toNNReal w) *
        appendixSingularDrift D rate (observe r.toNNReal w) i
    Integrable Z P ∧ (∫ w, Z w ∂P) = 0 := by
  have hf (j : Fin n) : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (appendixCoordinateTensor i j) := by
    change ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun z => if j=i then z else 1)
    by_cases hj : j=i <;> simp only [hj,ite_true,ite_false]
    · exact contDiff_id
    · exact contDiff_const
  simpa only [appendixGaugeWeightedTensorCompensator,appendixTensorTest_coordinate,
    appendixSingularTensorGenerator_coordinate] using
      hD.appendixIndependent_stopped_gauge_weighted_tensor_mean rate x l u hr hlu hseg
        K hK hxK hKbox hKreg (appendixCoordinateTensor i) hf T

end MatrixBMDrift
