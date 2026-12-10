module
public import MatrixBMDrift.AppendixAGlobalConditionedTensorLinear

/-! # Actual conditioned coordinate and coordinate-product martingales -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
namespace MatrixBMDrift

/-- Equation (50)'s literal row generator on a general scalar state function. -/
def appendixSingularRowGenerator {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (F : Row n → ℝ) (y : Row n) : ℝ :=
  ∑ i, (D.a (y i)*appendixSecondPartial F i y + appendixSingularDrift D rate y i*appendixPartial F i y)

theorem appendixSingularTensorGenerator_eq_rowGenerator {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (f : Fin n → ℝ → ℝ) (y : Row n) :
    appendixSingularTensorGenerator D rate f y = appendixSingularRowGenerator D rate (appendixTensorTest f) y := rfl

/-- The exact diagonal carré-du-champ term of the singular row generator. -/
theorem appendixSingularRowGenerator_mul_local {n : ℕ} (D : DiffusionFamily) (rate : Row n)
    (H F : Row n → ℝ) (y : Row n)
    (hH : ∀ i, ContDiffAt ℝ 2 (fun z => H (Function.update y i z)) (y i))
    (hF : ∀ i, ContDiffAt ℝ 2 (fun z => F (Function.update y i z)) (y i)) :
    appendixSingularRowGenerator D rate (fun z => H z*F z) y =
      H y*appendixSingularRowGenerator D rate F y + F y*appendixSingularRowGenerator D rate H y +
        ∑ i, 2*D.a (y i)*appendixPartial H i y*appendixPartial F i y := by
  have hi (i : Fin n) : D.a (y i)*appendixSecondPartial (fun z => H z*F z) i y +
      appendixSingularDrift D rate y i*appendixPartial (fun z => H z*F z) i y =
      H y*(D.a (y i)*appendixSecondPartial F i y + appendixSingularDrift D rate y i*appendixPartial F i y) +
      F y*(D.a (y i)*appendixSecondPartial H i y + appendixSingularDrift D rate y i*appendixPartial H i y) +
      2*D.a (y i)*appendixPartial H i y*appendixPartial F i y := by
    have hh := diffusionGenerator_mul_local D.a (fun _ => appendixSingularDrift D rate y i)
      (fun z => H (Function.update y i z)) (fun z => F (Function.update y i z)) (y i) (hH i) (hF i)
    simpa only [diffusionGenerator,appendixPartial,appendixSecondPartial,Function.update_eq_self] using hh
  unfold appendixSingularRowGenerator
  simp_rw [hi,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

theorem appendixPartial_coordinate {n : ℕ} (i k : Fin n) (y : Row n) :
    appendixPartial (fun z : Row n => z i) k y = if k=i then 1 else 0 := by
  by_cases hk : k=i
  · subst k
    simp [appendixPartial]
  · simp [appendixPartial,Function.update_of_ne (Ne.symm hk),hk]

theorem appendixSecondPartial_coordinate {n : ℕ} (i k : Fin n) (y : Row n) :
    appendixSecondPartial (fun z : Row n => z i) k y = 0 := by
  by_cases hk : k=i
  · subst k
    simp only [appendixSecondPartial,Function.update_self]
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    simp
  · simp [appendixSecondPartial,Function.update_of_ne (Ne.symm hk),iteratedDeriv_const]

theorem appendixSingularRowGenerator_coordinate {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (i : Fin n) (y : Row n) :
    appendixSingularRowGenerator D rate (fun z => z i) y = appendixSingularDrift D rate y i := by
  classical
  simp [appendixSingularRowGenerator,appendixPartial_coordinate,appendixSecondPartial_coordinate]

/-- Coordinate products have precisely the equation-(50) drifts and the actual
diagonal diffusion correction; the cross correction vanishes for distinct coordinates. -/
theorem appendixSingularRowGenerator_coordinate_product {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (i j : Fin n) (y : Row n) :
    appendixSingularRowGenerator D rate (fun z => z i*z j) y =
      y i*appendixSingularDrift D rate y j + y j*appendixSingularDrift D rate y i +
        if i=j then 2*D.a (y i) else 0 := by
  classical
  have hc (i k : Fin n) : ContDiffAt ℝ 2 (fun z => (Function.update y k z) i) (y k) := by
    by_cases hk : k=i
    · subst k
      simp only [Function.update_self]
      exact contDiffAt_id
    · simp only [Function.update_of_ne (Ne.symm hk)]
      exact contDiffAt_const
  rw [appendixSingularRowGenerator_mul_local D rate (fun z => z i) (fun z => z j) y (hc i) (hc j),
    appendixSingularRowGenerator_coordinate,appendixSingularRowGenerator_coordinate]
  congr 1
  simp only [appendixPartial_coordinate]
  by_cases hij : i=j
  · subst j
    simp
  · simp [hij,Ne.symm hij]

/-- Scalar factors for the product of two coordinate tests, including the
coordinate-square case when the two indices coincide. -/
def appendixCoordinateProductTensor {n : ℕ} (i j k : Fin n) (z : ℝ) : ℝ :=
  appendixCoordinateTensor i k z*appendixCoordinateTensor j k z

theorem appendixTensorTest_coordinate_product {n : ℕ} (i j : Fin n) (y : Row n) :
    appendixTensorTest (appendixCoordinateProductTensor i j) y = y i*y j := by
  simp only [appendixTensorTest,appendixCoordinateProductTensor,Finset.prod_mul_distrib]
  change appendixTensorTest (appendixCoordinateTensor i) y*appendixTensorTest (appendixCoordinateTensor j) y = _
  rw [appendixTensorTest_coordinate,appendixTensorTest_coordinate]

theorem appendixSingularTensorGenerator_coordinate_product {n : ℕ} (D : DiffusionFamily)
    (rate : Row n) (i j : Fin n) (y : Row n) :
    appendixSingularTensorGenerator D rate (appendixCoordinateProductTensor i j) y =
      y i*appendixSingularDrift D rate y j + y j*appendixSingularDrift D rate y i +
        if i=j then 2*D.a (y i) else 0 := by
  rw [appendixSingularTensorGenerator_eq_rowGenerator]
  have he : appendixTensorTest (appendixCoordinateProductTensor i j) = (fun z : Row n => z i*z j) :=
    funext (appendixTensorTest_coordinate_product i j)
  rw [he]
  exact appendixSingularRowGenerator_coordinate_product D rate i j y

theorem contDiff_appendixCoordinateTensor {n : ℕ} (i k : Fin n) :
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (appendixCoordinateTensor i k) := by
  change ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun z => if k=i then z else 1)
  by_cases hk : k=i <;> simp only [hk,ite_true,ite_false]
  · exact contDiff_id
  · exact contDiff_const

theorem contDiff_appendixCoordinateProductTensor {n : ℕ} (i j k : Fin n) :
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (appendixCoordinateProductTensor i j k) :=
  (contDiff_appendixCoordinateTensor i k).mul (contDiff_appendixCoordinateTensor j k)

/-- The stopped product compensator has its literal coordinate drift formula. -/
theorem appendixStoppedSingularTensorCompensator_coordinate_product {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (i j : Fin n) (K : Set (Row n)) (T t : Time) (w : EnsemblePath n) :
    appendixStoppedSingularTensorCompensator D rate x (appendixCoordinateProductTensor i j) K T t w =
      let r := min t (appendixCompactExit K observe T w)
      observe r w i*observe r w j-x i*x j-
        ∫ s in (0 : ℝ)..(r : ℝ), (observe s.toNNReal w i*appendixSingularDrift D rate (observe s.toNNReal w) j +
          observe s.toNNReal w j*appendixSingularDrift D rate (observe s.toNNReal w) i +
            if i=j then 2*D.a (observe s.toNNReal w i) else 0) := by
  simp only [appendixStoppedSingularTensorCompensator,appendixStoppedRowTestCompensator,appendixRowTestCompensator,
    appendixTensorTest_coordinate_product,appendixSingularTensorGenerator_coordinate_product]

/-- The stopped coordinate compensator has precisely equation (50)'s drift. -/
theorem appendixStoppedSingularTensorCompensator_coordinate {n : ℕ} (D : DiffusionFamily)
    (rate x : Row n) (i : Fin n) (K : Set (Row n)) (T t : Time) (w : EnsemblePath n) :
    appendixStoppedSingularTensorCompensator D rate x (appendixCoordinateTensor i) K T t w =
      let r := min t (appendixCompactExit K observe T w)
      observe r w i-x i-∫ s in (0 : ℝ)..(r : ℝ), appendixSingularDrift D rate (observe s.toNNReal w) i := by
  simp only [appendixStoppedSingularTensorCompensator,appendixStoppedRowTestCompensator,appendixRowTestCompensator,
    appendixTensorTest_coordinate,appendixSingularTensorGenerator_coordinate]

/-- Every stopped coordinate drift compensator is an actual continuous
martingale under conditioning and its full original natural row history. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_coordinate_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (i : Fin n) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun k => D.paths (rate k)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateTensor i) K T)
      (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateTensor i) K T t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateTensor i) K T t w =
        appendixStoppedSingularTensorCompensator D rate x (appendixCoordinateTensor i) K T t w) :=
  hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch _ (fun k => (contDiff_appendixCoordinateTensor i k).contDiffOn) T

/-- Every coordinate product, including each coordinate square, has the
actual diagonal-diffusion martingale compensator under eternal conditioning. -/
theorem DiffusionFamily.IsAdmissible.appendixConditioned_stopped_coordinate_product_martingale
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hAO : D.AsymptoticallyOrdered)
    {n : ℕ} (rate : Row n) (horder : StrictMono rate) (hr : ∀ i, 0 ≤ rate i)
    (x l u : Row n) (hlu : ∀ i, l i ≤ u i) (hseg : ∀ i, Icc (l i) (u i) ⊆ D.interval)
    (K : Set (Row n)) (hK : IsCompact K) (hxK : x ∈ K)
    (hKbox : ∀ y ∈ K, ∀ i, y i ∈ Icc (l i) (u i))
    (hKreg : K ⊆ appendixRegularDomain D rate) (hKch : K ⊆ orderedIn D.interval n)
    (i j : Fin n) (T : Time) :
    let Q := ProbabilityTheory.cond (independentLaw (fun k => D.paths (rate k)) x) (noCollision D.interval)
    Martingale (appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateProductTensor i j) K T)
      (appendixObservationFiltration n) Q ∧
      (∀ w, Continuous (fun t => appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateProductTensor i j) K T t w)) ∧
      (∀ᵐ w ∂Q, ∀ t, appendixCanonicalStoppedTensorCompensator D rate x (appendixCoordinateProductTensor i j) K T t w =
        appendixStoppedSingularTensorCompensator D rate x (appendixCoordinateProductTensor i j) K T t w) :=
  hD.appendixConditioned_stopped_localSmooth_tensor_martingale hAO rate horder hr x l u hlu hseg K hK hxK
    hKbox hKreg hKch _ (fun k => (contDiff_appendixCoordinateProductTensor i j k).contDiffOn) T

end MatrixBMDrift
