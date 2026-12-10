module

public import InfiniteDyson.RestartDysonCoordinateConcentrationContraction
public import InfiniteDyson.FiniteDysonRestart

/-! The actual finite Gaussian Dyson semigroup preserves Euclidean
Lipschitz constants, using synchronous strong solutions. This is a
matrix-free prerequisite for (6.6) in Assiotis–Li v1 §6.2. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped ENNReal NNReal Topology BigOperators CompactlySupported BoundedContinuousFunction
namespace InfiniteDyson
noncomputable section

private def liftChamberRow {n : ℕ} {I : Finset ℤ} (e : Fin n ≃o I)
    (x : Fin n → ℝ) (k : ℤ) : ℝ := by
  classical
  exact if hk : k ∈ I then x (e.symm ⟨k,hk⟩) else 0

private theorem liftChamberRow_apply {n : ℕ} {I : Finset ℤ} (e : Fin n ≃o I)
    (x : Fin n → ℝ) (i : Fin n) : liftChamberRow e x (e i) = x i := by
  simp [liftChamberRow, (e i).property]

private theorem liftChamberRow_ordered {n : ℕ} {I : Finset ℤ} (e : Fin n ≃o I)
    (x : StrictY n) : StrictMonoOn (liftChamberRow e x.val) (↑I : Set ℤ) := by
  intro i hi j hj hij
  have h := x.property (e.symm.strictMono (show (⟨i,hi⟩ : I) < ⟨j,hj⟩ from hij))
  have hval (k : I) : liftChamberRow e x.val k = x.val (e.symm k) := by
    have hh := liftChamberRow_apply e x.val (e.symm k)
    simpa only [e.apply_symm_apply] using hh
  rw [hval ⟨i,hi⟩, hval ⟨j,hj⟩]
  exact h

/-- The genuine Gaussian Dyson transition preserves the Euclidean Lipschitz
constant of every bounded continuous ambient test. -/
theorem gaussianDyson_integral_euclidean_lipschitz {n : ℕ}
    (f : (Fin n → ℝ) →ᵇ ℝ)
    (hf : ∀ x y, |f x - f y| ≤ finiteRowEuclideanDistance x y)
    (t : Time) (x y : StrictY n) :
    |(∫ z, f z.val ∂gaussianDyson n t x) -
      (∫ z, f z.val ∂gaussianDyson n t y)| ≤ finiteRowEuclideanDistance x.val y.val := by
  classical
  let I := Finset.Ico (0:ℤ) (n:ℤ)
  have hI : I.card = n := by simp [I]
  let e : Fin n ≃o I := I.orderIsoOfFin hI
  let a := liftChamberRow e x.val
  let b := liftChamberRow e y.val
  let μ := CountableBrownianBasis.productMeasure scalarWienerLaw
  let F := CountableBrownianBasis.jointFiltration
  let B := CountableBrownianBasis.coordinate
  have hB : BrownianFamily μ F B := scalarWienerLaw_countableBrownianFamily
  obtain ⟨X, hX, _⟩ := exists_finite_strong_dyson hB I 2 (by norm_num) a (liftChamberRow_ordered e x)
  obtain ⟨Y, hY, _⟩ := exists_finite_strong_dyson hB I 2 (by norm_num) b (liftChamberRow_ordered e y)
  have h0X : ∀ᵐ ω ∂μ, finiteChamberProcess X e 0 ω = x := by
    apply (hX.ae_finiteChamberProcess_initial hB e).mono
    intro ω hω
    rw [hω]
    have he : (fun i => a (e i)) = x.val := funext (liftChamberRow_apply e x.val)
    rw [he]
    exact Subtype.ext (strictDysonState_val x.property)
  have h0Y : ∀ᵐ ω ∂μ, finiteChamberProcess Y e 0 ω = y := by
    apply (hY.ae_finiteChamberProcess_initial hB e).mono
    intro ω hω
    rw [hω]
    have he : (fun i => b (e i)) = y.val := funext (liftChamberRow_apply e y.val)
    rw [he]
    exact Subtype.ext (strictDysonState_val y.property)
  have hm (Z : Particles CountableBrownianBasis.Sample)
      (hZ : Adapted F (finiteChamberProcess Z e)) :
      Measurable (fun ω => f (finiteChamberProcess Z e t ω).val) :=
    f.continuous.measurable.comp (measurable_subtype_coe.comp ((hZ t).mono (F.le t) le_rfl))
  have hInt (Z : Particles CountableBrownianBasis.Sample)
      (hZ : Adapted F (finiteChamberProcess Z e)) :
      Integrable (fun ω => f (finiteChamberProcess Z e t ω).val) μ :=
    (integrable_const ‖f‖).mono' (hm Z hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have hkernel (Z : Particles CountableBrownianBasis.Sample)
      (hZ : FiniteDysonSolution μ F B 2 I a Z) (z : StrictY n)
      (h0 : ∀ᵐ ω ∂μ, finiteChamberProcess Z e 0 ω = z) :
      (∫ ω, f (finiteChamberProcess Z e t ω).val ∂μ) = ∫ q, f q.val ∂gaussianDyson n t z := by
    have hmap := (hZ.hasGaussianDysonTransitions hB e).map_eval_of_initial
      (hZ.adapted_finiteChamberProcess e) z h0 t
    rw [← hmap]
    exact (integral_map ((hZ.adapted_finiteChamberProcess e t).mono (F.le t) le_rfl).aemeasurable
      (f.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable).symm
  have hmapY := (hY.hasGaussianDysonTransitions hB e).map_eval_of_initial
    (hY.adapted_finiteChamberProcess e) y h0Y t
  have heY : (∫ ω, f (finiteChamberProcess Y e t ω).val ∂μ) = ∫ q, f q.val ∂gaussianDyson n t y := by
    rw [← hmapY]
    exact (integral_map ((hY.adapted_finiteChamberProcess e t).mono (F.le t) le_rfl).aemeasurable
      (f.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable).symm
  rw [← hkernel X hX x h0X, ← heY, ← integral_sub (hInt X (hX.adapted_finiteChamberProcess e))
    (hInt Y (hY.adapted_finiteChamberProcess e))]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae
    ((hInt X (hX.adapted_finiteChamberProcess e)).sub
      (hInt Y (hY.adapted_finiteChamberProcess e))).norm
    (integrable_const (finiteRowEuclideanDistance x.val y.val)) ?_).trans_eq (by simp)
  filter_upwards [hX.pathwise_contract (by norm_num : (0:ℝ) ≤ 2) hY,
    hX.ae_finiteChamberProcess_val e, hY.ae_finiteChamberProcess_val e] with ω hc hx hy
  simp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, hx t, hy t]
  apply (hf _ _).trans
  apply Real.sqrt_le_sqrt
  have he₁ := e.toEquiv.sum_comp (fun i : I => (X i t ω - Y i t ω) ^ 2)
  have he₂ := e.toEquiv.sum_comp (fun i : I => (a i - b i) ^ 2)
  have hct := hc t
  rw [← Finset.sum_coe_sort I, ← Finset.sum_coe_sort I] at hct
  rw [← he₁, ← he₂] at hct
  change (∑ i : Fin n, (X (e i) t ω - Y (e i) t ω) ^ 2) ≤
    ∑ i : Fin n, (a (e i) - b (e i)) ^ 2 at hct
  have hai (i : Fin n) : a (e i) = x.val i := liftChamberRow_apply e x.val i
  have hbi (i : Fin n) : b (e i) = y.val i := liftChamberRow_apply e y.val i
  simp_rw [hai,hbi] at hct
  exact hct

end
end InfiniteDyson
