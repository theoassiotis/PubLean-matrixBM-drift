module

public import InfiniteDyson.RestartSymmetricDensityRegularity
public import InfiniteDyson.FiniteGaussianContourDual
public import InfiniteDyson.RestartSymmetricData

/-! Exact reflection of the finite Gaussian heat/dual kernel. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Polynomial Finset Set Function
open scoped NNReal BigOperators Polynomial Topology

namespace InfiniteDyson
noncomputable section

theorem lagrange_basis_neg_eval {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    (Lagrange.basis univ (fun j => ((-a j : ℝ) : ℂ)) i).eval (-z) =
      (Lagrange.basis univ (fun j => (a j : ℂ)) i).eval z := by
  simp only [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Complex.ofReal_neg]
  rw [show -(a i : ℂ) - -(a j : ℂ) = -((a i : ℂ) - a j) by ring,
    show -z - -(a j : ℂ) = -(z - a j) by ring, inv_neg, neg_mul_neg]

theorem imaginaryGaussian_basis_neg_eval {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (t : ℝ≥0) (y : ℝ) :
    (imaginaryGaussianPolynomialTransform t
      (Lagrange.basis univ (fun j => ((-a j : ℝ) : ℂ)) i)).eval ((-y : ℝ) : ℂ) =
    (imaginaryGaussianPolynomialTransform t
      (Lagrange.basis univ (fun j => (a j : ℂ)) i)).eval (y : ℂ) := by
  rw [← integral_polynomial_imaginary_gaussian, ← integral_polynomial_imaginary_gaussian]
  let f : ℝ → ℂ := fun u =>
    (Lagrange.basis univ (fun j => ((-a j : ℝ) : ℂ)) i).eval
      (((-y : ℝ) : ℂ) + Complex.I * (u : ℂ))
  have hm : AEStronglyMeasurable f ((gaussianReal 0 t).map (fun u : ℝ => -u)) := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  have hneg := integral_map (μ := gaussianReal 0 t) measurable_neg.aemeasurable hm
  rw [gaussianReal_map_neg, neg_zero] at hneg
  change (∫ u, f u ∂gaussianReal 0 t) = _
  rw [hneg]
  apply integral_congr_ae
  filter_upwards with u
  change (Lagrange.basis univ (fun j => ((-a j : ℝ) : ℂ)) i).eval
      (((-y : ℝ) : ℂ) + Complex.I * ((-u : ℝ) : ℂ)) = _
  rw [show (((-y : ℝ) : ℂ) + Complex.I * ((-u : ℝ) : ℂ)) =
    -((y : ℂ) + Complex.I * (u : ℂ)) by push_cast; ring, lagrange_basis_neg_eval]

theorem finiteGaussianHeatDualKernel_neg_nodes {n : ℕ} (a : Fin n → ℝ)
    (s t : ℝ≥0) (x y : ℝ) :
    finiteGaussianHeatDualKernel (fun i => -a i) s (-x) t (-y) =
      finiteGaussianHeatDualKernel a s x t y := by
  have hpdf (m z : ℝ) (v : ℝ≥0) : gaussianPDFReal (-m) v (-z) = gaussianPDFReal m v z := by
    simp only [gaussianPDFReal_def]
    congr 3
    ring
  simp only [finiteGaussianHeatDualKernel, hpdf, imaginaryGaussian_basis_neg_eval]

theorem finiteGaussianHeatDualKernel_reindex {n : ℕ} (a : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (s t : ℝ≥0) (x y : ℝ) :
    finiteGaussianHeatDualKernel (fun i => a (e i)) s x t y =
      finiteGaussianHeatDualKernel a s x t y := by
  unfold finiteGaussianHeatDualKernel
  congr 1
  apply Fintype.sum_equiv e
  intro i
  rw [lagrange_basis_reindex e (fun j => (a j : ℂ)) i]

theorem exists_neg_permutation_of_symmetric_tuple {n : ℕ} (a : Fin n → ℝ)
    (ha : Injective a)
    (hsym : (Configuration.ofTuple a).mass.map (fun x : ℝ => -x) =
      (Configuration.ofTuple a).mass) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, a (e i) = -a i := by
  classical
  have hreflect (z : ℝ) : (Configuration.ofTuple a).mass {-z} =
      (Configuration.ofTuple a).mass {z} := by
    have hh := congrArg (fun μ : Measure ℝ => μ {z}) hsym
    rw [Measure.map_apply measurable_neg (measurableSet_singleton z)] at hh
    have he : (fun x : ℝ => -x) ⁻¹' {z} = {-z} := by ext x; simp
    rwa [he] at hh
  have hone (i : Fin n) : 1 ≤ (Configuration.ofTuple a).mass {a i} := by
    have hh := Finset.single_le_sum (s := (univ : Finset (Fin n)))
      (f := fun j => Measure.dirac (a j) {a i}) (fun j _ => bot_le) (mem_univ i)
    simpa [Configuration.ofTuple, Measure.finsetSum_apply] using hh
  have hp (i : Fin n) : ∃ j, a j = -a i := by
    by_contra! hn
    have hz : (Configuration.ofTuple a).mass {-a i} = 0 := by
      simp [Configuration.ofTuple, Measure.finsetSum_apply, Measure.dirac_apply, hn, eq_comm]
    have hh := hone i
    rw [← hreflect (a i), hz] at hh
    simp at hh
  choose f hf using hp
  have hi : Involutive f := by
    intro i
    apply ha
    rw [hf, hf, neg_neg]
  exact ⟨hi.toPerm f, hf⟩

theorem finiteGaussianHeatDualKernel_even_of_symmetric_tuple {n : ℕ}
    (a : Fin n → ℝ) (ha : Injective a)
    (hsym : (Configuration.ofTuple a).mass.map (fun x : ℝ => -x) =
      (Configuration.ofTuple a).mass) (s t : ℝ≥0) (x y : ℝ) :
    finiteGaussianHeatDualKernel a s (-x) t (-y) =
      finiteGaussianHeatDualKernel a s x t y := by
  obtain ⟨e, he⟩ := exists_neg_permutation_of_symmetric_tuple a ha hsym
  rw [← finiteGaussianHeatDualKernel_reindex a e s t (-x) (-y),
    show (fun i => a (e i)) = (fun i => -a i) from funext he]
  exact finiteGaussianHeatDualKernel_neg_nodes a s t x y

/-- The actual finite natural kernel has even diagonal whenever its
finite simple initial configuration is symmetric. -/
theorem ExtendedInitial.diagonal_even_of_finite_symmetric_naturalData
    {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration) (hv : NaturalData ξ v)
    (hfin : IsFiniteMeasure ξ.mass) (hsimple : ξ.Simple)
    (hsym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass) {t : ℝ} (ht : 0 < t) :
    ∀ x, extendedKernel v t (-x) t (-x) = extendedKernel v t x t x := by
  classical
  letI : IsFiniteMeasure ξ.mass := hfin
  obtain ⟨n, hn⟩ := ξ.exists_hasCardinality_of_isFiniteMeasure
  obtain ⟨I, a, ha, hmass⟩ := ξ.exists_ordered_countingMeasure_of_hasCardinality hsimple hn
  let e := I.equivFin.symm
  let z : Fin I.card → ℝ := fun i => a (e i)
  have htuple : Configuration.ofTuple z = ξ := by
    apply Configuration.ext_mass
    change (∑ i, Measure.dirac (a (e i))) = ξ.mass
    rw [hmass]
    change (∑ i, Measure.dirac (a (e i))) = ∑ i ∈ I, Measure.dirac (a i)
    exact (e.sum_comp (fun i : I => Measure.dirac (a i))).trans
      (Finset.sum_coe_sort I (fun i : ℤ => Measure.dirac (a i)))
  have hz : Injective z := injective_of_simple_ofTuple (htuple.symm ▸ hsimple)
  have hzsym : (Configuration.ofTuple z).mass.map (fun x : ℝ => -x) =
      (Configuration.ofTuple z).mass := by simpa only [htuple] using hsym
  have htn : t.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr ht)
  have heq (x : ℝ) : extendedKernel v t x t x =
      finiteGaussianHeatDualKernel z t.toNNReal x t.toNNReal x := by
    simpa only [Real.coe_toNNReal t ht.le] using
      v.extendedKernel_eq_finiteGaussianHeatDualKernel_of_naturalData ξ hv I a hmass ha.injOn
        e t.toNNReal t.toNNReal htn htn x x
  intro x
  rw [heq, heq]
  exact finiteGaussianHeatDualKernel_even_of_symmetric_tuple z hz hzsym _ _ x x

end
end InfiniteDyson
