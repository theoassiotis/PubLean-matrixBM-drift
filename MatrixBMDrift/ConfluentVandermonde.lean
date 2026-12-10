module

public import MatrixBMDrift.MatrixBesselNormalization
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The confluent Vandermonde determinant

The monic Newton polynomials change the monomial columns by a triangular
matrix of determinant one. Their divided jets give exactly the cross-block
Vandermonde, even at repeated nodes.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace MatrixBMDrift

private noncomputable def newtonPolynomial {n : ℕ} (x : Row n) (j : Fin n) : ℝ[X] :=
  ∏ k ∈ Finset.Iio j, (X - C (x k))

private theorem newtonPolynomial_monic {n : ℕ} (x : Row n) (j : Fin n) :
    (newtonPolynomial x j).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))

private theorem newtonPolynomial_natDegree {n : ℕ} (x : Row n) (j : Fin n) :
    (newtonPolynomial x j).natDegree = j.val := by
  rw [newtonPolynomial, Polynomial.natDegree_prod_of_monic _ _
    (fun k _ => Polynomial.monic_X_sub_C (x k))]
  simp [Fin.card_Iio]

private theorem dividedDerivative_newtonPolynomial {n : ℕ} (x : Row n)
    (i j : Fin n) (r : ℕ)
    (hr : r ≤ ((Finset.Iio j).filter (fun k => x k = x i)).card) :
    dividedDerivative r (fun z => (newtonPolynomial x j).eval z) (x i) =
      if r = ((Finset.Iio j).filter (fun k => x k = x i)).card then
        ∏ k ∈ (Finset.Iio j).filter (fun k => x k ≠ x i), (x i - x k) else 0 := by
  classical
  let g : ℝ → ℝ := fun z =>
    ∏ k ∈ (Finset.Iio j).filter (fun k => x k ≠ x i), (z + x i - x k)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    unfold g
    apply contDiff_prod
    fun_prop
  have hshift : dividedDerivative r (fun z => (newtonPolynomial x j).eval (z + x i)) 0 =
      dividedDerivative r (fun z => (newtonPolynomial x j).eval z) (x i) := by
    have hs := congrFun
      (iteratedDeriv_comp_add_const (n := r)
        (f := fun z : ℝ => (newtonPolynomial x j).eval z) (s := x i)) (0 : ℝ)
    simp only [zero_add] at hs
    unfold dividedDerivative
    rw [hs]
  rw [← hshift]
  have hfun : (fun z => (newtonPolynomial x j).eval (z + x i)) =
      fun z => z ^ ((Finset.Iio j).filter (fun k => x k = x i)).card * g z := by
    funext z
    simp only [newtonPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Iio j) (fun k => x k = x i)]
    congr 1
    calc
      _ = ∏ _k ∈ (Finset.Iio j).filter (fun k => x k = x i), z := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [(Finset.mem_filter.mp hk).2]
      _ = _ := by rw [Finset.prod_const]
  rw [hfun, dividedDerivative_pow_mul_zero _ hg hr]
  simp [g]

private theorem confluenceOrder_eq_card_filter_Iio {n : ℕ} (x : Row n) (i : Fin n) :
    confluenceOrder x i = ((Finset.Iio i).filter (fun k => x k = x i)).card := by
  classical
  unfold confluenceOrder
  congr 1
  ext k
  simp

private theorem newtonJet_zero {n : ℕ} (x : Row n) {i j : Fin n} (hij : i < j) :
    dividedDerivative (confluenceOrder x i) (fun z => (newtonPolynomial x j).eval z) (x i) = 0 := by
  classical
  rw [confluenceOrder_eq_card_filter_Iio]
  have hs : (Finset.Iio i).filter (fun k => x k = x i) ⊂
      (Finset.Iio j).filter (fun k => x k = x i) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Iio] at hk ⊢
      exact ⟨hk.1.trans hij, hk.2⟩
    · intro he
      have hi : i ∈ (Finset.Iio j).filter (fun k => x k = x i) := by simp [hij]
      rw [← he] at hi
      simp at hi
  have hc := Finset.card_lt_card hs
  rw [dividedDerivative_newtonPolynomial x i j _ hc.le, ite_eq_right hc.ne]

private theorem newtonJet_diag {n : ℕ} (x : Row n) (i : Fin n) :
    dividedDerivative (confluenceOrder x i) (fun z => (newtonPolynomial x i).eval z) (x i) =
      ∏ k ∈ (Finset.Iio i).filter (fun k => x k ≠ x i), (x i - x k) := by
  classical
  rw [confluenceOrder_eq_card_filter_Iio, dividedDerivative_newtonPolynomial x i i _ le_rfl,
    ite_eq_left rfl]

private theorem newtonPolynomial_eval_sum {n : ℕ} (x : Row n) (j : Fin n) :
    (fun z => (newtonPolynomial x j).eval z) =
      fun z => ∑ k : Fin n, (newtonPolynomial x j).coeff k.val * z ^ k.val := by
  funext z
  let p := newtonPolynomial x j
  change p.eval z = _
  have h := congrArg (Polynomial.eval z) (p.as_sum_range_C_mul_X_pow'
    ((newtonPolynomial_natDegree x j).trans_lt j.isLt))
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (newtonPolynomial x j).coeff k * z ^ k)]
  simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] using h

/-- Divided monomial jets have exactly the Vandermonde over distinct
node pairs, with multiplicities inherited from the original row. -/
theorem det_dividedDerivative_monomials {n : ℕ} (x : Row n) :
    (Matrix.of fun i (j : Fin n) =>
      dividedDerivative (confluenceOrder x i) (fun z => z ^ j.val) (x i)).det =
        crossBlockVandermonde x := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun z => z ^ j.val) (x i)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j =>
    (newtonPolynomial x j).coeff k.val
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun z => (newtonPolynomial x j).eval z) (x i)
  have hB : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · have h (j : Fin n) : B j j = 1 := by
        change (newtonPolynomial x j).coeff j.val = 1
        rw [← newtonPolynomial_natDegree x j]
        exact (newtonPolynomial_monic x j).coeff_natDegree
      simp [h]
    · intro i j hij
      change (newtonPolynomial x j).coeff i.val = 0
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simpa [newtonPolynomial_natDegree x j] using hij
  have hC : C.det = crossBlockVandermonde x := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [C, Matrix.of_apply, newtonJet_diag]
      unfold crossBlockVandermonde
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      have hs : (Finset.Iio i).filter (fun k => x k ≠ x i) =
          Finset.univ.filter (fun k => k < i ∧ x k ≠ x i) := by
        ext k
        simp
      rw [hs, Finset.prod_filter]
    · intro i j hij
      exact newtonJet_zero x (show i < j from hij)
  have hp : A * B = C := by
    ext i j
    simp only [Matrix.mul_apply, A, B, C, Matrix.of_apply]
    rw [newtonPolynomial_eval_sum, dividedDerivative,
      iteratedDeriv_fun_sum (f := fun k : Fin n => fun z : ℝ => (newtonPolynomial x j).coeff k.val * z ^ k.val)
        (fun k _ => by fun_prop), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDeriv_const_mul_field]
    unfold dividedDerivative
    ring
  change A.det = _
  rw [← hC, ← hp, Matrix.det_mul, hB, mul_one]

theorem crossBlockVandermonde_ne_zero {n : ℕ} (x : Row n) :
    crossBlockVandermonde x ≠ 0 := by
  classical
  unfold crossBlockVandermonde
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · rename_i h
    exact sub_ne_zero.mpr h.2.symm
  · exact one_ne_zero

end MatrixBMDrift
