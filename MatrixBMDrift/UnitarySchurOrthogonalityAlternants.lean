module

public import MatrixBMDrift.ConfluentVandermonde
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Finite alternant factors for the unitary Schur expansion

These are finite determinant identities. The factorial coefficient matrix has
entry zero when its column order exceeds the exponent, rather than interpreting
a factorial of a negative integer. The all-one divided-jet identity evaluates
the algebraic dimension factor; identifying this factor as a representation
dimension still requires the Schur representation and character construction.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators

namespace MatrixBMDrift.CompactHaarSchur
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The factorial coefficient in the exponential alternant, with its exact zero convention. -/
def factorialCoefficient (ell j : ℕ) : K :=
  if j ≤ ell then 1 / ((ell - j).factorial : K) else 0

omit [CharZero K] in
/-- The falling factorials form a monic polynomial basis, so preserve the Vandermonde. -/
theorem det_descFactorial {n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => ((ell i).descFactorial j.val : K)).det =
      (Matrix.vandermonde (fun i => (ell i : K))).det := by
  simpa only [descPochhammer_eval_eq_descFactorial] using
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i => (ell i : K)) (fun j : Fin n => descPochhammer K j.val)
      (fun j => descPochhammer_natDegree K j.val)
      (fun j => monic_descPochhammer K j.val)).symm

/-- Dividing a falling factorial by the exponent factorial gives the exponential coefficient. -/
theorem factorialCoefficient_eq_descFactorial_div (ell j : ℕ) :
    factorialCoefficient (K := K) ell j = (ell.descFactorial j : K) / (ell.factorial : K) := by
  unfold factorialCoefficient
  by_cases h : j ≤ ell
  · rw [ite_eq_left h]
    apply (div_eq_div_iff
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    simpa only [one_mul, mul_one, Nat.cast_mul, mul_comm] using
      congrArg (fun z : ℕ => (z : K)) (Nat.factorial_mul_descFactorial h).symm
  · simp [h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

/-- The exact exponential alternant coefficient determinant, including all factorial factors. -/
theorem det_factorialCoefficient {n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val).det =
      (Matrix.vandermonde (fun i => (ell i : K))).det /
        ∏ i : Fin n, ((ell i).factorial : K) := by
  let D : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => ((ell i).descFactorial j.val : K)
  have hM : (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val) =
      Matrix.of (fun i j => ((ell i).factorial : K)⁻¹ * D i j) := by
    ext i j
    simp only [Matrix.of_apply, factorialCoefficient_eq_descFactorial_div, D, div_eq_mul_inv]
    rw [mul_comm]
  rw [hM, Matrix.det_mul_column]
  change (∏ i : Fin n, ((ell i).factorial : K)⁻¹) *
    (Matrix.of fun i j : Fin n => ((ell i).descFactorial j.val : K)).det = _
  rw [det_descFactorial, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

omit [CharZero K] in
/-- Dividing the derivative-order columns yields the finite dimension alternant factor. -/
theorem det_descFactorial_div_order_factorial {n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n =>
      (ell i).descFactorial j.val / (j.val.factorial : K)).det =
      (Matrix.vandermonde (fun i => (ell i : K))).det /
        ∏ j : Fin n, (j.val.factorial : K) := by
  let D : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => ((ell i).descFactorial j.val : K)
  have hM : (Matrix.of fun i j : Fin n =>
      (ell i).descFactorial j.val / (j.val.factorial : K)) =
      Matrix.of (fun i j => (j.val.factorial : K)⁻¹ * D i j) := by
    ext i j
    simp only [Matrix.of_apply, D, div_eq_mul_inv]
    rw [mul_comm]
  rw [hM, Matrix.det_mul_row]
  change (∏ j : Fin n, (j.val.factorial : K)⁻¹) *
    (Matrix.of fun i j : Fin n => ((ell i).descFactorial j.val : K)).det = _
  rw [det_descFactorial, Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- Product form with the positive orientation `ell j - ell i` for `i < j`. -/
theorem det_factorialCoefficient_eq_prod {n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((ell j : K) - (ell i : K))) /
        ∏ i : Fin n, ((ell i).factorial : K) := by
  rw [det_factorialCoefficient, Matrix.det_vandermonde]

/-- Every coordinate in a constant row has its ordinary index as confluence order. -/
theorem confluenceOrder_const {n : ℕ} (a : ℝ) (i : Fin n) :
    confluenceOrder (fun _ : Fin n => a) i = i.val := by
  classical
  have he : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by
    ext j
    simp
  simp only [confluenceOrder, and_true, he, Fin.card_Iio]

@[simp]
theorem crossBlockVandermonde_const {n : ℕ} (a : ℝ) :
    crossBlockVandermonde (fun _ : Fin n => a) = 1 := by
  simp [crossBlockVandermonde]

/-- Divided monomial jets at one are falling factorials divided by the derivative factorial. -/
theorem dividedDerivative_monomial_one (ell j : ℕ) :
    dividedDerivative j (fun z : ℝ => z ^ ell) 1 =
      (ell.descFactorial j : ℝ) / (j.factorial : ℝ) := by
  simp [dividedDerivative, iteratedDeriv_pow]

/-- The all-one divided-jet determinant is exactly the candidate Schur dimension factor. -/
theorem det_dividedDerivative_monomials_one {n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n =>
      dividedDerivative i.val (fun z : ℝ => z ^ ell j) 1).det =
      (Matrix.vandermonde (fun i => (ell i : ℝ))).det /
        ∏ j : Fin n, (j.val.factorial : ℝ) := by
  simp_rw [dividedDerivative_monomial_one]
  have h := det_descFactorial_div_order_factorial (K := ℝ) ell
  rw [← Matrix.det_transpose] at h
  exact h

/-- The repository's confluent alternant evaluated at the literal all-one row. -/
theorem singleAlternant_monomials_one {n : ℕ} (ell : Fin n → ℕ) :
    singleAlternant (fun j : Fin n => fun z : ℝ => z ^ ell j) (fun _ => 1) =
      (Matrix.vandermonde (fun i => (ell i : ℝ))).det /
        ∏ j : Fin n, (j.val.factorial : ℝ) := by
  simp only [singleAlternant, confluenceOrder_const, crossBlockVandermonde_const, div_one]
  exact det_dividedDerivative_monomials_one ell

/-- The ordinary monomial alternant has value one at the all-one row, checked against
`ConfluentVandermonde` as well as the divided-jet convention. -/
theorem singleAlternant_standard_monomials_one (n : ℕ) :
    singleAlternant (fun j : Fin n => fun z : ℝ => z ^ j.val) (fun _ => 1) = 1 := by
  rw [singleAlternant, MatrixBMDrift.det_dividedDerivative_monomials,
    crossBlockVandermonde_const, div_one]

/-- Increasing exponents give the positive Vandermonde orientation used in the Schur expansion. -/
theorem det_vandermonde_natCast_pos {n : ℕ} {ell : Fin n → ℕ} (hell : StrictMono ell) :
    0 < (Matrix.vandermonde (fun i => (ell i : ℝ))).det := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  apply sub_pos.mpr
  exact_mod_cast hell (Finset.mem_Ioi.mp hj)

/-- The exponential coefficient is strictly positive at every strictly increasing exponent row. -/
theorem det_factorialCoefficient_pos {n : ℕ} {ell : Fin n → ℕ} (hell : StrictMono ell) :
    0 < (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell i) j.val).det := by
  rw [det_factorialCoefficient]
  exact div_pos (det_vandermonde_natCast_pos hell)
    (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The finite all-one dimension factor is strictly positive for increasing exponents. -/
theorem singleAlternant_monomials_one_pos {n : ℕ} {ell : Fin n → ℕ} (hell : StrictMono ell) :
    0 < singleAlternant (fun j : Fin n => fun z : ℝ => z ^ ell j) (fun _ => 1) := by
  rw [singleAlternant_monomials_one]
  exact div_pos (det_vandermonde_natCast_pos hell)
    (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Cancellation of the common Vandermonde gives the coefficient-to-dimension ratio. -/
theorem factorialCoefficient_div_singleAlternant_one
    {n : ℕ} {ell : Fin n → ℕ} (hell : StrictMono ell) :
    (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell i) j.val).det /
      singleAlternant (fun j : Fin n => fun z : ℝ => z ^ ell j) (fun _ => 1) =
        (∏ j : Fin n, (j.val.factorial : ℝ)) /
          ∏ i : Fin n, ((ell i).factorial : ℝ) := by
  rw [det_factorialCoefficient, singleAlternant_monomials_one]
  have hv : (Matrix.vandermonde (fun i => (ell i : ℝ))).det ≠ 0 :=
    ne_of_gt (det_vandermonde_natCast_pos hell)
  field_simp

end
end MatrixBMDrift.CompactHaarSchur
