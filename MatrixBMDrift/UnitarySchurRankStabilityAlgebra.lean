module
public import MatrixBMDrift.UnitaryTraceSchur
public import MatrixBMDrift.RectangularBessel

/-! # Exponent padding and coefficient stability for rectangular Schur expansion -/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace MatrixBMDrift.CompactHaarSchur

/-- The exponent row corresponding to adjoining m leading zero variables. -/
def prependStandardExponents {n : ℕ} (m : ℕ) (ell : Fin n → ℕ) : Fin (m+n) → ℕ :=
  Fin.append (fun i : Fin m => i.val) (fun i => m + ell i)

@[simp] theorem prependStandardExponents_castAdd {m n : ℕ} (ell : Fin n → ℕ) (i : Fin m) :
    prependStandardExponents m ell (i.castAdd n) = i.val := by simp [prependStandardExponents]

@[simp] theorem prependStandardExponents_natAdd {m n : ℕ} (ell : Fin n → ℕ) (i : Fin n) :
    prependStandardExponents m ell (i.natAdd m) = m + ell i := by simp [prependStandardExponents]

lemma strictMono_prependStandardExponents {m n : ℕ} {ell : Fin n → ℕ}
    (hell : StrictMono ell) : StrictMono (prependStandardExponents m ell) := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · simp only [prependStandardExponents_castAdd]
    intro h
    exact show a.val < b.val from h
  · intro _
    simp only [prependStandardExponents_castAdd, prependStandardExponents_natAdd]
    omega
  · intro h
    have ha : m + a.val < b.val := h
    omega
  · intro h
    have hab : a < b := by change a.val < b.val; have h' : m + a.val < m + b.val := h; omega
    simpa using Nat.add_lt_add_left (hell hab) m

/-- Leading standard exponents add no homogeneous degree. -/
theorem exponentDegree_prependStandardExponents {m n : ℕ} (ell : Fin n → ℕ) :
    exponentDegree (prependStandardExponents m ell) = exponentDegree ell := by
  unfold exponentDegree
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [prependStandardExponents_castAdd, prependStandardExponents_natAdd,
    Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

lemma factorialCoefficient_add_both {K : Type*} [Field K] (m ell j : ℕ) :
    factorialCoefficient (K := K) (m+ell) (m+j) = factorialCoefficient ell j := by
  unfold factorialCoefficient
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]

/-- The forced standard exponent block has determinant one and leaves the
factorial coefficient determinant unchanged, in any characteristic-zero field. -/
theorem det_factorialCoefficient_prependStandardExponents {K : Type*} [Field K]
    {m n : ℕ} (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin (m+n) =>
      factorialCoefficient (K := K) (prependStandardExponents m ell i) j.val).det =
        (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val).det := by
  classical
  let A : Matrix (Fin (m+n)) (Fin (m+n)) K :=
    Matrix.of fun i j => factorialCoefficient (K := K) (prependStandardExponents m ell i) j.val
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => factorialCoefficient (K := K) i.val j.val
  let C := A.submatrix (Fin.natAdd m) (Fin.castAdd n)
  let D : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => factorialCoefficient (K := K) (ell i) j.val
  have hA : A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks B 0 C D := by
    ext (i | i) (j | j)
    · simp [A, B]
    · have hij : ¬ m + j.val ≤ i.val := by omega
      simp [A, factorialCoefficient, hij]
    · simp [C]
    · simp [A, D, factorialCoefficient_add_both]
  have hB : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [B, factorialCoefficient]
    · intro i j hij
      change i < j at hij
      simp [B, factorialCoefficient, not_le_of_gt hij]
  change A.det = D.det
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hA,
    Matrix.det_fromBlocks_zero₁₂, hB, one_mul]

/-- Exact splitting of the dimension-to-factorial ratio after exponent padding. -/
theorem factorialProductRatio_prependStandardExponents {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (ell : Fin n → ℕ) :
    (∏ j : Fin (m+n), (j.val.factorial : K)) /
        (∏ i : Fin (m+n), ((prependStandardExponents m ell i).factorial : K)) =
      (∏ j : Fin n, ((m+j.val).factorial : K)) /
        (∏ i : Fin n, ((m+ell i).factorial : K)) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, prependStandardExponents_castAdd,
    prependStandardExponents_natAdd]
  exact mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr
    (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)))

end MatrixBMDrift.CompactHaarSchur
