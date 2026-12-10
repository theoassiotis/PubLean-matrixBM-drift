module

public import MatrixBMDrift.UnitarySchurOrthogonality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Concrete tensor-power matrix representations. The indices are words,
so degree zero and dimension zero retain their literal finite-dimensional
meaning. No irreducibility or Schur-character identity is assumed here. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- The word-basis matrix of the natural tensor-power action. -/
def tensorPowerMatrix {ι R : Type*} [CommSemiring R] (r : ℕ) (A : Matrix ι ι R) :
    Matrix (Fin r → ι) (Fin r → ι) R :=
  fun i j => ∏ a : Fin r, A (i a) (j a)

@[simp] theorem tensorPowerMatrix_apply {ι R : Type*} [CommSemiring R]
    (r : ℕ) (A : Matrix ι ι R) (i j : Fin r → ι) :
    tensorPowerMatrix r A i j = ∏ a : Fin r, A (i a) (j a) := rfl

@[simp] theorem tensorPowerMatrix_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (r : ℕ) : tensorPowerMatrix r (1 : Matrix ι ι R) = 1 := by
  classical
  ext i j
  simp only [tensorPowerMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- The natural tensor-power action is multiplicative on all matrices,
including singular matrices. -/
@[simp] theorem tensorPowerMatrix_mul {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (r : ℕ) (A B : Matrix ι ι R) :
    tensorPowerMatrix r (A*B) = tensorPowerMatrix r A * tensorPowerMatrix r B := by
  classical
  ext i j
  simp only [tensorPowerMatrix_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact Finset.prod_mul_distrib

/-- The tensor-power action as a genuine matrix-monoid representation. -/
def tensorPowerMatrixHom {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (r : ℕ) :
    Matrix ι ι R →* Matrix (Fin r → ι) (Fin r → ι) R where
  toFun := tensorPowerMatrix r
  map_one' := tensorPowerMatrix_one r
  map_mul' := tensorPowerMatrix_mul r

@[simp] theorem tensorPowerMatrix_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (r p : ℕ) (A : Matrix ι ι R) :
    tensorPowerMatrix r (A^p) = (tensorPowerMatrix r A)^p :=
  (tensorPowerMatrixHom r).map_pow A p

/-- The character of the full tensor power is the corresponding power of
the defining character. -/
theorem trace_tensorPowerMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (r : ℕ) (A : Matrix ι ι R) :
    (tensorPowerMatrix r A).trace = A.trace^r := by
  classical
  unfold Matrix.trace Matrix.diag
  simp only [tensorPowerMatrix_apply]
  simpa using (Fintype.prod_sum (fun (_ : Fin r) (j : ι) => A j j)).symm

@[simp] theorem tensorPowerMatrix_conjTranspose {ι R : Type*}
    [CommSemiring R] [StarRing R] (r : ℕ) (A : Matrix ι ι R) :
    tensorPowerMatrix r Aᴴ = (tensorPowerMatrix r A)ᴴ := by
  ext i j
  simp [tensorPowerMatrix, Matrix.conjTranspose_apply, star_prod]

/-- Tensor powers of a unitary matrix remain unitary in the word basis. -/
theorem tensorPowerMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (U : Matrix.unitaryGroup ι ℂ) :
    tensorPowerMatrix r (U : Matrix ι ι ℂ) ∈
      Matrix.unitaryGroup (Fin r → ι) ℂ := by
  rw [Unitary.mem_iff]
  change (tensorPowerMatrix r (U : Matrix ι ι ℂ))ᴴ *
      tensorPowerMatrix r (U : Matrix ι ι ℂ) = 1 ∧
    tensorPowerMatrix r (U : Matrix ι ι ℂ) *
      (tensorPowerMatrix r (U : Matrix ι ι ℂ))ᴴ = 1
  have h1 : (U.val)ᴴ * U.val = 1 := U.property.1
  have h2 : U.val * (U.val)ᴴ = 1 := U.property.2
  rw [← tensorPowerMatrix_conjTranspose, ← tensorPowerMatrix_mul,
    ← tensorPowerMatrix_mul, h1, h2, tensorPowerMatrix_one]
  exact ⟨rfl, rfl⟩

/-- The concrete continuous unitary tensor-power representation. -/
def tensorPowerUnitaryHom {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Matrix.unitaryGroup ι ℂ →* Matrix.unitaryGroup (Fin r → ι) ℂ where
  toFun U := ⟨tensorPowerMatrix r (U : Matrix ι ι ℂ), tensorPowerMatrix_mem_unitary r U⟩
  map_one' := by apply Subtype.ext; exact tensorPowerMatrix_one r
  map_mul' U V := by apply Subtype.ext; exact tensorPowerMatrix_mul r U.val V.val

@[fun_prop] theorem continuous_tensorPowerMatrix {ι : Type*} [Fintype ι]
    (r : ℕ) : Continuous (tensorPowerMatrix (ι := ι) (R := ℂ) r) := by
  unfold tensorPowerMatrix
  fun_prop

@[fun_prop] theorem continuous_tensorPowerUnitaryHom {ι : Type*} [Fintype ι]
    [DecidableEq ι] (r : ℕ) : Continuous (tensorPowerUnitaryHom (ι := ι) r) := by
  exact ((continuous_tensorPowerMatrix r).comp continuous_subtype_val).subtype_mk _

end MatrixBMDrift.UnitaryPolynomialRepresentation
