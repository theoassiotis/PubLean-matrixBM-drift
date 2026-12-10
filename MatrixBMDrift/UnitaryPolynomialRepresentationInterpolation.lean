module

public import MatrixBMDrift.UnitaryPolynomialRepresentation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm

/-! Algebraic continuation from scalar unitary parameters. This is a
finite polynomial argument, not an unproved analytic-density assumption. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Polynomial
open scoped BigOperators

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

private def cayleyCircle (x : ℝ) : ℂ := ((x : ℂ)+Complex.I) / ((x : ℂ)-Complex.I)

private theorem cayleyCircle_den_ne_zero (x : ℝ) : (x : ℂ)-Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

private theorem cayleyCircle_normSq (x : ℝ) : Complex.normSq (cayleyCircle x) = 1 := by
  unfold cayleyCircle
  rw [Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hp : 0 < x*x+1 := by nlinarith [sq_nonneg x]
  field_simp
  nlinarith

private theorem cayleyCircle_injective : Function.Injective cayleyCircle := by
  intro a b hab
  have h := (div_eq_div_iff (cayleyCircle_den_ne_zero a)
    (cayleyCircle_den_ne_zero b)).mp hab
  have hi := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul, mul_neg] at hi
  linarith

/-- Infinitely many complex scalar parameters are unitary. -/
theorem infinite_complex_unit_circle : Set.Infinite {z : ℂ | Complex.normSq z = 1} := by
  apply (Set.infinite_range_of_injective cayleyCircle_injective).mono
  rintro z ⟨x, rfl⟩
  exact cayleyCircle_normSq x

/-- A scalar polynomial vanishing on all unitary parameters vanishes
identically. No degree bound or nonzero-dimensional convention is required. -/
theorem polynomial_eq_zero_of_unit_circle (p : Polynomial ℂ)
    (hp : ∀ z : ℂ, Complex.normSq z = 1 → p.eval z = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  exact infinite_complex_unit_circle.mono fun z hz => hp z hz

/-- Membership of a finite polynomial vector curve in a complex subspace
extends from all unitary scalar parameters to every complex parameter. -/
theorem polynomial_curve_mem_of_unit_circle
    {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (S : Submodule ℂ E) (c : ι → E) (e : ι → ℕ)
    (h : ∀ z : ℂ, Complex.normSq z = 1 → ∑ i, z^(e i) • c i ∈ S) :
    ∀ z : ℂ, ∑ i, z^(e i) • c i ∈ S := by
  intro z
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro l hl
  let p : Polynomial ℂ := ∑ i, Polynomial.C (l (c i)) * Polynomial.X^(e i)
  have heval (w : ℂ) : p.eval w = l (∑ i, w^(e i) • c i) := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hp : p = 0 := polynomial_eq_zero_of_unit_circle p (fun w hw => by
    rw [heval]
    exact (Submodule.mem_dualAnnihilator (W := S) l).mp hl _ (h w hw))
  rw [← heval, hp]
  simp

/-- Tensor powers preserve literal diagonal matrices. -/
theorem tensorPowerMatrix_diagonal {ι : Type*} [DecidableEq ι]
    (r : ℕ) (d : ι → ℂ) :
    tensorPowerMatrix r (Matrix.diagonal d) =
      Matrix.diagonal (fun w : Fin r → ι => ∏ a, d (w a)) := by
  classical
  ext i j
  simp only [tensorPowerMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- Scale a single coordinate of the defining space. -/
def coordinateScale {ι : Type*} [DecidableEq ι] (j : ι) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => if i = j then z else 1)

/-- Multiplicity of one defining-space coordinate in a tensor word. -/
def wordCount {ι : Type*} [DecidableEq ι] {r : ℕ} (j : ι) (w : Fin r → ι) : ℕ :=
  (Finset.univ.filter (fun a => w a = j)).card

/-- Varying a single diagonal coordinate gives a finite vector polynomial. -/
theorem tensorPowerMatrix_coordinateScale_curve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (j : ι) (z : ℂ) (v : (Fin r → ι) → ℂ) :
    tensorPowerMatrix r (coordinateScale j z) *ᵥ v =
      ∑ w : Fin r → ι, z^(wordCount j w) • Pi.single w (v w) := by
  classical
  rw [coordinateScale, tensorPowerMatrix_diagonal]
  ext w
  simp [Matrix.mulVec_diagonal, wordCount, Finset.prod_ite, Pi.single_apply]

theorem coordinateScale_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (z : ℂ) (hz : Complex.normSq z = 1) :
    coordinateScale j z ∈ Matrix.unitaryGroup ι ℂ := by
  apply Matrix.diagonal_mem_unitary.mpr
  rw [Pi.mem_unitary_iff]
  intro i
  by_cases hi : i = j
  · simp only [hi, ↓reduceIte]
    have hh : star z * z = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz]
      rfl
    exact ⟨hh, by simpa only [mul_comm] using hh⟩
  · simp only [ite_eq_right hi]
    exact (unitary ℂ).one_mem

/-- A subspace invariant under the unitary tensor action is invariant
under arbitrary complex scalings of every defining-space coordinate. -/
theorem coordinateScale_invariant_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (S : Submodule ℂ ((Fin r → ι) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup ι ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    ∀ j : ι, ∀ z : ℂ, ∀ v ∈ S, tensorPowerMatrix r (coordinateScale j z) *ᵥ v ∈ S := by
  intro j z v hv
  rw [tensorPowerMatrix_coordinateScale_curve]
  apply polynomial_curve_mem_of_unit_circle S (fun w => Pi.single w (v w)) (wordCount j) _ z
  intro w hw
  rw [← tensorPowerMatrix_coordinateScale_curve]
  exact hS ⟨coordinateScale j w, coordinateScale_mem_unitary j w hw⟩ v hv

/-- Unitary tensor invariance extends to every diagonal matrix, including
singular and non-real diagonal matrices. -/
theorem diagonal_invariant_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (S : Submodule ℂ ((Fin r → ι) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup ι ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S) :
    ∀ d : ι → ℂ, ∀ v ∈ S, tensorPowerMatrix r (Matrix.diagonal d) *ᵥ v ∈ S := by
  classical
  intro d
  have hs : ∀ s : Finset ι, ∀ v ∈ S,
      tensorPowerMatrix r (Matrix.diagonal (fun i => if i ∈ s then d i else 1)) *ᵥ v ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      simpa using hv
    | @insert j s hj ih =>
      intro v hv
      have hm : Matrix.diagonal (fun i => if i ∈ insert j s then d i else 1) =
          coordinateScale j (d j) * Matrix.diagonal (fun i => if i ∈ s then d i else 1) := by
        rw [coordinateScale, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = j
        · subst i
          simp [hj]
        · simp [hi]
      rw [hm, tensorPowerMatrix_mul, ← Matrix.mulVec_mulVec]
      exact coordinateScale_invariant_of_unitary r S hS j (d j) _ (ih v hv)
  simpa using hs Finset.univ

end MatrixBMDrift.UnitaryPolynomialRepresentation
