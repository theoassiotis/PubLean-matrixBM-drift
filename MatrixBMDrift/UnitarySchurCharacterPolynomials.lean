module

public import MatrixBMDrift.UnitarySchurCharacterLattice
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! The ordinary Vandermonde takes symmetric integral weight polynomials
into the integral alternating coefficient lattice. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MvPolynomial

namespace MatrixBMDrift.CompactHaarSchur

/-- The positively oriented ordinary Vandermonde as an integer polynomial. -/
def vandermondePolynomial (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ j.val).det

@[simp] theorem eval_vandermondePolynomial {n : ℕ} (z : Fin n → ℂ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) z (vandermondePolynomial n) =
      (Matrix.of fun i j : Fin n => z i ^ j.val).det := by
  rw [vandermondePolynomial, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply]

/-- Permuting the variables gives exactly the permutation sign. -/
theorem rename_vandermondePolynomial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermondePolynomial n) =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * vandermondePolynomial n := by
  rw [vandermondePolynomial, AlgHom.map_det]
  have hm : (MvPolynomial.rename σ).mapMatrix
      (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)^j.val) =
      (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)^j.val).submatrix σ id := by
    ext i j
    simp
  rw [hm]
  have hC : (MvPolynomial.C (Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) :=
    map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) _
  rw [hC]
  simpa only [vandermondePolynomial] using
    Matrix.det_permute σ (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)^j.val)

/-- A symmetric polynomial times the ordinary Vandermonde is alternating. -/
theorem rename_mul_vandermondePolynomial {n : ℕ}
    {p : MvPolynomial (Fin n) ℤ} (hp : p.IsSymmetric) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (p * vandermondePolynomial n) =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * (p * vandermondePolynomial n) := by
  rw [map_mul, hp σ, rename_vandermondePolynomial]
  ring

/-- A bounded exponent row as a monomial exponent in `MvPolynomial`. -/
def boundedExponentFinsupp {n M : ℕ} (f : BoundedExponentRow n M) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (f i).val)

@[simp] theorem boundedExponentFinsupp_apply {n M : ℕ}
    (f : BoundedExponentRow n M) (i : Fin n) : boundedExponentFinsupp f i = (f i).val := rfl

/-- Restrict polynomial coefficients to a finite exponent box. -/
def boundedPolynomialCoefficients {n M : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    BoundedExponentRow n M → ℤ := fun f => p.coeff (boundedExponentFinsupp f)

/-- The concrete Vandermonde product has the exact signed integral coefficient action. -/
theorem hasAlternatingCoefficients_mul_vandermondePolynomial {n M : ℕ}
    {p : MvPolynomial (Fin n) ℤ} (hp : p.IsSymmetric) :
    HasAlternatingCoefficients
      (boundedPolynomialCoefficients (M := M) (p * vandermondePolynomial n)) := by
  intro f σ
  have hmap : (boundedExponentFinsupp (f ∘ σ)).mapDomain σ = boundedExponentFinsupp f := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply, Function.comp_def]
  have hcoeff := MvPolynomial.coeff_rename_mapDomain σ σ.injective
    (p * vandermondePolynomial n) (boundedExponentFinsupp (f ∘ σ))
  rw [hmap, rename_mul_vandermondePolynomial hp σ, MvPolynomial.coeff_C_mul] at hcoeff
  exact hcoeff.symm

/-- A finite exponent box gives the exact evaluation polynomial when it contains the support. -/
theorem eval₂_eq_boundedWeightPolynomial {n M : ℕ}
    (p : MvPolynomial (Fin n) ℤ)
    (hbound : ∀ e ∈ p.support, ∀ i, e i < M) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) z p =
      boundedWeightPolynomial (boundedPolynomialCoefficients (M := M) p) z := by
  classical
  let B : Finset (Fin n →₀ ℕ) := Finset.univ.image
    (boundedExponentFinsupp : BoundedExponentRow n M → Fin n →₀ ℕ)
  have hB : p.support ⊆ B := by
    intro e he
    apply Finset.mem_image.mpr
    refine ⟨(fun i => ⟨e i, hbound e he i⟩), Finset.mem_univ _, ?_⟩
    ext i
    rfl
  rw [MvPolynomial.eval₂_eq']
  change (∑ e ∈ p.support, (p.coeff e : ℂ) * ∏ i, z i ^ e i) = _
  have hsum : (∑ e ∈ p.support, (p.coeff e : ℂ) * ∏ i, z i ^ e i) =
      ∑ e ∈ B, (p.coeff e : ℂ) * ∏ i, z i ^ e i := by
    apply Finset.sum_subset hB
    intro e _ he
    have hz : p.coeff e = 0 := by simpa using he
    simp [hz]
  rw [hsum]
  unfold B
  rw [Finset.sum_image]
  · rfl
  · intro f _ g _ hfg
    funext i
    apply Fin.ext
    exact congrArg (fun e : Fin n →₀ ℕ => e i) hfg

/-- Total degree supplies a canonical finite exponent box, including the zero polynomial. -/
theorem exponent_lt_totalDegree_succ {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (e : Fin n →₀ ℕ) (he : e ∈ p.support) (i : Fin n) : e i < p.totalDegree + 1 := by
  have hi : e i ≤ e.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype]
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    · simp
  exact Nat.lt_succ_of_le (hi.trans (MvPolynomial.le_totalDegree he))

/-- Canonical finite-box coefficients reconstruct every integer polynomial exactly. -/
theorem eval₂_eq_canonical_boundedWeightPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) z p =
      boundedWeightPolynomial
        (boundedPolynomialCoefficients (M := p.totalDegree + 1) p) z :=
  eval₂_eq_boundedWeightPolynomial p (exponent_lt_totalDegree_succ p) z

end MatrixBMDrift.CompactHaarSchur
