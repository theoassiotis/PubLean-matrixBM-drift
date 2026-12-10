module

public import MatrixBMDrift.UnitarySchurCharacterPolynomials
public import MatrixBMDrift.UnitaryTraceSchur
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact finite coefficients of a power of the defining trace times Vandermonde. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open scoped BigOperators

namespace MatrixBMDrift.CompactHaarSchur

/-- An arbitrary natural exponent row as a monomial exponent. -/
def natExponentFinsupp {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp] theorem natExponentFinsupp_apply {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    natExponentFinsupp a i = a i := rfl

/-- The monomial-product and finitely supported exponent conventions agree exactly. -/
theorem prod_X_pow_eq_natExponentMonomial {K : Type*} [CommSemiring K]
    {n : ℕ} (a : Fin n → ℕ) :
    (∏ i, (X i : MvPolynomial (Fin n) K)^a i) = monomial (natExponentFinsupp a) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · rfl
  · simp

/-- The exact multinomial coefficient over a characteristic-zero field. -/
theorem coeff_sum_X_pow_eq_factorial_div {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : Fin n → ℕ) (r : ℕ) (ha : ∑ i, a i = r) :
    (((∑ i : Fin n, X i : MvPolynomial (Fin n) K)^r).coeff (natExponentFinsupp a)) =
      (r.factorial : K) / ∏ i, ((a i).factorial : K) := by
  classical
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype]
  have hsum : (natExponentFinsupp a).sum (fun _ k => k) = r := by
    rw [Finsupp.sum_fintype]
    · exact ha
    · simp
  rw [ite_eq_left hsum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i)))).mpr
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) a
  rw [ha] at h
  rw [mul_comm]
  exact_mod_cast h

/-- Coefficient of a shifted trace power, with the exact triangular zero convention. -/
theorem coeff_sum_X_pow_mul_monomial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (ell delta : Fin n → ℕ) (r : ℕ)
    (hdegree : ∑ i, ell i = r + ∑ i, delta i) :
    (((∑ i : Fin n, X i : MvPolynomial (Fin n) K)^r *
      ∏ i : Fin n, X i ^ delta i).coeff (natExponentFinsupp ell)) =
        (r.factorial : K) * ∏ i : Fin n, factorialCoefficient (K := K) (ell i) (delta i) := by
  classical
  rw [prod_X_pow_eq_natExponentMonomial, MvPolynomial.coeff_mul_monomial']
  by_cases hle : ∀ i, delta i ≤ ell i
  · have hle' : natExponentFinsupp delta ≤ natExponentFinsupp ell := by
      exact hle
    rw [ite_eq_left hle', mul_one]
    have hsub : natExponentFinsupp ell - natExponentFinsupp delta =
        natExponentFinsupp (fun i => ell i - delta i) := by ext i; rfl
    rw [hsub, coeff_sum_X_pow_eq_factorial_div]
    · simp only [factorialCoefficient, hle, ↓reduceIte,
        Finset.prod_inv_distrib, div_eq_mul_inv, one_mul]
    · rw [Finset.sum_tsub_distrib _ (fun i _ => hle i), hdegree, Nat.add_sub_cancel]
  · have hle' : ¬ natExponentFinsupp delta ≤ natExponentFinsupp ell := hle
    rw [ite_eq_right hle']
    obtain ⟨i, hi⟩ := not_forall.mp hle
    have hz : (∏ i : Fin n, factorialCoefficient (K := K) (ell i) (delta i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [factorialCoefficient, hi]
    rw [hz, mul_zero]

/-- A finite power of the defining trace multiplied by the ordinary Vandermonde. -/
def powerSumVandermondePolynomial (K : Type*) [CommRing K] (n r : ℕ) :
    MvPolynomial (Fin n) K :=
  (∑ i : Fin n, X i)^r *
    (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) K)^j.val).det

/-- The finite homogeneous multiplicity coefficient, with every factorial explicit. -/
theorem coeff_powerSumVandermondePolynomial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (ell : Fin n → ℕ) (r : ℕ)
    (hdegree : ∑ i, ell i = r + ∑ i : Fin n, i.val) :
    (powerSumVandermondePolynomial K n r).coeff (natExponentFinsupp ell) =
      (r.factorial : K) *
        (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val).det := by
  classical
  have hv : (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) K)^j.val).det =
      ∑ σ : Equiv.Perm (Fin n),
        C ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, X i ^ (σ i).val := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    congr 1
  unfold powerSumVandermondePolynomial
  rw [hv, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hperm : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val := Equiv.sum_comp σ Fin.val
  have hc := coeff_sum_X_pow_mul_monomial (K := K) ell (fun i => (σ i).val) r
    (by simpa only [hperm] using hdegree)
  have heq : (∑ i : Fin n, (X i : MvPolynomial (Fin n) K))^r *
      (C ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, X i ^ (σ i).val) =
      C ((Equiv.Perm.sign σ : ℤ) : K) *
        ((∑ i : Fin n, X i)^r * ∏ i : Fin n, X i ^ (σ i).val) := by ring
  rw [heq, MvPolynomial.coeff_C_mul, hc]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  ring

/-- The trace-power alternant is homogeneous in exactly its tensor degree plus
staircase degree. -/
theorem powerSumVandermondePolynomial_homogeneous {K : Type*} [CommRing K]
    (n r : ℕ) :
    (powerSumVandermondePolynomial K n r).IsHomogeneous (r + ∑ i : Fin n, i.val) := by
  classical
  unfold powerSumVandermondePolynomial
  apply MvPolynomial.IsHomogeneous.mul
  · simpa only [one_mul] using
      (MvPolynomial.IsHomogeneous.sum Finset.univ (fun i : Fin n => (X i : MvPolynomial (Fin n) K))
        1 (fun i _ => MvPolynomial.isHomogeneous_X K i)).pow r
  · rw [← Matrix.det_transpose, Matrix.det_apply']
    apply MvPolynomial.IsHomogeneous.sum
    intro σ _
    have hC : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) K)) =
        C ((Equiv.Perm.sign σ : ℤ) : K) := by
      exact (map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) _).symm
    rw [hC]
    apply MvPolynomial.IsHomogeneous.C_mul
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin n => (X i : MvPolynomial (Fin n) K)^(σ i).val)
      (fun i => (σ i).val) (fun i _ => MvPolynomial.isHomogeneous_X_pow i (σ i).val)
    simpa only [Equiv.sum_comp] using h

/-- Every coefficient outside the finite homogeneous degree is zero. -/
theorem coeff_powerSumVandermondePolynomial_eq_zero {K : Type*} [CommRing K]
    {n : ℕ} (ell : Fin n → ℕ) (r : ℕ)
    (hdegree : ∑ i, ell i ≠ r + ∑ i : Fin n, i.val) :
    (powerSumVandermondePolynomial K n r).coeff (natExponentFinsupp ell) = 0 := by
  apply (powerSumVandermondePolynomial_homogeneous (K := K) n r).coeff_eq_zero
  have hd : (natExponentFinsupp ell).degree = ∑ i, ell i := by
    simp only [Finsupp.degree_eq_sum, natExponentFinsupp_apply]
  rwa [hd]

/-- Ordinary monomial alternant as a polynomial in the row coordinates. -/
def monomialAlternantPolynomial (K : Type*) [CommRing K] {n : ℕ} (ell : Fin n → ℕ) :
    MvPolynomial (Fin n) K :=
  (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) K)^ell j).det

/-- Increasing rows cannot be related by a nontrivial permutation. -/
theorem increasing_comp_perm_eq_iff {n : ℕ} (ell mu : Fin n → ℕ)
    (hell : StrictMono ell) (hmu : StrictMono mu) (σ : Equiv.Perm (Fin n)) :
    ell ∘ σ = mu ↔ ell = mu ∧ σ = 1 := by
  constructor
  · intro h
    have hmono : Monotone σ := by
      intro i j hij
      apply hell.le_iff_le.mp
      change (ell ∘ σ) i ≤ (ell ∘ σ) j
      rw [h]
      exact hmu.monotone hij
    have hs := σ.monotone_iff.mp hmono
    refine ⟨?_, hs⟩
    simpa only [hs, Equiv.Perm.coe_one, Function.comp_id] using h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Increasing monomial alternants have the literal unit coefficient on their
own increasing row and zero coefficient on every other increasing row. -/
theorem coeff_monomialAlternantPolynomial {K : Type*} [CommRing K]
    {n : ℕ} (ell mu : Fin n → ℕ) (hell : StrictMono ell) (hmu : StrictMono mu) :
    (monomialAlternantPolynomial K ell).coeff (natExponentFinsupp mu) =
      if ell = mu then 1 else 0 := by
  classical
  have hv : monomialAlternantPolynomial K ell =
      ∑ σ : Equiv.Perm (Fin n), C ((Equiv.Perm.sign σ : ℤ) : K) *
        monomial (natExponentFinsupp (ell ∘ σ)) 1 := by
    unfold monomialAlternantPolynomial
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [← prod_X_pow_eq_natExponentMonomial]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
    congr 1
  rw [hv, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  have heq (σ : Equiv.Perm (Fin n)) : natExponentFinsupp (ell ∘ σ) = natExponentFinsupp mu ↔
      ell = mu ∧ σ = 1 := by
    rw [← increasing_comp_perm_eq_iff ell mu hell hmu σ]
    constructor
    · intro h
      exact funext fun i => congrArg (fun a : Fin n →₀ ℕ => a i) h
    · intro h
      rw [h]
  simp_rw [heq]
  by_cases h : ell = mu
  · simp [h]
  · simp [h]

/-- Coefficient comparison against a finite alternant decomposition gives the
sum of all multiplicities at a given increasing row. -/
theorem multiplicity_sum_eq_factorialCoefficient {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {ι : Type*} [Fintype ι] (r : ℕ) (ell : ι → Fin n → ℕ)
    (hell : ∀ i, StrictMono (ell i)) (m : ι → K) (mu : Fin n → ℕ) (hmu : StrictMono mu)
    (hdegree : ∑ i, mu i = r + ∑ i : Fin n, i.val)
    (hdecomp : powerSumVandermondePolynomial K n r =
      ∑ i, C (m i) * monomialAlternantPolynomial K (ell i)) :
    (∑ i, if ell i = mu then m i else 0) = (r.factorial : K) *
      (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (mu i) j.val).det := by
  classical
  have h := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (natExponentFinsupp mu)) hdecomp
  rw [coeff_powerSumVandermondePolynomial mu r hdegree] at h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    coeff_monomialAlternantPolynomial _ _ (hell _) hmu, mul_ite, mul_one, mul_zero] at h
  exact h.symm

/-- Ordinary alternants are homogeneous of the sum of their exponents. -/
theorem monomialAlternantPolynomial_homogeneous {K : Type*} [CommRing K]
    {n : ℕ} (ell : Fin n → ℕ) :
    (monomialAlternantPolynomial K ell).IsHomogeneous (∑ i, ell i) := by
  classical
  unfold monomialAlternantPolynomial
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have hC : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) K)) =
      C ((Equiv.Perm.sign σ : ℤ) : K) := by
    exact (map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) _).symm
  rw [hC]
  apply MvPolynomial.IsHomogeneous.C_mul
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (X i : MvPolynomial (Fin n) K)^ell (σ i))
    (fun i => ell (σ i)) (fun i _ => MvPolynomial.isHomogeneous_X_pow i (ell (σ i)))
  simpa only [Equiv.sum_comp] using h

@[simp] theorem eval_monomialAlternantPolynomial {n : ℕ} (ell : Fin n → ℕ)
    (z : Fin n → ℂ) :
    MvPolynomial.eval z (monomialAlternantPolynomial ℂ ell) =
      (Matrix.of fun i j : Fin n => z i ^ ell j).det := by
  rw [monomialAlternantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply]

@[simp] theorem eval_powerSumVandermondePolynomial (n r : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (powerSumVandermondePolynomial ℂ n r) =
      (∑ i, z i)^r * (Matrix.of fun i j : Fin n => z i ^ j.val).det := by
  change MvPolynomial.eval z ((∑ i : Fin n, X i)^r *
    monomialAlternantPolynomial ℂ (fun i : Fin n => i.val)) = _
  rw [map_mul, map_pow, map_sum, eval_monomialAlternantPolynomial]
  simp only [MvPolynomial.eval_X]

/-- Finite pointwise character identities imply the polynomial decomposition
needed for literal multiplicity coefficient comparison. -/
theorem powerSumVandermondePolynomial_eq_sum_of_evaluations
    {n : ℕ} {ι : Type*} [Fintype ι] (r : ℕ) (ell : ι → Fin n → ℕ)
    (m : ι → ℂ) (f : ι → (Fin n → ℂ) → ℂ)
    (htrace : ∀ z, (∑ j : Fin n, z j)^r = ∑ i, m i * f i z)
    (halt : ∀ i z, f i z * (Matrix.of fun a b : Fin n => z a ^ b.val).det =
      (Matrix.of fun a b : Fin n => z a ^ ell i b).det) :
    powerSumVandermondePolynomial ℂ n r =
      ∑ i, C (m i) * monomialAlternantPolynomial ℂ (ell i) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_powerSumVandermondePolynomial, htrace, Finset.sum_mul]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_monomialAlternantPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, halt]

end MatrixBMDrift.CompactHaarSchur
