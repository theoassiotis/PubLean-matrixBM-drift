module

public import MatrixBMDrift.UnitarySchurCharacterPolynomials
public import MatrixBMDrift.UnitarySchurCharacterMultiplicity
public import MatrixBMDrift.UnitarySchurCharacterWeights
public import MatrixBMDrift.UnitaryWeylNorm
public import MatrixBMDrift.UnitarySchurOrthogonality

/-! A norm-one symmetric integral torus polynomial is a signed Schur alternant.
The norm premise here is the precise consumer for normalized unitary Weyl integration. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory MvPolynomial Matrix

namespace MatrixBMDrift.CompactHaarSchur

/-- Concrete torus Parseval and the exact factorial norm of the alternating lattice. -/
theorem integral_boundedWeightPolynomial_mul_star_torus {n M : ℕ}
    {c : BoundedExponentRow n M → ℤ} (hc : HasAlternatingCoefficients c) :
    (∫ z : Fin n → unitary ℂ,
      boundedWeightPolynomial c (fun i => (z i : ℂ)) *
        star (boundedWeightPolynomial c (fun i => (z i : ℂ))) ∂UnitaryWeyl.torusHaar n) =
      (n.factorial : ℂ) * ∑ ell : BoundedIncreasingExponents n M, (c ell.val : ℂ) ^ 2 := by
  apply integral_boundedWeightPolynomial_mul_star _ _ hc
  · intro f g
    exact UnitaryWeyl.integrable_torusMonomial_mul_star (fun i => (f i).val) (fun i => (g i).val)
  · intro f g
    have hfg : (fun i => (f i).val) = (fun i => (g i).val) ↔ f = g := by
      constructor
      · intro h
        funext i
        exact Fin.ext (congrFun h i)
      · rintro rfl; rfl
    simpa only [UnitaryWeyl.torusMonomial, boundedWeightMonomial, hfg] using
      UnitaryWeyl.integral_torusMonomial_mul_star (fun i => (f i).val) (fun i => (g i).val)

/-- The squared norm on the torus of a symmetric integral polynomial times
Vandermonde selects exactly one increasing alternant up to sign. -/
theorem exists_signed_alternant_of_norm {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) (hp : p.IsSymmetric)
    (hnorm : (∫ z : Fin n → unitary ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ)) (p * vandermondePolynomial n) *
        star (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ))
          (p * vandermondePolynomial n)) ∂UnitaryWeyl.torusHaar n) = (n.factorial : ℂ)) :
    ∃ (ell : Fin n → ℕ) (_ : StrictMono ell) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ z : Fin n → ℂ,
        MvPolynomial.eval₂ (Int.castRingHom ℂ) z p *
          (Matrix.of fun i j : Fin n => z i ^ j.val).det =
            (s : ℂ) * (Matrix.of fun i j : Fin n => z i ^ ell j).det := by
  classical
  let q := p * vandermondePolynomial n
  let M := q.totalDegree + 1
  let c := boundedPolynomialCoefficients (M := M) q
  have hc : HasAlternatingCoefficients c := hasAlternatingCoefficients_mul_vandermondePolynomial hp
  have hn : (n.factorial : ℂ) *
      (∑ ell : BoundedIncreasingExponents n M, (c ell.val : ℂ) ^ 2) = (n.factorial : ℂ) := by
    rw [← integral_boundedWeightPolynomial_mul_star_torus hc]
    simpa only [c, M, q, ← eval₂_eq_canonical_boundedWeightPolynomial] using hnorm
  have hnorm' : ∑ ell : BoundedIncreasingExponents n M, c ell.val ^ 2 = 1 := by
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsum : (∑ ell : BoundedIncreasingExponents n M, (c ell.val : ℂ) ^ 2) = 1 := by
      apply mul_left_cancel₀ hfac
      simpa only [mul_one] using hn
    exact_mod_cast hsum
  obtain ⟨ell, hs, hell⟩ := boundedWeightPolynomial_eq_signed_alternant hc hnorm'
  refine ⟨(fun i => (ell.val i).val), ?_, c ell.val, hs, ?_⟩
  · exact Fin.val_strictMono.comp ell.property
  · intro z
    have h := hell z
    rw [← eval₂_eq_canonical_boundedWeightPolynomial q z] at h
    simpa only [q, MvPolynomial.eval₂_mul, eval_vandermondePolynomial] using h

/-- Compatibility of real and complex evaluation of an integral weight polynomial. -/
theorem eval₂_int_complex_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (x : Fin n → ℝ) :
    ((MvPolynomial.eval₂ (Int.castRingHom ℝ) x p : ℝ) : ℂ) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (x i : ℂ)) p := by
  have h := MvPolynomial.map_eval₂Hom (Int.castRingHom ℝ) x Complex.ofRealHom p
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  simpa only [hcomp, MvPolynomial.coe_eval₂Hom, Complex.ofRealHom_eq_coe] using h

/-- Real and complex monomial alternants agree under the scalar embedding. -/
theorem ofReal_det_monomial {n : ℕ} (x : Fin n → ℝ) (ell : Fin n → ℕ) :
    (((Matrix.of fun i j : Fin n => x i ^ ell j).det : ℝ) : ℂ) =
      (Matrix.of fun i j : Fin n => (x i : ℂ) ^ ell j).det := by
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply]

/-- Positivity on one positive increasing row resolves the sole lattice sign. -/
theorem alternant_sign_eq_one {n : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (ell : Fin n → ℕ) (hell : StrictMono ell) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hid : ∀ z : Fin n → ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z p *
        (Matrix.of fun i j : Fin n => z i ^ j.val).det =
          (s : ℂ) * (Matrix.of fun i j : Fin n => z i ^ ell j).det)
    (x : Fin n → ℝ) (hx : StrictMono x) (hx0 : ∀ i, 0 < x i)
    (hpx : 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) : s = 1 := by
  rcases hs with h | h
  · exact h
  · have hidentity := hid (fun i => (x i : ℂ))
    rw [← eval₂_int_complex_ofReal p x,
      ← ofReal_det_monomial x (fun j => j.val), ← ofReal_det_monomial x ell] at hidentity
    have hreal : MvPolynomial.eval₂ (Int.castRingHom ℝ) x p *
        (Matrix.of fun i j : Fin n => x i ^ j.val).det =
          (s : ℝ) * (Matrix.of fun i j : Fin n => x i ^ ell j).det := by
      exact_mod_cast hidentity
    have hv := MatrixBMDrift.det_natPow_pos x (fun j => j.val) hx hx0 Fin.val_strictMono
    have ha := MatrixBMDrift.det_natPow_pos x ell hx hx0 hell
    rw [h] at hreal
    norm_num at hreal
    nlinarith [mul_pos hpx hv]

/-- Actual invariant tensor summands have the positive Schur sign. The only
remaining premise is their exact torus norm, supplied by irreducibility and Weyl integration. -/
theorem exists_alternant_torusCharacterPolynomial_of_norm {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      UnitaryPolynomialRepresentation.tensorPowerMatrix r U.val *ᵥ v ∈ S) [Nontrivial S]
    (hnorm : (∫ z : Fin d → unitary ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ))
        (UnitaryPolynomialRepresentation.torusCharacterPolynomial S hS * vandermondePolynomial d) *
      star (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ))
        (UnitaryPolynomialRepresentation.torusCharacterPolynomial S hS * vandermondePolynomial d))
          ∂UnitaryWeyl.torusHaar d) = (d.factorial : ℂ)) :
    ∃ ell : Fin d → ℕ, StrictMono ell ∧ ∀ z : Fin d → ℂ,
      LinearMap.trace ℂ S (UnitaryPolynomialRepresentation.restrictedTensorPowerHom S hS
        (Matrix.diagonal z)) * (Matrix.of fun i j : Fin d => z i ^ j.val).det =
          (Matrix.of fun i j : Fin d => z i ^ ell j).det := by
  obtain ⟨ell, hell, s, hs, hid⟩ := exists_signed_alternant_of_norm
    (UnitaryPolynomialRepresentation.torusCharacterPolynomial S hS)
    (UnitaryPolynomialRepresentation.torusCharacterPolynomial_isSymmetric S hS) hnorm
  let x : Fin d → ℝ := fun i => (i.val : ℝ) + 1
  have hx : StrictMono x := by
    intro i j hij
    dsimp [x]
    have hh : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith
  have hx0 : ∀ i, 0 < x i := fun i => by dsimp [x]; positivity
  have hsign := alternant_sign_eq_one _ ell hell s hs hid x hx hx0
    (UnitaryPolynomialRepresentation.eval_torusCharacterPolynomial_pos S hS x hx0)
  refine ⟨ell, hell, ?_⟩
  intro z
  have h := hid z
  rw [hsign, Int.cast_one, one_mul, UnitaryPolynomialRepresentation.eval_torusCharacterPolynomial] at h
  exact h

/-- A genuine finite-dimensional irreducible unitary character is a class function. -/
theorem matrix_character_isClassFunction {d k : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin k) ℂ) :
    UnitaryWeyl.IsClassFunction (fun U => Matrix.trace (τ U : Matrix (Fin k) (Fin k) ℂ)) := by
  intro U V
  dsimp only
  rw [Unitary.star_eq_inv, τ.map_mul, τ.map_mul, τ.map_inv]
  simp only [Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have hcancel : ((τ U)⁻¹ : Matrix.unitaryGroup (Fin k) ℂ).val * (τ U).val = 1 := by
    exact congrArg (fun W : Matrix.unitaryGroup (Fin k) ℂ => W.val) (inv_mul_cancel (τ U))
  rw [hcancel, Matrix.one_mul]

/-- Schur orthonormality and the checked normalized Weyl formula discharge the
factorial norm premise for any actual polynomial torus character. -/
theorem torus_polynomial_vandermonde_norm_of_irreducible {d k : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin k) ℂ)
    (hτ : Continuous fun U => (τ U : Matrix (Fin k) (Fin k) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (p : MvPolynomial (Fin d) ℤ)
    (htrace : ∀ z : Fin d → unitary ℂ,
      Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ)) p) :
    (∫ z : Fin d → unitary ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ)) (p * vandermondePolynomial d) *
        star (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ))
          (p * vandermondePolynomial d)) ∂UnitaryWeyl.torusHaar d) = (d.factorial : ℂ) := by
  calc
    _ = ∫ z : Fin d → unitary ℂ,
        ((Matrix.vandermonde (fun i => (z i : ℂ))).det *
          Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ)) *
        star ((Matrix.vandermonde (fun i => (z i : ℂ))).det *
          Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ))
          ∂UnitaryWeyl.torusHaar d := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [MvPolynomial.eval₂_mul, eval_vandermondePolynomial, htrace]
      have hm : (Matrix.vandermonde (fun i => (z i : ℂ))) =
          Matrix.of (fun i j : Fin d => (z i : ℂ)^j.val) := rfl
      rw [hm]
      congr 1
      · exact mul_comm _ _
      · exact congrArg star (mul_comm _ _)
    _ = (d.factorial : ℂ) *
        (∫ U, Matrix.trace (τ U : Matrix (Fin k) (Fin k) ℂ) *
          star (Matrix.trace (τ U : Matrix (Fin k) (Fin k) ℂ)) ∂unitaryHaar d) :=
      UnitaryWeyl.integral_vandermonde_mul_classFunction_mul_star d _ hτ.matrix_trace
        (matrix_character_isClassFunction τ)
    _ = (d.factorial : ℂ) := by rw [unitaryHaar_character_orthonormality d τ hτ, mul_one]

/-- Exact signed Schur-character identification for a realized irreducible with
an integral symmetric torus polynomial. All analytic norm inputs are discharged. -/
theorem exists_signed_alternant_of_irreducible_character {d k : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin k) ℂ)
    (hτ : Continuous fun U => (τ U : Matrix (Fin k) (Fin k) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (p : MvPolynomial (Fin d) ℤ) (hp : p.IsSymmetric)
    (htrace : ∀ z : Fin d → unitary ℂ,
      Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ)) p) :
    ∃ (ell : Fin d → ℕ) (_ : StrictMono ell) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ ∀ z : Fin d → ℂ,
        MvPolynomial.eval₂ (Int.castRingHom ℂ) z p *
          (Matrix.of fun i j : Fin d => z i ^ j.val).det =
            (s : ℂ) * (Matrix.of fun i j : Fin d => z i ^ ell j).det :=
  exists_signed_alternant_of_norm p hp
    (torus_polynomial_vandermonde_norm_of_irreducible τ hτ p htrace)

/-- A realized irreducible invariant tensor summand has a positive Schur alternant
character, with the precise realization compatibility as its only adapter input. -/
theorem exists_alternant_of_irreducible_realization {d r k : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      UnitaryPolynomialRepresentation.tensorPowerMatrix r U.val *ᵥ v ∈ S) [Nontrivial S]
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin k) ℂ)
    (hτ : Continuous fun U => (τ U : Matrix (Fin k) (Fin k) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (htrace : ∀ z : Fin d → unitary ℂ,
      Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ) =
        LinearMap.trace ℂ S (UnitaryPolynomialRepresentation.restrictedTensorPowerHom S hS
          (Matrix.diagonal (fun i => (z i : ℂ))))) :
    ∃ ell : Fin d → ℕ, StrictMono ell ∧ ∀ z : Fin d → ℂ,
      LinearMap.trace ℂ S (UnitaryPolynomialRepresentation.restrictedTensorPowerHom S hS
        (Matrix.diagonal z)) * (Matrix.of fun i j : Fin d => z i ^ j.val).det =
          (Matrix.of fun i j : Fin d => z i ^ ell j).det := by
  apply exists_alternant_torusCharacterPolynomial_of_norm S hS
  apply torus_polynomial_vandermonde_norm_of_irreducible τ hτ
  intro z
  rw [htrace, UnitaryPolynomialRepresentation.eval_torusCharacterPolynomial]

/-- Homogeneity of an identified polynomial character pins the total exponent degree. -/
theorem sum_exponents_eq_of_alternant_identity {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) (r : ℕ) (hp : p.IsHomogeneous r)
    (ell : Fin n → ℕ) (hell : StrictMono ell)
    (halt : ∀ z : Fin n → ℂ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z p *
        (Matrix.of fun i j : Fin n => z i ^ j.val).det =
          (Matrix.of fun i j : Fin n => z i ^ ell j).det) :
    ∑ i, ell i = r + ∑ i : Fin n, i.val := by
  have hv : (vandermondePolynomial n).IsHomogeneous (∑ i : Fin n, i.val) :=
    monomialAlternantPolynomial_homogeneous (K := ℤ) (fun i => i.val)
  have hq := (hp.mul hv).map (Int.castRingHom ℂ)
  have heq : MvPolynomial.map (Int.castRingHom ℂ) (p * vandermondePolynomial n) =
      monomialAlternantPolynomial ℂ ell := by
    apply MvPolynomial.funext
    intro z
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_mul, eval_vandermondePolynomial,
      eval_monomialAlternantPolynomial]
    exact halt z
  rw [heq] at hq
  have hne : monomialAlternantPolynomial ℂ ell ≠ 0 := by
    intro hz
    have h := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff (natExponentFinsupp ell)) hz
    simp [coeff_monomialAlternantPolynomial ell ell hell hell] at h
  exact (hq.inj_right (monomialAlternantPolynomial_homogeneous ell) hne).symm

/-- The positive alternant of an actual irreducible tensor summand has exactly
its homogeneous tensor degree. -/
theorem exists_alternant_of_irreducible_realization_with_degree {d r k : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      UnitaryPolynomialRepresentation.tensorPowerMatrix r U.val *ᵥ v ∈ S) [Nontrivial S]
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin k) ℂ)
    (hτ : Continuous fun U => (τ U : Matrix (Fin k) (Fin k) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (htrace : ∀ z : Fin d → unitary ℂ,
      Matrix.trace (τ (CauchyMoments.diagonalUnitaryHom d z) : Matrix (Fin k) (Fin k) ℂ) =
        LinearMap.trace ℂ S (UnitaryPolynomialRepresentation.restrictedTensorPowerHom S hS
          (Matrix.diagonal (fun i => (z i : ℂ))))) :
    ∃ ell : Fin d → ℕ, StrictMono ell ∧ (∑ i, ell i = r + ∑ i : Fin d, i.val) ∧
      ∀ z : Fin d → ℂ,
        LinearMap.trace ℂ S (UnitaryPolynomialRepresentation.restrictedTensorPowerHom S hS
          (Matrix.diagonal z)) * (Matrix.of fun i j : Fin d => z i ^ j.val).det =
            (Matrix.of fun i j : Fin d => z i ^ ell j).det := by
  obtain ⟨ell, hell, halt⟩ := exists_alternant_of_irreducible_realization S hS τ hτ htrace
  refine ⟨ell, hell, ?_, halt⟩
  apply sum_exponents_eq_of_alternant_identity
    (UnitaryPolynomialRepresentation.torusCharacterPolynomial S hS) r
    (UnitaryPolynomialRepresentation.torusCharacterPolynomial_homogeneous S hS) ell hell
  intro z
  rw [UnitaryPolynomialRepresentation.eval_torusCharacterPolynomial]
  exact halt z

end MatrixBMDrift.CompactHaarSchur
