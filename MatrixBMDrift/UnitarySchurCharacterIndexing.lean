module

public import MatrixBMDrift.UnitarySchurCharacterIdentification
public import MatrixBMDrift.UnitaryTensorHaarDecomposition
public import MatrixBMDrift.UnitaryBesselSchurNormalization
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Exact exponent indexing of a grouped tensor decomposition from its actual
integral torus character polynomials. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory MvPolynomial
open scoped BigOperators
open MatrixBMDrift.UnitaryPolynomialRepresentation

namespace MatrixBMDrift.CompactHaarSchur

/-- The concrete integer diagonal characters of the polynomial blocks in a tensor decomposition.
Each field is proved for invariant tensor summands by `UnitarySchurCharacterWeights`. -/
structure TensorPowerIntegralCharacterData {d r : ℕ} {κ : Type*} [Fintype κ]
    (D : TensorPowerIrreducibleTraceDecomposition d r κ) where
  polynomial : κ → MvPolynomial (Fin d) ℤ
  symmetric : ∀ i, (polynomial i).IsSymmetric
  homogeneous : ∀ i, (polynomial i).IsHomogeneous r
  diagonal_trace : ∀ i z,
    Matrix.trace (D.matrixHom i (Matrix.diagonal z)) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z (polynomial i)
  positive : ∀ i (x : Fin d → ℝ), (∀ j, 0 < x j) →
    0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (polynomial i)

namespace TensorPowerIntegralCharacterData

variable {d r : ℕ} {κ : Type*} [Fintype κ]
    {D : TensorPowerIrreducibleTraceDecomposition d r κ}
    (P : TensorPowerIntegralCharacterData D)

include P

/-- Every actual block has a positive ordinary Schur alternant with exact tensor degree. -/
theorem exists_exponent (i : κ) :
    ∃ ell : IncreasingExponents d, exponentDegree ell.val = r ∧
      ∀ z : Fin d → ℂ,
        Matrix.trace (D.matrixHom i (Matrix.diagonal z)) *
          (Matrix.of fun a b : Fin d => z a ^ b.val).det =
            (Matrix.of fun a b : Fin d => z a ^ ell.val b).det := by
  let := D.irreducible i
  have htrace (z : Fin d → unitary ℂ) :
      Matrix.trace (D.unitaryHom i (CauchyMoments.diagonalUnitaryHom d z) :
        Matrix (Fin (D.dimension i)) (Fin (D.dimension i)) ℂ) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun j => (z j : ℂ)) (P.polynomial i) := by
    rw [← D.restrict_unitary]
    exact P.diagonal_trace i _
  obtain ⟨ell, hell, s, hs, halt⟩ := exists_signed_alternant_of_irreducible_character
    (D.unitaryHom i) (D.continuous i) (P.polynomial i) (P.symmetric i) htrace
  let x : Fin d → ℝ := fun j => (j.val : ℝ) + 1
  have hx : StrictMono x := by
    intro a b hab
    have h : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
    dsimp [x]
    linarith
  have hx0 : ∀ j, 0 < x j := fun j => by dsimp [x]; positivity
  have hsign := alternant_sign_eq_one (P.polynomial i) ell hell s hs halt x hx hx0 (P.positive i x hx0)
  have halt' (z : Fin d → ℂ) :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z (P.polynomial i) *
        (Matrix.of fun a b : Fin d => z a ^ b.val).det =
          (Matrix.of fun a b : Fin d => z a ^ ell b).det := by
    simpa only [hsign, Int.cast_one, one_mul] using halt z
  have hd := sum_exponents_eq_of_alternant_identity (P.polynomial i) r (P.homogeneous i) ell hell halt'
  refine ⟨⟨ell, hell⟩, ?_, ?_⟩
  · change (∑ j, ell j) - (∑ j : Fin d, j.val) = r
    rw [hd, Nat.add_sub_cancel]
  · intro z
    rw [P.diagonal_trace]
    exact halt' z

/-- The exponent row selected from the actual block character. -/
def exponent (i : κ) : IncreasingExponents d := (P.exists_exponent i).choose

theorem exponent_degree (i : κ) : exponentDegree (P.exponent i).val = r :=
  (P.exists_exponent i).choose_spec.1

theorem diagonal_alternant (i : κ) (z : Fin d → ℂ) :
    Matrix.trace (D.matrixHom i (Matrix.diagonal z)) *
      (Matrix.of fun a b : Fin d => z a ^ b.val).det =
        (Matrix.of fun a b : Fin d => z a ^ (P.exponent i).val b).det :=
  (P.exists_exponent i).choose_spec.2 z

/-- The exponent map takes values in the literal finite homogeneous exponent set. -/
def exponentIndex (i : κ) : increasingExponentsOfDegree d r :=
  ⟨P.exponent i, (mem_increasingExponentsOfDegree _).mpr (P.exponent_degree i)⟩

/-- Polynomial evaluation gives continuity of every actual real diagonal character. -/
theorem continuous_diagonal_trace (i : κ) :
    Continuous (fun x : Row d =>
      Matrix.trace (D.matrixHom i (Matrix.diagonal (fun j => (x j : ℂ))))) := by
  simp_rw [P.diagonal_trace, MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))

/-- Equal alternant rows force equality of the entire complex diagonal character polynomials. -/
theorem mapped_polynomial_eq_of_exponent_eq (i j : κ) (hij : P.exponent i = P.exponent j) :
    MvPolynomial.map (Int.castRingHom ℂ) (P.polynomial i) =
      MvPolynomial.map (Int.castRingHom ℂ) (P.polynomial j) := by
  have heq : MvPolynomial.map (Int.castRingHom ℂ) (P.polynomial i) *
      monomialAlternantPolynomial ℂ (fun a : Fin d => a.val) =
      MvPolynomial.map (Int.castRingHom ℂ) (P.polynomial j) *
        monomialAlternantPolynomial ℂ (fun a : Fin d => a.val) := by
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, MvPolynomial.eval_map, eval_monomialAlternantPolynomial]
    rw [← P.diagonal_trace, ← P.diagonal_trace,
      P.diagonal_alternant, P.diagonal_alternant, hij]
  have hV : monomialAlternantPolynomial ℂ (fun a : Fin d => a.val) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : MvPolynomial (Fin d) ℂ =>
      q.coeff (natExponentFinsupp (fun a : Fin d => a.val))) h
    simp [coeff_monomialAlternantPolynomial _ _ Fin.val_strictMono Fin.val_strictMono] at hc
  exact mul_right_cancel₀ hV heq

/-- Equal exponent rows force equality of actual unitary characters, by the
checked unitary diagonalization theorem and character conjugation invariance. -/
theorem unitary_character_eq_of_exponent_eq (i j : κ) (hij : P.exponent i = P.exponent j)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.trace (D.unitaryHom i U : Matrix (Fin (D.dimension i)) (Fin (D.dimension i)) ℂ) =
      Matrix.trace (D.unitaryHom j U : Matrix (Fin (D.dimension j)) (Fin (D.dimension j)) ℂ) := by
  obtain ⟨Q, z, hU⟩ := CauchyMoments.exists_unitary_diagonalization U
  have hi := matrix_character_isClassFunction (D.unitaryHom i) Q (CauchyMoments.diagonalUnitaryHom d z)
  have hj := matrix_character_isClassFunction (D.unitaryHom j) Q (CauchyMoments.diagonalUnitaryHom d z)
  change Matrix.trace (D.unitaryHom i (Q * CauchyMoments.diagonalUnitaryHom d z * star Q)).val =
    Matrix.trace (D.unitaryHom i (CauchyMoments.diagonalUnitaryHom d z)).val at hi
  change Matrix.trace (D.unitaryHom j (Q * CauchyMoments.diagonalUnitaryHom d z * star Q)).val =
    Matrix.trace (D.unitaryHom j (CauchyMoments.diagonalUnitaryHom d z)).val at hj
  rw [hU, hi, hj]
  rw [← D.restrict_unitary, ← D.restrict_unitary]
  change Matrix.trace (D.matrixHom i (Matrix.diagonal (fun a => (z a : ℂ)))) =
    Matrix.trace (D.matrixHom j (Matrix.diagonal (fun a => (z a : ℂ))))
  rw [P.diagonal_trace, P.diagonal_trace]
  have hp := congrArg (fun p : MvPolynomial (Fin d) ℂ =>
    MvPolynomial.eval (fun a => (z a : ℂ)) p) (P.mapped_polynomial_eq_of_exponent_eq i j hij)
  simpa only [MvPolynomial.eval_map] using hp

/-- Pairwise inequivalent irreducibles have distinct increasing exponent rows. -/
theorem exponentIndex_injective : Function.Injective P.exponentIndex := by
  intro i j hij
  by_contra hne
  let := D.irreducible i
  let := D.irreducible j
  let := D.inequivalent i j hne
  have hexp : P.exponent i = P.exponent j := congrArg Subtype.val hij
  have horth := unitaryHaar_character_orthogonality_of_inequivalent d
    (D.unitaryHom i) (D.unitaryHom j) (D.continuous i) (D.continuous j)
  simp_rw [P.unitary_character_eq_of_exponent_eq i j hexp] at horth
  rw [unitaryHaar_character_orthonormality d (D.unitaryHom j) (D.continuous j)] at horth
  exact one_ne_zero horth

/-- The actual full tensor trace gives its finite polynomial alternant decomposition. -/
theorem powerSumVandermonde_eq_sum :
    powerSumVandermondePolynomial ℂ d r =
      ∑ i, C (D.multiplicity i : ℂ) * monomialAlternantPolynomial ℂ (P.exponent i).val := by
  apply powerSumVandermondePolynomial_eq_sum_of_evaluations r
    (fun i => (P.exponent i).val) (fun i => (D.multiplicity i : ℂ))
    (fun i z => Matrix.trace (D.matrixHom i (Matrix.diagonal z)))
  · intro z
    simpa only [trace_tensorPowerMatrix, Matrix.trace_diagonal] using D.trace_eq (Matrix.diagonal z)
  · exact P.diagonal_alternant

/-- Every homogeneous increasing exponent occurs, because its factorial
coefficient in the defining trace power is nonzero. -/
theorem exponentIndex_surjective : Function.Surjective P.exponentIndex := by
  classical
  intro mu
  by_contra hnone
  have hmu : exponentDegree mu.val.val = r := (mem_increasingExponentsOfDegree _).mp mu.property
  have hdegree : ∑ i, mu.val.val i = r + ∑ i : Fin d, i.val := by
    have h := exponentDegree_add_indexSum mu.val
    omega
  have hc := multiplicity_sum_eq_factorialCoefficient r
    (fun i => (P.exponent i).val) (fun i => (P.exponent i).property)
    (fun i => (D.multiplicity i : ℂ)) mu.val.val mu.val.property hdegree P.powerSumVandermonde_eq_sum
  have hzero (i : κ) : (P.exponent i).val ≠ mu.val.val := by
    intro h
    apply hnone
    refine ⟨i, ?_⟩
    exact Subtype.ext (Subtype.ext h)
  simp only [ite_eq_right (hzero _), Finset.sum_const_zero] at hc
  have hdet : (Matrix.of fun i j : Fin d =>
      factorialCoefficient (K := ℂ) (mu.val.val i) j.val).det ≠ 0 := by
    rw [det_factorialCoefficient]
    apply div_ne_zero
    · apply Matrix.det_vandermonde_ne_zero_iff.mpr
      intro i j hij
      exact mu.val.property.injective (Nat.cast_injective hij)
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) hdet) hc.symm

/-- The literal finite homogeneous exponent set indexes the grouped actual tensor blocks. -/
def exponentEquiv : κ ≃ increasingExponentsOfDegree d r :=
  Equiv.ofBijective P.exponentIndex ⟨P.exponentIndex_injective, P.exponentIndex_surjective⟩

/-- Each original grouped block has its exact factorial alternant multiplicity. -/
theorem multiplicity_eq_factorialCoefficient (i : κ) :
    (D.multiplicity i : ℝ) = (r.factorial : ℝ) *
      (Matrix.of fun a b : Fin d => factorialCoefficient (K := ℝ) ((P.exponent i).val a) b.val).det := by
  classical
  have hdegree : ∑ a, (P.exponent i).val a = r + ∑ a : Fin d, a.val := by
    have h := exponentDegree_add_indexSum (P.exponent i)
    rw [P.exponent_degree] at h
    exact h.symm
  have hc := multiplicity_sum_eq_factorialCoefficient r
    (fun j => (P.exponent j).val) (fun j => (P.exponent j).property)
    (fun j => (D.multiplicity j : ℂ)) (P.exponent i).val (P.exponent i).property
    hdegree P.powerSumVandermonde_eq_sum
  have heq (j : κ) : (P.exponent j).val = (P.exponent i).val ↔ j = i := by
    constructor
    · intro h
      apply P.exponentIndex_injective
      exact Subtype.ext (Subtype.ext h)
    · rintro rfl
      rfl
  simp_rw [heq] at hc
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left] at hc
  have hcast : (((Matrix.of fun a b : Fin d =>
      factorialCoefficient (K := ℝ) ((P.exponent i).val a) b.val).det : ℝ) : ℂ) =
      (Matrix.of fun a b : Fin d =>
        factorialCoefficient (K := ℂ) ((P.exponent i).val a) b.val).det := by
    rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
    congr 1
    ext a b
    simp only [Matrix.of_apply, factorialCoefficient]
    split_ifs with h <;> simp [h]
  rw [← hcast] at hc
  exact_mod_cast hc

/-- Actual tensor blocks reindexed by the literal finite homogeneous exponent set. -/
def indexedDecomposition :
    TensorPowerIrreducibleTraceDecomposition d r (increasingExponentsOfDegree d r) where
  dimension ell := D.dimension (P.exponentEquiv.symm ell)
  multiplicity ell := D.multiplicity (P.exponentEquiv.symm ell)
  matrixHom ell := D.matrixHom (P.exponentEquiv.symm ell)
  unitaryHom ell := D.unitaryHom (P.exponentEquiv.symm ell)
  continuous ell := D.continuous (P.exponentEquiv.symm ell)
  irreducible ell := D.irreducible (P.exponentEquiv.symm ell)
  inequivalent ell mu hne := D.inequivalent _ _ (P.exponentEquiv.symm.injective.ne hne)
  restrict_unitary ell := D.restrict_unitary (P.exponentEquiv.symm ell)
  map_star ell := D.map_star (P.exponentEquiv.symm ell)
  trace_eq A := by
    rw [D.trace_eq]
    exact (Equiv.sum_comp P.exponentEquiv.symm
      (fun i => (D.multiplicity i : ℂ) * Matrix.trace (D.matrixHom i A))).symm

/-- The chosen block's increasing exponent is exactly its literal new index. -/
theorem exponent_symm_eq (ell : increasingExponentsOfDegree d r) :
    P.exponent (P.exponentEquiv.symm ell) = ell.val := by
  have h := P.exponentEquiv.apply_symm_apply ell
  exact congrArg Subtype.val h

theorem indexed_multiplicity_eq (ell : increasingExponentsOfDegree d r) :
    (P.indexedDecomposition.multiplicity ell : ℝ) =
      (r.factorial : ℝ) * schurExponentialCoefficient ell.val := by
  change (D.multiplicity (P.exponentEquiv.symm ell) : ℝ) = _
  rw [P.multiplicity_eq_factorialCoefficient, P.exponent_symm_eq]
  rfl

theorem indexed_diagonal_alternant (ell : increasingExponentsOfDegree d r) (z : Fin d → ℂ) :
    Matrix.trace (P.indexedDecomposition.matrixHom ell (Matrix.diagonal z)) *
      (Matrix.of fun a b : Fin d => z a ^ b.val).det =
        (Matrix.of fun a b : Fin d => z a ^ ell.val.val b).det := by
  change Matrix.trace (D.matrixHom (P.exponentEquiv.symm ell) (Matrix.diagonal z)) * _ = _
  rw [P.diagonal_alternant, P.exponent_symm_eq]

theorem indexed_continuous_diagonal_trace (ell : increasingExponentsOfDegree d r) :
    Continuous (fun x : Row d =>
      Matrix.trace (P.indexedDecomposition.matrixHom ell (Matrix.diagonal (fun j => (x j : ℂ))))) :=
  P.continuous_diagonal_trace (P.exponentEquiv.symm ell)

end TensorPowerIntegralCharacterData
end MatrixBMDrift.CompactHaarSchur
