module

public import MatrixBMDrift.UnitaryTensorHaarMoments

/-! A precise full-matrix decomposition interface for evaluating balanced
moments of the actual tensor power. The concrete construction from semisimple tensor summands is proved in
`UnitaryTensorHaarGrouped`. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace MatrixBMDrift.UnitaryPolynomialRepresentation
noncomputable section

/-- Grouped irreducible polynomial blocks for a tensor power. The character
identity is required on the entire matrix monoid, including singular matrices;
a unitary-only character identity would not suffice for the Haar-square result.
All multiplicities and dimensions retain their literal finite values. -/
structure TensorPowerIrreducibleTraceDecomposition
    (d r : ℕ) (κ : Type*) [Fintype κ] where
  dimension : κ → ℕ
  multiplicity : κ → ℕ
  matrixHom : ∀ i, Matrix (Fin d) (Fin d) ℂ →*
    Matrix (Fin (dimension i)) (Fin (dimension i)) ℂ
  unitaryHom : ∀ i, Matrix.unitaryGroup (Fin d) ℂ →*
    Matrix.unitaryGroup (Fin (dimension i)) ℂ
  continuous : ∀ i, Continuous fun U =>
    (unitaryHom i U : Matrix (Fin (dimension i)) (Fin (dimension i)) ℂ)
  irreducible : ∀ i, Representation.IsIrreducible
    (CompactHaarSchur.representation (unitaryHom i))
  inequivalent : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv
    (CompactHaarSchur.representation (unitaryHom j))
    (CompactHaarSchur.representation (unitaryHom i)))
  restrict_unitary : ∀ i (U : Matrix.unitaryGroup (Fin d) ℂ),
    matrixHom i U.val = (unitaryHom i U).val
  map_star : ∀ i (A : Matrix (Fin d) (Fin d) ℂ),
    matrixHom i (star A) = star (matrixHom i A)
  trace_eq : ∀ A : Matrix (Fin d) (Fin d) ℂ,
    Matrix.trace (tensorPowerMatrix r A) =
      ∑ i, (multiplicity i : ℂ) * Matrix.trace (matrixHom i A)

namespace TensorPowerIrreducibleTraceDecomposition

variable {d r : ℕ} {κ : Type*} [Fintype κ]
    (D : TensorPowerIrreducibleTraceDecomposition d r κ)

/-- The full-matrix trace contract gives the actual tensor trace against
an arbitrary matrix as a finite sum of weighted irreducible unitary traces. -/
theorem trace_mul_pow_eq_sum (B : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.trace (B * U.val) ^ r =
      ∑ i, Matrix.trace ((D.unitaryHom i U).val *
        ((D.multiplicity i : ℂ) • D.matrixHom i B)) := by
  rw [Matrix.trace_mul_comm B U.val, ← trace_tensorPowerMatrix, D.trace_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, D.restrict_unitary, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact finite balanced Haar moment of the literal defining trace. The
only remaining representation input is the explicit decomposition `D`. -/
theorem integral_trace_pow_mul_star_trace_pow (B : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      Matrix.trace (B * U.val) ^ r * star (Matrix.trace (B * U.val) ^ r)
        ∂unitaryHaar d) =
    ∑ i, (D.multiplicity i : ℂ) ^ 2 *
      Matrix.trace (D.matrixHom i (B * star B)) / (D.dimension i : ℂ) := by
  simp_rw [D.trace_mul_pow_eq_sum B]
  rw [CompactHaarSchur.integral_sum_weighted_trace_mul_star_sum_weighted_trace
    (unitaryHaar d) D.dimension D.unitaryHom D.continuous D.irreducible D.inequivalent]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, D.map_star]
  simp only [star_smul, star_natCast, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- The same moment as a real norm power, with an explicit complex cast.
Taking real parts gives a real-valued finite sum without any positivity premise. -/
theorem integral_norm_trace_even_pow_complex (B : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (‖Matrix.trace (B * U.val)‖ ^ (2 * r) : ℂ) ∂unitaryHaar d) =
    ∑ i, (D.multiplicity i : ℂ) ^ 2 *
      Matrix.trace (D.matrixHom i (B * star B)) / (D.dimension i : ℂ) := by
  rw [← D.integral_trace_pow_mul_star_trace_pow B]
  apply integral_congr_ae
  filter_upwards [] with U
  change _ = _ * (starRingEnd ℂ) _
  rw [Complex.mul_conj', norm_pow, Complex.ofReal_pow, ← pow_mul]
  rw [Nat.mul_comm]


/-- Real-valued finite balanced moment of the actual defining trace. -/
theorem integral_norm_trace_even_pow (B : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ‖Matrix.trace (B * U.val)‖ ^ (2 * r) ∂unitaryHaar d) =
    (∑ i, (D.multiplicity i : ℂ) ^ 2 *
      Matrix.trace (D.matrixHom i (B * star B)) / (D.dimension i : ℂ)).re := by
  have h := congrArg Complex.re (D.integral_norm_trace_even_pow_complex B)
  have hc : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (‖Matrix.trace (B * U.val)‖ : ℂ) ^ (2 * r) ∂unitaryHaar d).re =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ‖Matrix.trace (B * U.val)‖ ^ (2 * r) ∂unitaryHaar d := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal]
    rfl
  rw [hc] at h
  exact h

end TensorPowerIrreducibleTraceDecomposition
end
end MatrixBMDrift.UnitaryPolynomialRepresentation
