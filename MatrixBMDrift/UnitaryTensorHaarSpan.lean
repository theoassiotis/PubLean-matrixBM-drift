module

public import MatrixBMDrift.UnitaryPolynomialRepresentationInvariant

/-! Linear continuation from unitary tensor matrices to all tensor matrices.
This is stronger than invariant-vector continuation: arbitrary linear identities
between tensor operators extend from unitary to singular matrix inputs. -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- A one-coordinate tensor diagonal is an explicit finite matrix polynomial. -/
theorem tensorPowerMatrix_coordinateScale_sum {d : ℕ} (r : ℕ) (j : Fin d) (z : ℂ) :
    tensorPowerMatrix r (coordinateScale j z) =
      ∑ w : Fin r → Fin d, z ^ wordCount j w • Matrix.single w w 1 := by
  classical
  ext v w
  simp only [coordinateScale, tensorPowerMatrix_diagonal, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hvw : v = w
  · subst w
    simp [wordCount, Finset.prod_ite, eq_comm]
  · simp [hvw, eq_comm, ite_and]

/-- The complex linear span of the actual unitary tensor matrices. -/
def tensorUnitarySpan (d r : ℕ) :
    Submodule ℂ (Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) :=
  Submodule.span ℂ (Set.range fun U : Matrix.unitaryGroup (Fin d) ℂ =>
    tensorPowerMatrix r U.val)

/-- All tensor matrices lie in the span of actual unitary tensor matrices,
including singular inputs. The proof uses finite polynomial continuation in
each diagonal coordinate and unitary-diagonal-unitary factorization. -/
theorem tensorPowerMatrix_mem_tensorUnitarySpan {d : ℕ} (r : ℕ) (A : CMatrix d d) :
    tensorPowerMatrix r A ∈ tensorUnitarySpan d r := by
  classical
  have hdiag : ∀ (s : Finset (Fin d)) (z : Fin d → ℂ)
      (U V : Matrix.unitaryGroup (Fin d) ℂ),
      tensorPowerMatrix r (U.val * Matrix.diagonal (fun i => if i ∈ s then z i else 1) * V.val)
        ∈ tensorUnitarySpan d r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z U V
      unfold tensorUnitarySpan
      simp only [Finset.notMem_empty, ite_false, Matrix.diagonal_one, Matrix.mul_one,
        ← Submonoid.coe_mul]
      apply Submodule.subset_span
      exact ⟨U * V, rfl⟩
    | @insert j s hj ih =>
      intro z U V
      let Q := tensorPowerMatrix r
        (Matrix.diagonal (fun i => if i ∈ s then z i else 1)) * tensorPowerMatrix r V.val
      let c (w : Fin r → Fin d) :=
        tensorPowerMatrix r U.val * Matrix.single w w 1 * Q
      have hcurve (a : ℂ) :
          tensorPowerMatrix r (U.val * coordinateScale j a *
            Matrix.diagonal (fun i => if i ∈ s then z i else 1) * V.val) =
            ∑ w : Fin r → Fin d, a ^ wordCount j w • c w := by
        simp only [tensorPowerMatrix_mul, tensorPowerMatrix_coordinateScale_sum,
          Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc, c, Q]
      have hc : ∀ a : ℂ, Complex.normSq a = 1 →
          ∑ w : Fin r → Fin d, a ^ wordCount j w • c w ∈ tensorUnitarySpan d r := by
        intro a ha
        rw [← hcurve]
        let W : Matrix.unitaryGroup (Fin d) ℂ :=
          ⟨coordinateScale j a, coordinateScale_mem_unitary j a ha⟩
        exact ih z (U * W) V
      have hm : Matrix.diagonal (fun i => if i ∈ insert j s then z i else 1) =
          coordinateScale j (z j) * Matrix.diagonal (fun i => if i ∈ s then z i else 1) := by
        rw [coordinateScale, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = j
        · subst i; simp [hj]
        · simp [hi]
      rw [hm, ← Matrix.mul_assoc U.val, hcurve]
      exact polynomial_curve_mem_of_unit_circle (tensorUnitarySpan d r) c (wordCount j) hc (z j)
  obtain ⟨U, V, z, rfl⟩ := exists_unitary_diagonal_unitary A
  simpa using hdiag Finset.univ z U V

/-- Any complex linear identity on tensor matrices extends from actual
unitary inputs to all matrices. This supplies the singular-matrix extension
needed when equivalent irreducible blocks are grouped. -/
theorem tensorPowerMatrix_linear_identity_of_unitary
    {d r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ →ₗ[ℂ] E)
    (hL : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, L (tensorPowerMatrix r U.val) = 0)
    (A : CMatrix d d) : L (tensorPowerMatrix r A) = 0 := by
  have hspan : tensorUnitarySpan d r ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U, rfl⟩
    exact hL U
  exact hspan (tensorPowerMatrix_mem_tensorUnitarySpan r A)

end MatrixBMDrift.UnitaryPolynomialRepresentation
