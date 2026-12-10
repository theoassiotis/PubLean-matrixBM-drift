module

public import MatrixBMDrift.UnitaryPolynomialRepresentation

/-! Exact finite Haar squares of weighted irreducible traces and of finite
pairwise inequivalent irreducible block expansions. The tensor-power consumer and its concrete decomposition are supplied in
the companion `UnitaryTensorHaarDecomposition` and `UnitaryTensorHaarGrouped` modules. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace MatrixBMDrift.CompactHaarSchur
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {m n : ℕ}

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- Expand a weighted character square into its literal finite matrix
coefficient integrals. No representation-theoretic premise is needed. -/
theorem integral_weighted_trace_mul_star_trace_expansion
    (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ))
    (hσ : Continuous fun g => (σ g : Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (∫ g, Matrix.trace ((ρ g : Matrix (Fin m) (Fin m) ℂ) * A) *
      star (Matrix.trace ((σ g : Matrix (Fin n) (Fin n) ℂ) * B)) ∂μ) =
    ∑ i : Fin m, ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin n,
      (∫ g, (ρ g : Matrix (Fin m) (Fin m) ℂ) i a *
        star ((σ g : Matrix (Fin n) (Fin n) ℂ) j b) ∂μ) *
          (A a i * star (B b j)) := by
  have hf (i a : Fin m) (j b : Fin n) : Integrable (fun g =>
      ((ρ g : Matrix (Fin m) (Fin m) ℂ) i a *
        star ((σ g : Matrix (Fin n) (Fin n) ℂ) j b)) *
          (A a i * star (B b j))) μ :=
    (((hρ.matrix_elem i a).mul (hσ.matrix_elem j b).star).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (g : G) : Matrix.trace ((ρ g : Matrix (Fin m) (Fin m) ℂ) * A) *
      star (Matrix.trace ((σ g : Matrix (Fin n) (Fin n) ℂ) * B)) =
      ∑ i : Fin m, ∑ a : Fin m, ∑ j : Fin n, ∑ b : Fin n,
        ((ρ g : Matrix (Fin m) (Fin m) ℂ) i a *
          star ((σ g : Matrix (Fin n) (Fin n) ℂ) j b)) *
            (A a i * star (B b j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ =>
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun b _ => hf i a j b))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun b _ => hf i a j b)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun b _ => hf i a j b))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun b _ => hf i a j b)]
  apply Finset.sum_congr rfl
  intro b _
  exact integral_mul_const _ _

/-- Weighted traces of inequivalent irreducible unitary representations
are exactly orthogonal for Haar probability. -/
theorem integral_weighted_trace_mul_star_trace_of_inequivalent
    (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous fun g => (ρ g : Matrix (Fin m) (Fin m) ℂ))
    (hσ : Continuous fun g => (σ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation ρ)]
    [Representation.IsIrreducible (representation σ)]
    [IsEmpty (Representation.Equiv (representation σ) (representation ρ))]
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (∫ g, Matrix.trace ((ρ g : Matrix (Fin m) (Fin m) ℂ) * A) *
      star (Matrix.trace ((σ g : Matrix (Fin n) (Fin n) ℂ) * B)) ∂μ) = 0 := by
  rw [integral_weighted_trace_mul_star_trace_expansion μ ρ σ hρ hσ A B]
  simp only [matrix_coefficient_orthogonality_of_inequivalent μ ρ σ hρ hσ,
    zero_mul, Finset.sum_const_zero]

/-- Exact weighted Schur orthogonality within one irreducible block. -/
theorem integral_weighted_trace_mul_star_trace
    (τ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hτ : Continuous fun g => (τ g : Matrix (Fin n) (Fin n) ℂ))
    [Representation.IsIrreducible (representation τ)]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∫ g, Matrix.trace ((τ g : Matrix (Fin n) (Fin n) ℂ) * A) *
      star (Matrix.trace ((τ g : Matrix (Fin n) (Fin n) ℂ) * B)) ∂μ) =
      Matrix.trace (A * star B) / (n : ℂ) := by
  classical
  rw [integral_weighted_trace_mul_star_trace_expansion μ τ τ hτ hτ A B]
  simp_rw [matrix_coefficient_orthogonality μ τ hτ]
  simp only [ite_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, div_eq_mul_inv]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring


/-- Exact finite Parseval identity for pairwise inequivalent irreducible
blocks. Multiplicity spaces may be contracted into the matrices `A i` and
`B i` before invoking this identity. -/
theorem integral_sum_weighted_trace_mul_star_sum_weighted_trace
    {κ : Type*} [Fintype κ] (N : κ → ℕ)
    (τ : ∀ i, G →* Matrix.unitaryGroup (Fin (N i)) ℂ)
    (hτ : ∀ i, Continuous fun g => (τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ))
    (hIrred : ∀ i, Representation.IsIrreducible (representation (τ i)))
    (hNe : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv
      (representation (τ j)) (representation (τ i))))
    (A B : ∀ i, Matrix (Fin (N i)) (Fin (N i)) ℂ) :
    (∫ g, (∑ i, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * A i)) *
      star (∑ i, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * B i)) ∂μ) =
      ∑ i, Matrix.trace (A i * star (B i)) / (N i : ℂ) := by
  classical
  have hf (i j : κ) : Integrable (fun g =>
      Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * A i) *
      star (Matrix.trace ((τ j g : Matrix (Fin (N j)) (Fin (N j)) ℂ) * B j))) μ :=
    (((hτ i).matrix_mul continuous_const).matrix_trace.mul
      ((hτ j).matrix_mul continuous_const).matrix_trace.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (g : G) :
      (∑ i, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * A i)) *
        star (∑ i, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * B i)) =
      ∑ i, ∑ j, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * A i) *
        star (Matrix.trace ((τ j g : Matrix (Fin (N j)) (Fin (N j)) ℂ) * B j)) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  have hv (j : κ) :
      (∫ g, Matrix.trace ((τ i g : Matrix (Fin (N i)) (Fin (N i)) ℂ) * A i) *
        star (Matrix.trace ((τ j g : Matrix (Fin (N j)) (Fin (N j)) ℂ) * B j)) ∂μ) =
      if i = j then Matrix.trace (A i * star (B i)) / (N i : ℂ) else 0 := by
    have := hIrred i
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      exact integral_weighted_trace_mul_star_trace μ (τ i) (hτ i) (A i) (B i)
    · have := hIrred j
      have := hNe i j hij
      rw [ite_eq_right hij]
      exact integral_weighted_trace_mul_star_trace_of_inequivalent μ
        (τ i) (τ j) (hτ i) (hτ j) (A i) (B j)
  simp_rw [hv]
  simp

end
end MatrixBMDrift.CompactHaarSchur
