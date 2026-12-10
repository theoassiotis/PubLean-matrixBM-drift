module

public import MatrixBMDrift.AppendixBDeterminantalIntegration

/-! Absolute integrability and exact total masses of the actual equal-time
correlation determinants. The proof combines finite-rank expansion with the
proved scalar Dyson recursion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Every correlation determinant of a finite biorthogonal expansion is
absolutely integrable on the genuine product measure. -/
theorem integrable_finiteRank_kernelDeterminant {n k : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) μ) :
    Integrable (fun y : Fin k → ℝ =>
      kernelDeterminant (fun u v => ∑ i, f i u * g i v) y)
      (Measure.pi (fun _ => μ)) := by
  classical
  have hprod (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin n) :
      Integrable (fun y : Fin k → ℝ =>
        ∏ j : Fin k, f (a j) (y (σ j)) * g (a j) (y j))
        (Measure.pi (fun _ => μ)) := by
    have heq (y : Fin k → ℝ) :
        (∏ j : Fin k, f (a j) (y (σ j)) * g (a j) (y j)) =
          ∏ j : Fin k, f (a (σ.symm j)) (y j) * g (a j) (y j) := by
      simp only [Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv σ _ _ (by intro j; simp)
    simp_rw [heq]
    exact Integrable.fintype_prod (fun j => hfg (a (σ.symm j)) (a j))
  simp only [kernelDeterminant, Matrix.det_apply', Matrix.of_apply,
    Fintype.prod_sum, Finset.mul_sum]
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro a _
  exact (hprod σ a).const_mul _

/-- Dyson recursion on the actual product reference, without a formal iterated
integral convention. -/
theorem integral_kernelDeterminant_pi_succ {N k : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K N)
    (hint : Integrable (fun y : Fin (k+1) → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ))) :
    (∫ y : Fin (k+1) → ℝ, kernelDeterminant K y ∂Measure.pi (fun _ => μ)) =
      ((N : ℝ) - (k : ℝ)) *
        ∫ y : Fin k → ℝ, kernelDeterminant K y ∂Measure.pi (fun _ => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
  have hi := he.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hint
  rw [← he.integral_comp']
  change Integrable (fun p : ℝ × (Fin k → ℝ) => kernelDeterminant K (e.symm p))
    (μ.prod (Measure.pi (fun _ => μ))) at hi
  rw [integral_prod_symm _ hi]
  have heq (y : Fin k → ℝ) (a : ℝ) : e.symm (a,y) = prependPoint a y := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      prependPoint]
  change (∫ y : Fin k → ℝ, ∫ a : ℝ, kernelDeterminant K (e.symm (a,y)) ∂μ
    ∂Measure.pi (fun _ => μ)) = _
  simp_rw [heq, (integral_kernelDeterminant_prepend μ K hK _).2]
  exact integral_const_mul _ _

/-- All product integrals have precisely the finite particle factorial mass. -/
theorem integral_kernelDeterminant_pi {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K N)
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ))) (k : ℕ) :
    (∫ y : Fin k → ℝ, kernelDeterminant K y ∂Measure.pi (fun _ => μ)) =
      (N.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [kernelDeterminant, MeasureTheory.measureReal_def]
  | succ k ih =>
    rw [integral_kernelDeterminant_pi_succ μ K hK (hint _), ih]
    by_cases hk : k ≤ N
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]
    · have hz : N.descFactorial k = 0 := Nat.descFactorial_of_lt (by omega)
      have hz' : N.descFactorial (k+1) = 0 := Nat.descFactorial_of_lt (by omega)
      simp [hz]

/-- The source kernel has integrable determinants of every finite order,
including orders larger than the fixed number of particles. -/
theorem integrable_conditionedExtendedKernel_equalTime {n k : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0<t) :
    Integrable (fun y : Fin k → ℝ =>
      kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y)
      (Measure.pi (fun _ => volume.restrict D.interval)) := by
  simp_rw [conditionedExtendedKernel_equalTime_eq_sum_dual]
  apply integrable_finiteRank_kernelDeterminant
  intro i j
  simpa only [mul_comm] using (integral_forward_mul_dual D rate x hD hx hH t ht j i).1

/-- Exact factorial normalization of every actual equal-time correlation
determinant, with no Gaussian or explicit-polynomial specialization. -/
theorem integral_conditionedExtendedKernel_equalTime {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hx : ∀ i, x i ∈ D.interval)
    (hH : determinantH D.eigenfunction rate x ≠ 0) (t : Time) (ht : 0<t) (k : ℕ) :
    (∫ y : Fin k → ℝ,
      kernelDeterminant (fun u v => conditionedExtendedKernel D rate x t u t v) y
      ∂Measure.pi (fun _ => volume.restrict D.interval)) =
        (n.descFactorial k : ℝ) :=
  integral_kernelDeterminant_pi _ _
    (conditionedExtendedKernel_projection D rate x hD hx hH t ht)
    (fun _ => integrable_conditionedExtendedKernel_equalTime D rate x hD hx hH t ht) k

end MatrixBMDrift.AppendixB
