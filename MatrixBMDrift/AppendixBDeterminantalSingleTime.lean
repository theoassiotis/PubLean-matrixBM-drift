module

public import MatrixBMDrift.AppendixBDeterminantalMarginal
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding

/-! Single-time factorial correlations of the actual continuous projection
ensemble. No factorial marginal evaluation is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The terminal slots retained by the literal repeated-coordinate deletion. -/
def retainedSlot (k : ℕ) : (m : ℕ) → Fin k ↪ Fin (k+m)
  | 0 => Function.Embedding.refl _
  | m+1 => (retainedSlot k m).trans ⟨Fin.succ, Fin.succ_injective _⟩

@[simp] theorem deleteCoordinates_apply (k m : ℕ) (y : Fin (k+m) → ℝ) (i : Fin k) :
    deleteCoordinates k m y i = y (retainedSlot k m i) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (Fin.tail y)

/-- Correlation determinants are invariant under simultaneous relabelling. -/
theorem kernelDeterminant_comp_perm {k : ℕ} (K : ℝ → ℝ → ℝ)
    (y : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    kernelDeterminant K (y ∘ σ) = kernelDeterminant K y :=
  Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j : Fin k => K (y i) (y j))

/-- The symmetric full-size projection ensemble on the genuine product measure. -/
def projectionEnsembleLaw (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (N : ℕ) :
    Measure (Fin N → ℝ) :=
  (Measure.pi (fun _ => μ)).withDensity
    (fun y => ENNReal.ofReal (kernelDeterminant K y / (N.factorial : ℝ)))

/-- No ordering convention enters this particle-label symmetry. -/
theorem projectionEnsembleLaw_map_perm {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hdet : Measurable (fun y : Fin N → ℝ => kernelDeterminant K y))
    (σ : Equiv.Perm (Fin N)) :
    (projectionEnsembleLaw μ K N).map (InterlacingDiffusions.coordinatePerm σ) =
      projectionEnsembleLaw μ K N := by
  rw [projectionEnsembleLaw, map_withDensity_measurableEquiv _
    (InterlacingDiffusions.measurePreserving_coordinatePerm μ σ) _
    (hdet.div_const _).ennreal_ofReal]
  congr 1
  funext y
  change ENNReal.ofReal (kernelDeterminant K (y ∘ σ.symm) / (N.factorial : ℝ)) = _
  rw [kernelDeterminant_comp_perm]

/-- Every injective labelled selection has the exact same lower correlation
marginal, obtained by actual repeated Fubini integration. -/
theorem projectionEnsembleLaw_slot_marginal {k m : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K (k+m))
    (hdet : ∀ k, Measurable (fun y : Fin k → ℝ => kernelDeterminant K y))
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ)))
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+m) => μ), 0 ≤ kernelDeterminant K y)
    (slot : Fin k ↪ Fin (k+m)) :
    (projectionEnsembleLaw μ K (k+m)).map (fun y => y ∘ slot) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun y => ENNReal.ofReal (((m.factorial : ℝ) / ((k+m).factorial : ℝ)) *
          kernelDeterminant K y)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (retainedSlot k m) slot
    (retainedSlot k m).injective slot.injective
  have heq : (fun y : Fin (k+m) → ℝ => y ∘ slot) =
      deleteCoordinates k m ∘ InterlacingDiffusions.coordinatePerm σ := by
    funext y i
    simp only [Function.comp_apply, deleteCoordinates_apply,
      InterlacingDiffusions.coordinatePerm]
    exact congrArg y (hσ i).symm
  rw [heq, ← Measure.map_map (measurable_deleteCoordinates k m)
    (InterlacingDiffusions.coordinatePerm σ).measurable,
    projectionEnsembleLaw_map_perm μ K (hdet _) σ]
  exact map_kernelDensity_full_marginal μ K hK hdet hint hnonneg

/-- Literal factorial measure: the sum over distinct particle-label injections. -/
def rowFactorialMeasure {N : ℕ} (P : Measure (Fin N → ℝ)) (k : ℕ) : Measure (Fin k → ℝ) :=
  ∑ slot : Fin k ↪ Fin N, P.map (fun y => y ∘ slot)

/-- All factorial correlations of the continuous full-size projection ensemble
are the determinants of the very same kernel. The factorial constants are
proved from the number of labelled injections and the measured marginals. -/
theorem rowFactorialMeasure_projectionEnsembleLaw {k m : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : ℝ → ℝ → ℝ)
    (hK : ProjectionKernel μ K (k+m))
    (hdet : ∀ k, Measurable (fun y : Fin k → ℝ => kernelDeterminant K y))
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ)))
    (hnonneg : ∀ᵐ y ∂Measure.pi (fun _ : Fin (k+m) => μ), 0 ≤ kernelDeterminant K y) :
    rowFactorialMeasure (projectionEnsembleLaw μ K (k+m)) k =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun y => ENNReal.ofReal (kernelDeterminant K y)) := by
  classical
  have hcard : (Fintype.card (Fin k ↪ Fin (k+m)) : ℝ) *
      ((m.factorial : ℝ) / ((k+m).factorial : ℝ)) = 1 := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    have hf := Nat.factorial_mul_descFactorial (n := k+m) (k := k) (by omega)
    rw [Nat.add_sub_cancel_left] at hf
    have hfr : (m.factorial : ℝ) * ((k+m).descFactorial k : ℝ) = ((k+m).factorial : ℝ) := by
      exact_mod_cast hf
    rw [← mul_div_assoc, mul_comm _ (m.factorial : ℝ), hfr, div_self]
    exact_mod_cast Nat.factorial_ne_zero (k+m)
  ext S hS
  unfold rowFactorialMeasure
  rw [Measure.finsetSum_apply, withDensity_apply _ hS]
  simp_rw [projectionEnsembleLaw_slot_marginal μ K hK hdet hint hnonneg,
    withDensity_apply _ hS]
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro y
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he : (Fintype.card (Fin k ↪ Fin (k+m)) : ℝ≥0∞) =
        ENNReal.ofReal (Fintype.card (Fin k ↪ Fin (k+m)) : ℝ) := by simp
    rw [he, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hcard, one_mul]
  · intro slot _
    exact (measurable_const.mul (hdet k)).ennreal_ofReal

end MatrixBMDrift.AppendixB
