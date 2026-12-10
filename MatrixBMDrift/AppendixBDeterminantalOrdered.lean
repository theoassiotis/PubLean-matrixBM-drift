module

public import MatrixBMDrift.AppendixBDeterminantalSingleTime

/-! The ordered-chamber adapter for continuous factorial correlations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The diffuse chamber partition for nonnegative measurable integrals. -/
theorem lintegral_eq_factorial_mul_lintegral_strictChamber {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (Fin n → ℝ) → ℝ≥0∞)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) y, F (y ∘ σ) = F y) :
    (∫⁻ y, F y ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ≥0∞) * ∫⁻ y in InterlacingDiffusions.strictChamber n,
        F y ∂Measure.pi (fun _ => μ) := by
  have hcover : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ),
      y ∈ ⋃ σ : Equiv.Perm (Fin n), InterlacingDiffusions.permutedStrictChamber σ := by
    rw [InterlacingDiffusions.iUnion_permutedStrictChamber]
    exact InterlacingDiffusions.ae_injective_tuple μ n
  have hp (σ : Equiv.Perm (Fin n)) :
      (∫⁻ y in InterlacingDiffusions.permutedStrictChamber σ, F y ∂Measure.pi (fun _ => μ)) =
      ∫⁻ y in InterlacingDiffusions.strictChamber n, F y ∂Measure.pi (fun _ => μ) := by
    have he := (InterlacingDiffusions.measurePreserving_coordinatePerm μ σ).setLIntegral_comp_preimage_emb
      (InterlacingDiffusions.coordinatePerm σ).measurableEmbedding F
      (InterlacingDiffusions.strictChamber n)
    change (∫⁻ y in InterlacingDiffusions.permutedStrictChamber σ, F (y ∘ σ)
      ∂Measure.pi (fun _ => μ)) = _ at he
    simpa only [hsymm σ] using he
  calc
    _ = ∫⁻ y in ⋃ σ : Equiv.Perm (Fin n), InterlacingDiffusions.permutedStrictChamber σ,
        F y ∂Measure.pi (fun _ => μ) := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' σ : Equiv.Perm (Fin n),
        ∫⁻ y in InterlacingDiffusions.permutedStrictChamber σ, F y ∂Measure.pi (fun _ => μ) :=
      lintegral_iUnion InterlacingDiffusions.measurableSet_permutedStrictChamber
        (InterlacingDiffusions.pairwise_disjoint_permutedStrictChamber n) F
    _ = _ := by simp [hp, tsum_fintype, Fintype.card_perm, nsmul_eq_mul]

/-- A symmetric integrable density positive on the ordered chamber is
positive almost everywhere on the full product measure. -/
theorem nonneg_ae_of_strictChamber {n : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (F : (Fin n → ℝ) → ℝ) (hi : Integrable F (Measure.pi (fun _ => μ)))
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) y, F (y ∘ σ) = F y)
    (hnonneg : ∀ᵐ y ∂(Measure.pi (fun _ => μ)).restrict (InterlacingDiffusions.strictChamber n),
      0 ≤ F y) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => μ), 0 ≤ F y := by
  have hg : Integrable (fun y => |F y| - F y) (Measure.pi (fun _ => μ)) :=
    hi.abs.sub hi
  have hz : (∫ y in InterlacingDiffusions.strictChamber n, |F y| - F y
      ∂Measure.pi (fun _ => μ)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hnonneg] with y hy
    simp [abs_of_nonneg hy]
  have hfull := InterlacingDiffusions.integral_eq_factorial_mul_integral_strictChamber μ
    (fun y => |F y| - F y) hg (fun σ y => by rw [hsymm σ])
  rw [hz, mul_zero] at hfull
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => sub_nonneg.mpr (le_abs_self (F y))) hg).mp hfull
  filter_upwards [hae] with y hy
  change |F y| - F y = 0 at hy
  linarith [abs_nonneg (F y)]

/-- A finite factorial observable on spatial rows, including multiplicities. -/
def rowFactorialCount {N k : ℕ} (S : Set (Fin k → ℝ)) (y : Fin N → ℝ) : ℝ≥0∞ :=
  ∑ slot : Fin k ↪ Fin N, S.indicator (fun _ => 1) (y ∘ slot)

theorem rowFactorialCount_comp_perm {N k : ℕ} (S : Set (Fin k → ℝ))
    (y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    rowFactorialCount S (y ∘ σ) = rowFactorialCount S y := by
  classical
  let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
    { toFun := fun slot => slot.trans σ.toEmbedding
      invFun := fun slot => slot.trans σ.symm.toEmbedding
      left_inv := fun slot => by ext i; simp
      right_inv := fun slot => by ext i; simp }
  exact Fintype.sum_equiv e _ _ (fun slot => rfl)

/-- A factorial measure of a density is the actual integral of the finite
labelled factorial count. -/
theorem rowFactorialMeasure_withDensity_apply {N k : ℕ} (ν : Measure (Fin N → ℝ))
    (H : (Fin N → ℝ) → ℝ≥0∞) (hH : Measurable H) (S : Set (Fin k → ℝ)) (hS : MeasurableSet S) :
    rowFactorialMeasure (ν.withDensity H) k S = ∫⁻ y, H y * rowFactorialCount S y ∂ν := by
  classical
  have hsel (slot : Fin k ↪ Fin N) : Measurable (fun y : Fin N → ℝ => y ∘ slot) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (slot i))
  unfold rowFactorialMeasure rowFactorialCount
  rw [Measure.finsetSum_apply]
  have hterm (slot : Fin k ↪ Fin N) :
      (ν.withDensity H).map (fun y => y ∘ slot) S =
        ∫⁻ y, ((fun y : Fin N → ℝ => y ∘ slot) ⁻¹' S).indicator H y ∂ν := by
    rw [Measure.map_apply (hsel slot) hS, withDensity_apply _ (hS.preimage (hsel slot)),
      lintegral_indicator (hS.preimage (hsel slot))]
  simp_rw [hterm]
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro slot _
    by_cases hy : y ∘ slot ∈ S <;> simp [hy]
  · intro slot _
    exact hH.indicator (hS.preimage (hsel slot))

/-- The ordered density has no factorial prefactor. -/
def orderedProjectionEnsembleLaw (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (N : ℕ) :
    Measure (Fin N → ℝ) :=
  ((Measure.pi (fun _ => μ)).restrict (InterlacingDiffusions.strictChamber N)).withDensity
    (fun y => ENNReal.ofReal (kernelDeterminant K y))

/-- Forgetting particle labels gives exactly the same factorial measures
from the ordered density and its symmetric full-product counterpart. -/
theorem rowFactorialMeasure_ordered_eq_projection {N k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (K : ℝ → ℝ → ℝ) (hdet : Measurable (fun y : Fin N → ℝ => kernelDeterminant K y)) :
    rowFactorialMeasure (orderedProjectionEnsembleLaw μ K N) k =
      rowFactorialMeasure (projectionEnsembleLaw μ K N) k := by
  classical
  ext S hS
  rw [orderedProjectionEnsembleLaw, projectionEnsembleLaw,
    rowFactorialMeasure_withDensity_apply _ _ hdet.ennreal_ofReal _ hS,
    rowFactorialMeasure_withDensity_apply _ _ (hdet.div_const _).ennreal_ofReal _ hS]
  let F : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (kernelDeterminant K y) * rowFactorialCount S y
  have hs (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) : F (y ∘ σ) = F y := by
    dsimp [F]
    rw [kernelDeterminant_comp_perm, rowFactorialCount_comp_perm]
  have hc := lintegral_eq_factorial_mul_lintegral_strictChamber μ F hs
  have hp : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hd (y : Fin N → ℝ) :
      ENNReal.ofReal (kernelDeterminant K y / (N.factorial : ℝ)) * rowFactorialCount S y =
        (N.factorial : ℝ≥0∞)⁻¹ * F y := by
    rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast, div_eq_mul_inv]
    dsimp [F]
    ac_rfl
  simp_rw [hd]
  rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]),
    hc, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N)
      (by simp), one_mul]

/-- Actual ordered continuous projection ensembles have the same kernel in
every lower factorial correlation. This consumes only the top density and
proved projection identities, not an Eynard–Mehta or factorial-slice premise. -/
theorem rowFactorialMeasure_orderedProjectionEnsembleLaw {k m : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (K : ℝ → ℝ → ℝ) (hK : ProjectionKernel μ K (k+m))
    (hdet : ∀ k, Measurable (fun y : Fin k → ℝ => kernelDeterminant K y))
    (hint : ∀ k, Integrable (fun y : Fin k → ℝ => kernelDeterminant K y)
      (Measure.pi (fun _ => μ)))
    (hnonneg : ∀ᵐ y ∂(Measure.pi (fun _ : Fin (k+m) => μ)).restrict
      (InterlacingDiffusions.strictChamber (k+m)), 0 ≤ kernelDeterminant K y) :
    rowFactorialMeasure (orderedProjectionEnsembleLaw μ K (k+m)) k =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun y => ENNReal.ofReal (kernelDeterminant K y)) := by
  rw [rowFactorialMeasure_ordered_eq_projection μ K (hdet _)]
  apply rowFactorialMeasure_projectionEnsembleLaw μ K hK hdet hint
  exact nonneg_ae_of_strictChamber μ _ (hint _) (fun σ y => kernelDeterminant_comp_perm K y σ) hnonneg

end MatrixBMDrift.AppendixB
