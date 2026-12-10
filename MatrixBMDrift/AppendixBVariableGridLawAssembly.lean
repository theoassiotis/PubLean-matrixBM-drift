module

public import MatrixBMDrift.AppendixBVariableGridFactorial
public import MatrixBMDrift.AppendixBVariableGridSymmetry
public import MatrixBMDrift.AppendixBMixedGridReference

/-! Assemble the actual factorial measures from the varying-width spatial
slot marginals with their complement-factorial weights. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory InfiniteDyson Set Matrix
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- A marked slot's contribution, with its exact complement factorial. -/
def variableGridSlotCorrelationDensity (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (e : Fin k ↪ (Σ a : J, Fin (capacity a))) :
    (Fin k → J × ℝ) → ℝ≥0∞ :=
  markedLevelDensity (fun i => (e i).1) (fun z =>
    variableGridSlotMarginalCoefficient capacity (fun i => (e i).1) *
      D (levelVectorInsertion (fun i => (e i).1) z))

theorem measurable_variableGridSlotCorrelationDensity (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (hD : Measurable D) (e : Fin k ↪ (Σ a : J, Fin (capacity a))) :
    Measurable (variableGridSlotCorrelationDensity J capacity D e) :=
  measurable_markedLevelDensity _ _ (measurable_const.mul
    (hD.comp (measurable_levelVectorInsertion _)))

/-- Summing all distinct-slot choices cancels every complement factorial,
leaving exactly the common marked density. Overflowing mark vectors are zero. -/
theorem sum_variableGridSlotCorrelationDensity (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞)
    (hoverflow : ∀ u, (∃ a, capacity a < markCount (fun i => (u i).1) a) → D u = 0)
    (u : Fin k → J × ℝ) :
    (∑ e : Fin k ↪ (Σ a : J, Fin (capacity a)), variableGridSlotCorrelationDensity J capacity D e u) = D u := by
  let γ : Fin k → J := fun i => (u i).1
  have hterm (e : Fin k ↪ (Σ a : J, Fin (capacity a))) :
      variableGridSlotCorrelationDensity J capacity D e u =
        if (fun i => (e i).1) = γ then variableGridSlotMarginalCoefficient capacity γ * D u else 0 := by
    unfold variableGridSlotCorrelationDensity markedLevelDensity
    by_cases he : (fun i => (e i).1) = γ
    · have hu : levelVectorInsertion γ (fun i => (u i).2) = u := by
        funext i
        exact Prod.eta (u i)
      simp only [show (fun i => (u i).1) = (fun i => (e i).1) from he.symm,
        ite_true, he, hu]
    · simp only [show ¬(fun i => (u i).1) = (fun i => (e i).1) from Ne.symm he,
        ite_false, he]
  simp_rw [hterm]
  have hsum : (∑ e : Fin k ↪ (Σ a : J, Fin (capacity a)),
      if (fun i => (e i).1) = γ then variableGridSlotMarginalCoefficient capacity γ * D u else 0) =
      (Fintype.card (VariableGridSlotsWithMarks J capacity γ) : ℝ≥0∞) *
        (variableGridSlotMarginalCoefficient capacity γ * D u) := by
    rw [← Finset.sum_filter]
    simp [VariableGridSlotsWithMarks, ← Fintype.card_subtype, nsmul_eq_mul]
  rw [hsum]
  by_cases hγ : ∀ a, markCount γ a ≤ capacity a
  · rw [← mul_assoc, card_variableGridSlotsWithMarks_mul_coefficient J capacity γ hγ, one_mul]
  · have hz : D u = 0 := hoverflow u (by simpa only [not_forall, not_le] using hγ)
    rw [hz, mul_zero, mul_zero]

/-- Assembly from actual spatial slot marginal laws. This is a theorem about
the unchanged upstream expected factorial measure, rather than a substitute
factorial carrier or a reweighted reference measure. -/
theorem expectedFactorialMeasure_dependentGrid_eq_withDensity (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (P : Measure ((a : J) → Fin (capacity a) → ℝ))
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (hD : Measurable D)
    (hoverflow : ∀ u, (∃ a, capacity a < markCount (fun i => (u i).1) a) → D u = 0)
    (hslot : ∀ e : Fin k ↪ (Σ a : J, Fin (capacity a)),
      P.map (fun y i => y (e i).1 (e i).2) =
        (Measure.pi (fun _ : Fin k => μ)).withDensity (fun z =>
          variableGridSlotMarginalCoefficient capacity (fun i => (e i).1) *
            D (levelVectorInsertion (fun i => (e i).1) z))) :
    expectedFactorialMeasure (P.map (dependentGridConfigurationPath J capacity)) J k =
      (gridMarkedReference J k μ).withDensity D := by
  rw [expectedFactorialMeasure_dependentGrid_eq_sum]
  have hterm (e : Fin k ↪ (Σ a : J, Fin (capacity a))) :
      P.map (fun y i => ((e i).1, y (e i).1 (e i).2)) =
        (gridMarkedReference J k μ).withDensity (variableGridSlotCorrelationDensity J capacity D e) := by
    have hf : Measurable (fun z : Fin k → ℝ =>
        variableGridSlotMarginalCoefficient capacity (fun i => (e i).1) *
          D (levelVectorInsertion (fun i => (e i).1) z)) :=
      measurable_const.mul (hD.comp (measurable_levelVectorInsertion _))
    rw [variableGridSlotCorrelationDensity, ← map_levelVectorInsertion_withDensity_grid μ _ _ hf, ← hslot e]
    have he : Measurable (fun y : (a : J) → Fin (capacity a) → ℝ => fun i => y (e i).1 (e i).2) :=
      measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)
    rw [Measure.map_map (measurable_levelVectorInsertion _) he]
    rfl
  simp_rw [hterm]
  ext S hS
  rw [Measure.finsetSum_apply, withDensity_apply _ hS]
  simp_rw [withDensity_apply _ hS]
  rw [← lintegral_finsetSum _ (fun e _ => measurable_variableGridSlotCorrelationDensity J capacity D hD e)]
  exact lintegral_congr (sum_variableGridSlotCorrelationDensity J capacity D hoverflow)


/-- The varying-width determinant law gives every factorial density once
the scalar contraction and capacity overflow identities have been verified. -/
theorem expectedFactorialMeasure_variableGridSymmetricLaw (J : Finset ℝ)
    (capacity : J → ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (K : J → ℝ → J → ℝ → ℝ)
    (hK : Measurable (fun p : (J × ℝ) × (J × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2))
    (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hi : Integrable F (variableGridProductReference capacity μ))
    (hn : ∀ᵐ y ∂variableGridProductReference capacity μ, 0 ≤ F y)
    (k : ℕ) (hoverflow : ∀ u : Fin k → J × ℝ,
      (∃ a, capacity a < markCount (fun i => (u i).1) a) →
        markedKernelDeterminant K u = 0) :
    (∀ᵐ u ∂gridMarkedReference J k μ, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure
      ((variableGridSymmetricLaw capacity μ F).map (dependentGridConfigurationPath J capacity))
      J k = (gridMarkedReference J k μ).withDensity
        (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hdet : Measurable (markedKernelDeterminant (k := k) K) := by
    unfold markedKernelDeterminant
    have hd : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
      continuous_id.matrix_det
    apply hd.measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hpair : Measurable (fun u : Fin k → J × ℝ => (u i,u j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp hpair
  have hslot (e : Fin k ↪ (Σ a : J, Fin (capacity a))) :=
    variableGridSymmetricLaw_slot_marginal capacity μ K hrec F hF hi hn e
  constructor
  · apply ae_nonneg_gridMarkedReference_of_slices μ _ hdet
    intro γ
    by_cases hγ : ∀ a, markCount γ a ≤ capacity a
    · have hcancel := card_variableGridSlotsWithMarks_mul_coefficient J capacity γ hγ
      have hne : Fintype.card (VariableGridSlotsWithMarks J capacity γ) ≠ 0 := by
        intro hzero
        rw [hzero, Nat.cast_zero, zero_mul] at hcancel
        exact zero_ne_one hcancel
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have hneg := (hslot e.val).2.2
      rw [e.property] at hneg
      exact hneg
    · have hmore : ∃ a, capacity a < markCount γ a :=
        by simpa only [not_forall, not_le] using hγ
      exact Eventually.of_forall fun x =>
        (hoverflow (levelVectorInsertion γ x) hmore).ge
  · refine expectedFactorialMeasure_dependentGrid_eq_withDensity J capacity μ _
      _ hdet.ennreal_ofReal (fun u hu => by rw [hoverflow u hu, ENNReal.ofReal_zero]) ?_
    exact fun e => (hslot e).1


/-- A full determinant for variable-width rows is invariant under independent
slot permutations within every row. -/
theorem variableGridFullDeterminant_rowPerm (J : Finset ℝ) (capacity : J → ℕ)
    (K : J → ℝ → J → ℝ → ℝ)
    (F : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (σ : (a : J) → Equiv.Perm (Fin (capacity a))) (y : (a : J) → Fin (capacity a) → ℝ) :
    F (fun a => y a ∘ σ a) = F y := by
  rw [hF,hF]
  let E := Equiv.sigmaCongrRight σ
  let M := Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
    K a.1 (y a.1 a.2) b.1 (y b.1 b.2)
  change (M.submatrix E E).det = M.det
  exact Matrix.det_submatrix_equiv_self E M

/-- The ordered varying-width determinant law has the same factorial
determinants on the original marked configuration reference. -/
theorem expectedFactorialMeasure_variableGridOrderedLaw (J : Finset ℝ)
    (capacity : J → ℕ) (μ : Measure ℝ) [SigmaFinite μ] [NullSingletonClass μ]
    (K : J → ℝ → J → ℝ → ℝ)
    (hK : Measurable (fun p : (J × ℝ) × (J × ℝ) => K p.1.1 p.1.2 p.2.1 p.2.2))
    (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F : ((a : J) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a : J, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hFm : Measurable F)
    (hi : Integrable F (variableGridOrderedReference J capacity μ))
    (hn : ∀ᵐ y ∂variableGridOrderedReference J capacity μ, 0 ≤ F y)
    (k : ℕ) (hoverflow : ∀ u : Fin k → J × ℝ,
      (∃ a, capacity a < markCount (fun i => (u i).1) a) →
        markedKernelDeterminant K u = 0) :
    (∀ᵐ u ∂gridMarkedReference J k μ, 0 ≤ markedKernelDeterminant K u) ∧
    expectedFactorialMeasure
      ((variableGridOrderedLaw J capacity μ F).map (dependentGridConfigurationPath J capacity))
      J k = (gridMarkedReference J k μ).withDensity
        (fun u => ENNReal.ofReal (markedKernelDeterminant K u)) := by
  have hs := variableGridFullDeterminant_rowPerm J capacity K F hF
  rw [expectedFactorialMeasure_variableGridOrderedLaw_eq_variableGridSymmetricLaw J capacity μ F hFm hs]
  exact expectedFactorialMeasure_variableGridSymmetricLaw J capacity μ K hK hrec F hF
    (integrable_variableGridProduct_of_ordered J capacity μ F hFm hs hi)
    (nonneg_ae_variableGridProduct_of_ordered J capacity μ F hFm hs hn) k hoverflow

end MatrixBMDrift.AppendixB
