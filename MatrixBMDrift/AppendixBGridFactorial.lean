module

public import MatrixBMDrift.AppendixBGridSymmetry
public import MatrixBMDrift.AppendixBArrayCorrelations

/-! Assembly of actual slot marginals on a finite equal-width marked grid.
The only analytic premise is the displayed law of each literal slot projection. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory InfiniteDyson Set
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- Number of observations assigned to a given row. -/
def gridMarkCount {J : Finset ℝ} {k : ℕ} (γ : Fin k → J) (a : J) : ℕ :=
  Fintype.card {i : Fin k // γ i = a}

/-- The scalar coefficient of one labelled-slot marginal. -/
def gridSlotMarginalCoefficient (J : Finset ℝ) (n : ℕ) {k : ℕ} (γ : Fin k → J) : ℝ≥0∞ :=
  (∏ a : J, ((n - gridMarkCount γ a).factorial : ℝ≥0∞)) /
    (n.factorial : ℝ≥0∞) ^ J.card

/-- Slot embeddings with one prescribed vector of row marks. -/
abbrev GridSlotsWithMarks (J : Finset ℝ) (n : ℕ) {k : ℕ} (γ : Fin k → J) :=
  {e : Fin k ↪ J × Fin n // (fun i => (e i).1) = γ}

/-- Choosing distinct slots with prescribed marks is equivalent to choosing,
independently in each row, an embedding of that mark's observation fiber. -/
def gridSlotsWithMarksEquiv (J : Finset ℝ) (n : ℕ) {k : ℕ} (γ : Fin k → J) :
    GridSlotsWithMarks J n γ ≃ ((a : J) → {i : Fin k // γ i = a} ↪ Fin n) where
  toFun e a :=
    { toFun i := (e.val i.val).2
      inj' := by
        intro i j hij
        apply Subtype.ext
        apply e.val.injective
        apply Prod.ext
        · exact (congrFun e.property i.val).trans
            (i.property.trans (j.property.symm.trans (congrFun e.property j.val).symm))
        · exact hij }
  invFun es :=
    ⟨(Equiv.sigmaFiberEquiv γ).symm.toEmbedding |>.trans
      ((Function.Embedding.sigmaMap (Function.Embedding.refl J) es).trans
        (Equiv.sigmaEquivProd J (Fin n)).toEmbedding), rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Prod.ext (congrFun e.property i).symm rfl
  right_inv es := by
    funext a
    apply Function.Embedding.ext
    intro i
    rcases i with ⟨i, hi⟩
    subst a
    rfl

theorem card_gridSlotsWithMarks (J : Finset ℝ) (n : ℕ) {k : ℕ} (γ : Fin k → J) :
    Fintype.card (GridSlotsWithMarks J n γ) =
      ∏ a : J, n.descFactorial (gridMarkCount γ a) := by
  rw [Fintype.card_congr (gridSlotsWithMarksEquiv J n γ), Fintype.card_pi]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, gridMarkCount]

/-- The multiplicity of compatible slot embeddings exactly cancels the
complement-factorial coefficient of a slot marginal. -/
theorem card_gridSlotsWithMarks_mul_coefficient (J : Finset ℝ) (n : ℕ) {k : ℕ}
    (γ : Fin k → J) (hγ : ∀ a, gridMarkCount γ a ≤ n) :
    (Fintype.card (GridSlotsWithMarks J n γ) : ℝ≥0∞) *
      gridSlotMarginalCoefficient J n γ = 1 := by
  have hn : (∏ a : J, n.descFactorial (gridMarkCount γ a)) *
      (∏ a : J, (n - gridMarkCount γ a).factorial) = n.factorial ^ J.card := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ _a : J, n.factorial := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial (hγ a))
      _ = _ := by simp
  rw [card_gridSlotsWithMarks, gridSlotMarginalCoefficient, ← mul_div_assoc]
  have hcast : ((∏ a : J, n.descFactorial (gridMarkCount γ a) : ℕ) : ℝ≥0∞) *
      (∏ a : J, ((n - gridMarkCount γ a).factorial : ℝ≥0∞)) =
      (n.factorial : ℝ≥0∞) ^ J.card := by
    exact_mod_cast hn
  rw [hcast, ENNReal.div_self (by simp [Nat.factorial_ne_zero]) (by simp)]

/-- Counting measure on every row mark and scalar measure on every location. -/
def gridMarkedReference (J : Finset ℝ) (k : ℕ) (μ : Measure ℝ) :
    Measure (Fin k → J × ℝ) :=
  Measure.pi (fun _ : Fin k => (Measure.count : Measure J).prod μ)

private theorem grid_pi_count {ι X : Type*} [Fintype ι] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Measure.pi (fun _ : ι => (Measure.count : Measure X)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

theorem measurePreserving_gridMarkedReference_split (J : Finset ℝ) (k : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow J ℝ (Fin k))
      (gridMarkedReference J k μ)
      ((Measure.count : Measure (Fin k → J)).prod (Measure.pi (fun _ : Fin k => μ))) := by
  simpa only [gridMarkedReference, grid_pi_count] using
    measurePreserving_arrowProdEquivProdArrow J ℝ (Fin k)
      (fun _ => (Measure.count : Measure J)) (fun _ => μ)

theorem lintegral_gridMarkedReference_eq_sum_marks (J : Finset ℝ) (k : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] (H : (Fin k → J × ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ u, H u ∂gridMarkedReference J k μ) =
      ∑ γ : Fin k → J, ∫⁻ z, H (levelVectorInsertion γ z) ∂Measure.pi (fun _ : Fin k => μ) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow J ℝ (Fin k)
  have hE := measurePreserving_gridMarkedReference_split J k μ
  calc
    _ = ∫⁻ p : (Fin k → J) × (Fin k → ℝ), H (E.symm p)
        ∂(Measure.count.prod (Measure.pi (fun _ : Fin k => μ))) :=
      ((hE.symm E).lintegral_comp_emb E.symm.measurableEmbedding H).symm
    _ = ∫⁻ γ : Fin k → J, ∫⁻ z, H (E.symm (γ, z))
        ∂Measure.pi (fun _ : Fin k => μ) ∂Measure.count :=
      lintegral_prod _ (hH.comp E.symm.measurable).aemeasurable
    _ = _ := by rw [lintegral_count, tsum_fintype]; rfl

/-- The existing marked-density bridge for arbitrary sigma-finite scalar
reference, including Lebesgue measure restricted to a spatial interval. -/
theorem map_levelVectorInsertion_withDensity_grid {J : Finset ℝ} {k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ]
    (γ : Fin k → J) (f : (Fin k → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ((Measure.pi (fun _ : Fin k => μ)).withDensity f).map (levelVectorInsertion γ) =
      (gridMarkedReference J k μ).withDensity (markedLevelDensity γ f) := by
  ext S hS
  rw [Measure.map_apply (measurable_levelVectorInsertion γ) hS,
    withDensity_apply _ (hS.preimage (measurable_levelVectorInsertion γ)),withDensity_apply _ hS,
    ← lintegral_indicator hS,
    lintegral_gridMarkedReference_eq_sum_marks J k μ _
      ((measurable_markedLevelDensity γ f hf).indicator hS)]
  have hterm (t : Fin k → J) :
      (∫⁻ z, S.indicator (markedLevelDensity γ f) (levelVectorInsertion t z)
        ∂Measure.pi (fun _ : Fin k => μ)) =
      if t = γ then ∫⁻ z in levelVectorInsertion γ ⁻¹' S, f z
        ∂Measure.pi (fun _ : Fin k => μ) else 0 := by
    by_cases ht : t = γ
    · subst t
      rw [ite_eq_left rfl]
      rw [← lintegral_indicator (hS.preimage (measurable_levelVectorInsertion γ))]
      apply lintegral_congr
      intro z
      change (if levelVectorInsertion γ z ∈ S then (if γ=γ then f z else 0) else 0) =
        (if levelVectorInsertion γ z ∈ S then f z else 0)
      simp only [ite_true]
    · simp only [Set.indicator,markedLevelDensity,levelVectorInsertion,ht,ite_false]
      simp only [ite_self,lintegral_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The literal expected factorial measure of an arbitrary fixed-width grid
law is the sum of its actual marked slot-projection laws. -/
theorem expectedFactorialMeasure_finiteGrid_eq_sum (J : Finset ℝ) {n : ℕ}
    (P : Measure (J → Fin n → ℝ)) (k : ℕ) :
    expectedFactorialMeasure (P.map (finiteGridConfigurationPath J)) J k =
      ∑ e : Fin k ↪ J × Fin n, P.map (fun y i => ((e i).1, y (e i).1 (e i).2)) := by
  ext A hA
  rw [expectedFactorialMeasure_apply _ _ _ hA,
    lintegral_map (measurable_factorialCount J k hA) (measurable_finiteGridConfigurationPath J n)]
  simp_rw [factorialCount_finiteGrid_eq_sum]
  have he (e : Fin k ↪ J × Fin n) :
      Measurable (fun y : J → Fin n → ℝ => fun i => ((e i).1, y (e i).1 (e i).2)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_const.prodMk ((measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1))
  rw [lintegral_finsetSum _ (fun e _ => measurable_const.ite (hA.preimage (he e)) measurable_const),
    Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (he e) hA, ← lintegral_indicator_one (hA.preimage (he e))]
  rfl

/-- A marked slot's contribution, with its exact complement factorial. -/
def gridSlotCorrelationDensity (J : Finset ℝ) (n : ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (e : Fin k ↪ J × Fin n) :
    (Fin k → J × ℝ) → ℝ≥0∞ :=
  markedLevelDensity (fun i => (e i).1) (fun z =>
    gridSlotMarginalCoefficient J n (fun i => (e i).1) *
      D (levelVectorInsertion (fun i => (e i).1) z))

theorem measurable_gridSlotCorrelationDensity (J : Finset ℝ) (n : ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (hD : Measurable D) (e : Fin k ↪ J × Fin n) :
    Measurable (gridSlotCorrelationDensity J n D e) :=
  measurable_markedLevelDensity _ _ (measurable_const.mul
    (hD.comp (measurable_levelVectorInsertion _)))

/-- Summing all distinct-slot choices cancels every complement factorial,
leaving exactly the common marked density. Overflowing mark vectors are zero. -/
theorem sum_gridSlotCorrelationDensity (J : Finset ℝ) (n : ℕ) {k : ℕ}
    (D : (Fin k → J × ℝ) → ℝ≥0∞)
    (hoverflow : ∀ u, (∃ a, n < gridMarkCount (fun i => (u i).1) a) → D u = 0)
    (u : Fin k → J × ℝ) :
    (∑ e : Fin k ↪ J × Fin n, gridSlotCorrelationDensity J n D e u) = D u := by
  let γ : Fin k → J := fun i => (u i).1
  have hterm (e : Fin k ↪ J × Fin n) :
      gridSlotCorrelationDensity J n D e u =
        if (fun i => (e i).1) = γ then gridSlotMarginalCoefficient J n γ * D u else 0 := by
    unfold gridSlotCorrelationDensity markedLevelDensity
    by_cases he : (fun i => (e i).1) = γ
    · have hu : levelVectorInsertion γ (fun i => (u i).2) = u := by
        funext i
        exact Prod.eta (u i)
      simp only [show (fun i => (u i).1) = (fun i => (e i).1) from he.symm,
        ite_true, he, hu]
    · simp only [show ¬(fun i => (u i).1) = (fun i => (e i).1) from Ne.symm he,
        ite_false, he]
  simp_rw [hterm]
  have hsum : (∑ e : Fin k ↪ J × Fin n,
      if (fun i => (e i).1) = γ then gridSlotMarginalCoefficient J n γ * D u else 0) =
      (Fintype.card (GridSlotsWithMarks J n γ) : ℝ≥0∞) *
        (gridSlotMarginalCoefficient J n γ * D u) := by
    rw [← Finset.sum_filter]
    simp [GridSlotsWithMarks, ← Fintype.card_subtype, nsmul_eq_mul]
  rw [hsum]
  by_cases hγ : ∀ a, gridMarkCount γ a ≤ n
  · rw [← mul_assoc, card_gridSlotsWithMarks_mul_coefficient J n γ hγ, one_mul]
  · have hz : D u = 0 := hoverflow u (by simpa only [not_forall, not_le] using hγ)
    rw [hz, mul_zero, mul_zero]

/-- Assembly from actual spatial slot marginal laws. This is a theorem about
the unchanged upstream expected factorial measure, rather than a substitute
factorial carrier or a reweighted reference measure. -/
theorem expectedFactorialMeasure_finiteGrid_eq_withDensity (J : Finset ℝ) {n k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (P : Measure (J → Fin n → ℝ))
    (D : (Fin k → J × ℝ) → ℝ≥0∞) (hD : Measurable D)
    (hoverflow : ∀ u, (∃ a, n < gridMarkCount (fun i => (u i).1) a) → D u = 0)
    (hslot : ∀ e : Fin k ↪ J × Fin n,
      P.map (fun y i => y (e i).1 (e i).2) =
        (Measure.pi (fun _ : Fin k => μ)).withDensity (fun z =>
          gridSlotMarginalCoefficient J n (fun i => (e i).1) *
            D (levelVectorInsertion (fun i => (e i).1) z))) :
    expectedFactorialMeasure (P.map (finiteGridConfigurationPath J)) J k =
      (gridMarkedReference J k μ).withDensity D := by
  rw [expectedFactorialMeasure_finiteGrid_eq_sum]
  have hterm (e : Fin k ↪ J × Fin n) :
      P.map (fun y i => ((e i).1, y (e i).1 (e i).2)) =
        (gridMarkedReference J k μ).withDensity (gridSlotCorrelationDensity J n D e) := by
    have hf : Measurable (fun z : Fin k → ℝ =>
        gridSlotMarginalCoefficient J n (fun i => (e i).1) *
          D (levelVectorInsertion (fun i => (e i).1) z)) :=
      measurable_const.mul (hD.comp (measurable_levelVectorInsertion _))
    rw [gridSlotCorrelationDensity, ← map_levelVectorInsertion_withDensity_grid μ _ _ hf, ← hslot e]
    have he : Measurable (fun y : J → Fin n → ℝ => fun i => y (e i).1 (e i).2) :=
      measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)
    rw [Measure.map_map (measurable_levelVectorInsertion _) he]
    rfl
  simp_rw [hterm]
  ext S hS
  rw [Measure.finsetSum_apply, withDensity_apply _ hS]
  simp_rw [withDensity_apply _ hS]
  rw [← lintegral_finsetSum _ (fun e _ => measurable_gridSlotCorrelationDensity J n D hD e)]
  exact lintegral_congr (sum_gridSlotCorrelationDensity J n D hoverflow)

@[simp] theorem gridMarkedReference_volume (J : Finset ℝ) (k : ℕ) :
    gridMarkedReference J k volume = spaceTimeReference J k := rfl

end MatrixBMDrift.AppendixB
