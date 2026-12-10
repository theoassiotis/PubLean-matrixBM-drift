module

public import MatrixBMDrift.AppendixBVariableGridMarginal

/-! Exact labelled-slot multiplicities on varying-width finite time grids. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Classical
namespace MatrixBMDrift.AppendixB

/-- Slot embeddings carrying a prescribed vector of time marks. -/
abbrev VariableGridSlotsWithMarks (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (γ : Fin k → J) :=
  {e : Fin k ↪ (Σ a, Fin (capacity a)) // (fun i => (e i).1) = γ}

def variableGridSlotFiberEquiv (J : Finset ℝ) (capacity : J → ℕ) (a : J) :
    {p : (Σ b, Fin (capacity b)) // p.1 = a} ≃ Fin (capacity a) where
  toFun p := by rcases p with ⟨⟨b,j⟩,h⟩; cases h; exact j
  invFun j := ⟨⟨a,j⟩, rfl⟩
  left_inv := by rintro ⟨⟨b,j⟩,h⟩; cases h; rfl
  right_inv := by intro j; rfl

/-- Compatible global embeddings are independent embeddings of the mark fibres. -/
def variableGridSlotsWithMarksEquiv (J : Finset ℝ) (capacity : J → ℕ) {k : ℕ}
    (γ : Fin k → J) :
    VariableGridSlotsWithMarks J capacity γ ≃
      ((a : J) → {i : Fin k // γ i = a} ↪ Fin (capacity a)) where
  toFun e a :=
    ({ toFun := fun i => ⟨e.val i.val, (congrFun e.property i.val).trans i.property⟩
       inj' := by
         intro i j hij
         exact Subtype.ext (e.val.injective (congrArg Subtype.val hij)) } :
      {i : Fin k // γ i = a} ↪ {p : (Σ b, Fin (capacity b)) // p.1 = a}).trans
        (variableGridSlotFiberEquiv J capacity a).toEmbedding
  invFun es :=
    ⟨(Equiv.sigmaFiberEquiv γ).symm.toEmbedding |>.trans
      (Function.Embedding.sigmaMap (Function.Embedding.refl J) es), rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change ((variableGridSlotFiberEquiv J capacity (γ i)).symm
      ((variableGridSlotFiberEquiv J capacity (γ i))
        ⟨e.val i, congrFun e.property i⟩)).val = e.val i
    exact congrArg Subtype.val ((variableGridSlotFiberEquiv J capacity (γ i)).symm_apply_apply _)
  right_inv es := by
    funext a
    apply Function.Embedding.ext
    intro i
    rcases i with ⟨i, hi⟩
    subst a
    rfl

theorem card_variableGridSlotsWithMarks (J : Finset ℝ) (capacity : J → ℕ)
    {k : ℕ} (γ : Fin k → J) :
    Fintype.card (VariableGridSlotsWithMarks J capacity γ) =
      ∏ a : J, (capacity a).descFactorial (markCount γ a) := by
  rw [Fintype.card_congr (variableGridSlotsWithMarksEquiv J capacity γ), Fintype.card_pi]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, markCount_eq_card_subtype]

/-- Compatible-slot multiplicity cancels every complement factorial exactly. -/
theorem card_variableGridSlotsWithMarks_mul_coefficient (J : Finset ℝ)
    (capacity : J → ℕ) {k : ℕ} (γ : Fin k → J)
    (hγ : ∀ a, markCount γ a ≤ capacity a) :
    (Fintype.card (VariableGridSlotsWithMarks J capacity γ) : ℝ≥0∞) *
      variableGridSlotMarginalCoefficient capacity γ = 1 := by
  have hn : (∏ a : J, (capacity a).descFactorial (markCount γ a)) *
      (∏ a : J, (capacity a - markCount γ a).factorial) =
        ∏ a : J, (capacity a).factorial := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    exact (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial (hγ a))
  rw [card_variableGridSlotsWithMarks, variableGridSlotMarginalCoefficient, ← mul_div_assoc]
  have hcast : ((∏ a : J, (capacity a).descFactorial (markCount γ a) : ℕ) : ℝ≥0∞) *
      (∏ a : J, ((capacity a - markCount γ a).factorial : ℝ≥0∞)) =
        ∏ a : J, ((capacity a).factorial : ℝ≥0∞) := by
    exact_mod_cast hn
  have hne : (∏ a : J, ((capacity a).factorial : ℝ≥0∞)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    exact_mod_cast Nat.factorial_ne_zero (capacity a)
  have htop : (∏ a : J, ((capacity a).factorial : ℝ≥0∞)) ≠ ∞ := by
    apply ENNReal.prod_ne_top
    intro a _
    simp
  rw [hcast, ENNReal.div_self hne htop]

/-- An overflowing mark fibre admits no compatible labelled-slot embedding. -/
theorem isEmpty_variableGridSlotsWithMarks_of_overflow (J : Finset ℝ)
    (capacity : J → ℕ) {k : ℕ} (γ : Fin k → J)
    (hoverflow : ∃ a, capacity a < markCount γ a) :
    IsEmpty (VariableGridSlotsWithMarks J capacity γ) := by
  obtain ⟨a,ha⟩ := hoverflow
  refine ⟨fun e => ?_⟩
  have hle := Fintype.card_le_of_injective
    ((variableGridSlotsWithMarksEquiv J capacity γ e) a)
    ((variableGridSlotsWithMarksEquiv J capacity γ e) a).injective
  rw [Fintype.card_fin, ← markCount_eq_card_subtype] at hle
  exact (not_le_of_gt ha) hle

end MatrixBMDrift.AppendixB
