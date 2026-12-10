module

public import MatrixBMDrift.AppendixBMarkedMarginal
public import MatrixBMDrift.AppendixBVirtualKernelProduct

/-! Actual signed marginals on grids with a different number of slots at every mark. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- Scalar reference on a finite grid with mark-dependent row widths. -/
def variableGridProductReference {τ : Type*} [Fintype τ] (capacity : τ → ℕ)
    (μ : Measure ℝ) : Measure ((a : τ) → Fin (capacity a) → ℝ) :=
  Measure.pi (fun a => Measure.pi (fun _ : Fin (capacity a) => μ))

/-- The product of the factorials of the literal row widths. -/
def variableGridNormalization {τ : Type*} [Fintype τ] (capacity : τ → ℕ) : ℝ :=
  ∏ a, (capacity a).factorial

/-- Symmetric law, with exactly one row factorial for every mark. -/
def variableGridSymmetricLaw {τ : Type*} [Fintype τ] (capacity : τ → ℕ)
    (μ : Measure ℝ) (F : ((a : τ) → Fin (capacity a) → ℝ) → ℝ) :
    Measure ((a : τ) → Fin (capacity a) → ℝ) :=
  (variableGridProductReference capacity μ).withDensity
    (fun y => ENNReal.ofReal (F y / variableGridNormalization capacity))

/-- Exact complement-factorial coefficient of one literal slot projection. -/
def variableGridSlotMarginalCoefficient {τ : Type*} [Fintype τ] [DecidableEq τ]
    (capacity : τ → ℕ) {k : ℕ} (γ : Fin k → τ) : ℝ≥0∞ :=
  (∏ a, ((capacity a - markCount γ a).factorial : ℝ≥0∞)) /
    ∏ a, ((capacity a).factorial : ℝ≥0∞)

def variableGridSlotEnumeration {τ : Type*} [Fintype τ] (capacity : τ → ℕ) :
    Fin (Fintype.card (Σ a, Fin (capacity a))) ≃ (Σ a, Fin (capacity a)) :=
  (Fintype.equivFin _).symm

/-- Flattening a varying-width grid retains every literal scalar coordinate. -/
def variableGridFlattenEquiv {τ : Type*} [Fintype τ] (capacity : τ → ℕ) :
    ((a : τ) → Fin (capacity a) → ℝ) ≃ᵐ
      (Fin (Fintype.card (Σ a, Fin (capacity a))) → ℝ) where
  toFun y i := y (variableGridSlotEnumeration capacity i).1 (variableGridSlotEnumeration capacity i).2
  invFun x a j := x ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩)
  left_inv y := by
    funext a j
    change (fun p : (Σ a, Fin (capacity a)) => y p.1 p.2)
      ((variableGridSlotEnumeration capacity) ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩)) = _
    rw [(variableGridSlotEnumeration capacity).apply_symm_apply ⟨a,j⟩]
  right_inv x := by funext i; simp
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (variableGridSlotEnumeration capacity i).2).comp
      (measurable_pi_apply (variableGridSlotEnumeration capacity i).1)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro a
    exact measurable_pi_iff.mpr (fun j =>
      measurable_pi_apply ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩))

theorem measurePreserving_variableGridFlattenEquiv {τ : Type*} [Fintype τ]
    (capacity : τ → ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (variableGridFlattenEquiv capacity) (variableGridProductReference capacity μ)
      (Measure.pi (fun _ : Fin (Fintype.card (Σ a, Fin (capacity a))) => μ)) := by
  refine ⟨(variableGridFlattenEquiv capacity).measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (variableGridFlattenEquiv capacity).measurable (MeasurableSet.univ_pi hs)]
  have he : (variableGridFlattenEquiv capacity) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun a => Set.univ.pi (fun j =>
        s ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩))) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, variableGridFlattenEquiv]
    constructor
    · intro h a j
      have hh := h ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩)
      change (fun p : (Σ a, Fin (capacity a)) => y p.1 p.2)
        ((variableGridSlotEnumeration capacity) ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩)) ∈ _ at hh
      rw [(variableGridSlotEnumeration capacity).apply_symm_apply ⟨a,j⟩] at hh
      exact hh
    · intro h i
      have hh := h (variableGridSlotEnumeration capacity i).1 (variableGridSlotEnumeration capacity i).2
      change y (variableGridSlotEnumeration capacity i).1 (variableGridSlotEnumeration capacity i).2 ∈
        s ((variableGridSlotEnumeration capacity).symm (variableGridSlotEnumeration capacity i)) at hh
      rw [(variableGridSlotEnumeration capacity).symm_apply_apply i] at hh
      exact hh
  rw [he, variableGridProductReference, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_sigma' (fun a j => μ (s ((variableGridSlotEnumeration capacity).symm ⟨a,j⟩)))]
  exact (variableGridSlotEnumeration capacity).symm.prod_comp (fun i => μ (s i))

theorem markCount_variableGridSlotEnumeration {τ : Type*} [Fintype τ] [DecidableEq τ]
    (capacity : τ → ℕ) (a : τ) :
    markCount (fun i => (variableGridSlotEnumeration capacity i).1) a = capacity a := by
  rw [markCount_eq_card_subtype]
  let e₁ := Equiv.subtypeEquiv (variableGridSlotEnumeration capacity)
    (p := fun i => (variableGridSlotEnumeration capacity i).1 = a)
    (q := fun p => p.1 = a) (fun _ => Iff.rfl)
  let e₂ : {p : (Σ b, Fin (capacity b)) // p.1 = a} ≃ Fin (capacity a) :=
    { toFun p := by rcases p with ⟨⟨b,j⟩,h⟩; cases h; exact j
      invFun j := ⟨⟨a,j⟩, rfl⟩
      left_inv := by rintro ⟨⟨b,j⟩,h⟩; cases h; rfl
      right_inv := by intro j; rfl }
  exact (Fintype.card_congr (e₁.trans e₂)).trans (Fintype.card_fin _)

theorem variableGridDeterminant_flatten {τ : Type*} [Fintype τ] [DecidableEq τ] (capacity : τ → ℕ)
    (K : τ → ℝ → τ → ℝ → ℝ) (F : ((a : τ) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (x : Fin (Fintype.card (Σ a, Fin (capacity a))) → ℝ) :
    F ((variableGridFlattenEquiv capacity).symm x) =
      timeMarkedDeterminant K (fun i => (variableGridSlotEnumeration capacity i).1) x := by
  rw [hF]
  symm
  have h := Matrix.det_submatrix_equiv_self (variableGridSlotEnumeration capacity)
    (Matrix.of fun a b : (Σ a, Fin (capacity a)) =>
      K a.1 (((variableGridFlattenEquiv capacity).symm x) a.1 a.2)
        b.1 (((variableGridFlattenEquiv capacity).symm x) b.1 b.2))
  change (Matrix.of fun i j => K (variableGridSlotEnumeration capacity i).1 (x i)
    (variableGridSlotEnumeration capacity j).1 (x j)).det = _
  have hm : (Matrix.of fun i j => K (variableGridSlotEnumeration capacity i).1 (x i)
      (variableGridSlotEnumeration capacity j).1 (x j)) =
      (Matrix.of fun a b : (Σ a, Fin (capacity a)) =>
        K a.1 (((variableGridFlattenEquiv capacity).symm x) a.1 a.2)
          b.1 (((variableGridFlattenEquiv capacity).symm x) b.1 b.2)).submatrix
        (variableGridSlotEnumeration capacity) (variableGridSlotEnumeration capacity) := by
    ext i j
    simp [variableGridFlattenEquiv]
  rw [hm]
  exact h

theorem variableGridNormalization_pos {τ : Type*} [Fintype τ] (capacity : τ → ℕ) :
    0 < variableGridNormalization capacity := by
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem ofReal_variableGridMarginalCoefficient {τ : Type*} [Fintype τ] [DecidableEq τ]
    (capacity : τ → ℕ) {k : ℕ} (γ : Fin k → τ) :
    ENNReal.ofReal ((1 / variableGridNormalization capacity) * variableMarkDeficitFactorial capacity γ) =
      variableGridSlotMarginalCoefficient capacity γ := by
  rw [one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos (variableGridNormalization_pos capacity)]
  rw [variableMarkDeficitFactorial, variableGridNormalization,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  simp only [ENNReal.ofReal_natCast, variableGridSlotMarginalCoefficient]

/-- Every varying-width slot projection has the exact density coefficient;
raw lower determinants inherit integrability and almost-everywhere nonnegativity. -/
theorem variableGridSymmetricLaw_slot_marginal {τ : Type*} [Fintype τ] [DecidableEq τ]
    (capacity : τ → ℕ) {k : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (K : τ → ℝ → τ → ℝ → ℝ) (hrec : VariableMarkedScalarRecursion μ K capacity)
    (F : ((a : τ) → Fin (capacity a) → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : (Σ a, Fin (capacity a)) =>
      K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hi : Integrable F (variableGridProductReference capacity μ))
    (hn : ∀ᵐ y ∂variableGridProductReference capacity μ, 0 ≤ F y)
    (slot : Fin k ↪ (Σ a, Fin (capacity a))) :
    (variableGridSymmetricLaw capacity μ F).map (fun y i => y (slot i).1 (slot i).2) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => variableGridSlotMarginalCoefficient capacity (fun i => (slot i).1) *
          ENNReal.ofReal (timeMarkedDeterminant K (fun i => (slot i).1) x)) ∧
    Integrable (timeMarkedDeterminant K (fun i => (slot i).1))
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ timeMarkedDeterminant K (fun i => (slot i).1) x) := by
  let q := variableGridSlotEnumeration capacity
  let e := variableGridFlattenEquiv capacity
  let Γ : Fin (Fintype.card (Σ a, Fin (capacity a))) → τ := fun i => (q i).1
  let γ : Fin k → τ := fun i => (slot i).1
  let c : ℝ := 1 / variableGridNormalization capacity
  have hc : 0 < c := one_div_pos.mpr (variableGridNormalization_pos capacity)
  have he := measurePreserving_variableGridFlattenEquiv capacity μ
  have hflat (x : Fin (Fintype.card (Σ a, Fin (capacity a))) → ℝ) :
      F (e.symm x) = timeMarkedDeterminant K Γ x := by
    simpa only [e, Γ, q] using variableGridDeterminant_flatten capacity K F hF x
  have hip := he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hi.const_mul c)
  change Integrable (fun x => c * F (e.symm x)) _ at hip
  simp_rw [hflat] at hip
  have hnp : ∀ᵐ x ∂Measure.pi (fun _ : Fin (Fintype.card (Σ a, Fin (capacity a))) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x := by
    have hh := he.symm.quasiMeasurePreserving.ae hn
    change ∀ᵐ x ∂Measure.pi (fun _ : Fin (Fintype.card (Σ a, Fin (capacity a))) => μ),
      0 ≤ F (e.symm x) at hh
    filter_upwards [hh] with x hx
    rw [hflat] at hx
    exact mul_nonneg hc.le hx
  let slot' : Fin k ↪ Fin (Fintype.card (Σ a, Fin (capacity a))) := slot.trans q.symm.toEmbedding
  have hmarks (i : Fin k) : Γ (slot' i) = γ i := by simp [Γ, γ, slot']
  have hm := map_variableTimeMarkedDensity_full_embedding μ K hrec Γ γ slot' hmarks c
    (markCount_variableGridSlotEnumeration capacity) hip hnp
  have hd : 0 < c * variableMarkDeficitFactorial capacity γ :=
    mul_pos hc (variableMarkDeficitFactorial_pos capacity γ)
  have hmap : (variableGridSymmetricLaw capacity μ F).map e =
      (Measure.pi (fun _ : Fin (Fintype.card (Σ a, Fin (capacity a))) => μ)).withDensity
        (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x)) := by
    have hden : (fun y => ENNReal.ofReal (F y / variableGridNormalization capacity)) =
        (fun y => ENNReal.ofReal (c * F y)) := by
      funext y
      congr 1
      dsimp [c]
      ring
    rw [variableGridSymmetricLaw, hden,
      map_withDensity_measurableEquiv_ae e he _
        (hi.const_mul c).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp_rw [hflat]
  have hselection : (fun y : (a : τ) → Fin (capacity a) → ℝ => fun i => y (slot i).1 (slot i).2) =
      (fun x => x ∘ slot') ∘ e := by
    funext y i
    change (fun p : (Σ a, Fin (capacity a)) => y p.1 p.2) (slot i) =
      (fun p : (Σ a, Fin (capacity a)) => y p.1 p.2) (q (q.symm (slot i)))
    rw [q.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hproj : Measurable (fun x : Fin (Fintype.card (Σ a, Fin (capacity a))) → ℝ => x ∘ slot') :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply (slot' i))
    rw [hselection, ← Measure.map_map hproj e.measurable, hmap, hm.1]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul hd.le, ofReal_variableGridMarginalCoefficient]
  · have hh := hm.2.1.const_mul (c * variableMarkDeficitFactorial capacity γ)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd), one_mul] using hh
  · filter_upwards [hm.2.2] with x hx
    exact nonneg_of_mul_nonneg_right hx hd

/-- Variable-birth biorthogonal systems supply the exact scalar recursion,
with one active-source count at each integration mark. -/
theorem variableMarkedScalarRecursion_of_virtualKernelProductLaws
    {τ : Type*} [LinearOrder τ] {r : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (birth : Fin r → τ) (B F : τ → Fin r → ℝ → ℝ)
    (P : τ → τ → ℝ → ℝ → ℝ) (H : VirtualKernelProductLaws μ birth B F P) :
    VariableMarkedScalarRecursion μ (fun s u t v => virtualExtendedKernel B F P s t u v)
      (fun a => (Finset.univ.filter (fun i => birth i ≤ a)).card) := by
  exact variableMarkedScalarRecursion_of_product_on μ _ Set.univ (by simp)
    (fun a => H.trace a) (fun s u _ t v _ a => H.product s a t u v)

end MatrixBMDrift.AppendixB
