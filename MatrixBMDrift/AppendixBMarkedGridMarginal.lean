module

public import MatrixBMDrift.AppendixBMarkedMarginal
public import MatrixBMDrift.AppendixBGridFactorial

/-! Literal slot marginals of the symmetric curried grid law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators ENNReal Classical

namespace MatrixBMDrift.AppendixB

/-- A fixed enumeration of all grid slots. -/
def gridSlotEnumeration (J : Finset ℝ) (n : ℕ) :
    Fin (Fintype.card (J × Fin n)) ≃ J × Fin n := (Fintype.equivFin _).symm

/-- Flattening curried grid coordinates according to the literal slot enumeration. -/
def gridFlattenEquiv (J : Finset ℝ) (n : ℕ) :
    (J → Fin n → ℝ) ≃ᵐ (Fin (Fintype.card (J × Fin n)) → ℝ) where
  toFun y i := y (gridSlotEnumeration J n i).1 (gridSlotEnumeration J n i).2
  invFun x a j := x ((gridSlotEnumeration J n).symm (a,j))
  left_inv y := by funext a j; simp
  right_inv x := by funext i; simp
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (gridSlotEnumeration J n i).2).comp
      (measurable_pi_apply (gridSlotEnumeration J n i).1)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro a
    exact measurable_pi_iff.mpr (fun j => measurable_pi_apply ((gridSlotEnumeration J n).symm (a,j)))

/-- Flattening preserves every scalar factor of the full product reference. -/
theorem measurePreserving_gridFlattenEquiv (J : Finset ℝ) (n : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (gridFlattenEquiv J n) (gridProductReference J n μ)
      (Measure.pi (fun _ : Fin (Fintype.card (J × Fin n)) => μ)) := by
  refine ⟨(gridFlattenEquiv J n).measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (gridFlattenEquiv J n).measurable (MeasurableSet.univ_pi hs)]
  have he : (gridFlattenEquiv J n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun a => Set.univ.pi (fun j => s ((gridSlotEnumeration J n).symm (a,j)))) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, gridFlattenEquiv]
    constructor
    · intro h a j
      simpa using h ((gridSlotEnumeration J n).symm (a,j))
    · intro h i
      have hh := h (gridSlotEnumeration J n i).1 (gridSlotEnumeration J n i).2
      change y (gridSlotEnumeration J n i).1 (gridSlotEnumeration J n i).2 ∈
        s ((gridSlotEnumeration J n).symm (gridSlotEnumeration J n i)) at hh
      rw [(gridSlotEnumeration J n).symm_apply_apply i] at hh
      exact hh
  rw [he, gridProductReference, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun a j => μ (s ((gridSlotEnumeration J n).symm (a,j))))]
  exact (gridSlotEnumeration J n).symm.prod_comp (fun i => μ (s i))

/-- The enumerated grid has exactly `n` slots at every mark. -/
theorem markCount_gridSlotEnumeration (J : Finset ℝ) (n : ℕ) (a : J) :
    markCount (fun i => (gridSlotEnumeration J n i).1) a = n := by
  rw [markCount_eq_card_subtype]
  let e : {i : Fin (Fintype.card (J × Fin n)) // (gridSlotEnumeration J n i).1 = a} ≃ Fin n :=
    { toFun i := (gridSlotEnumeration J n i.val).2
      invFun j := ⟨(gridSlotEnumeration J n).symm (a,j), by simp⟩
      left_inv i := by
        apply Subtype.ext
        apply (gridSlotEnumeration J n).injective
        simp only [Equiv.apply_symm_apply]
        exact Prod.ext i.property.symm rfl
      right_inv j := by simp }
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

/-- Determinants on the full grid are exactly their enumerated marked determinants. -/
theorem gridDeterminant_flatten {J : Finset ℝ} {n : ℕ}
    (K : J → ℝ → J → ℝ → ℝ) (F : (J → Fin n → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : J × Fin n => K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (x : Fin (Fintype.card (J × Fin n)) → ℝ) :
    F ((gridFlattenEquiv J n).symm x) =
      timeMarkedDeterminant K (fun i => (gridSlotEnumeration J n i).1) x := by
  rw [hF]
  symm
  have h := Matrix.det_submatrix_equiv_self (gridSlotEnumeration J n)
    (Matrix.of fun a b : J × Fin n =>
      K a.1 (((gridFlattenEquiv J n).symm x) a.1 a.2)
        b.1 (((gridFlattenEquiv J n).symm x) b.1 b.2))
  change (Matrix.of fun i j => K (gridSlotEnumeration J n i).1 (x i)
    (gridSlotEnumeration J n j).1 (x j)).det = _
  have hm : (Matrix.of fun i j => K (gridSlotEnumeration J n i).1 (x i)
      (gridSlotEnumeration J n j).1 (x j)) =
      (Matrix.of fun a b : J × Fin n =>
        K a.1 (((gridFlattenEquiv J n).symm x) a.1 a.2)
          b.1 (((gridFlattenEquiv J n).symm x) b.1 b.2)).submatrix
        (gridSlotEnumeration J n) (gridSlotEnumeration J n) := by
    ext i j
    simp [gridFlattenEquiv]
  rw [hm]
  exact h

/-- Conversion of the real factorial potential to the exact grid coefficient. -/
theorem ofReal_gridMarginalCoefficient (J : Finset ℝ) (n : ℕ) {k : ℕ} (γ : Fin k → J) :
    ENNReal.ofReal ((1 / (n.factorial : ℝ)^J.card) * markDeficitFactorial n γ) =
      gridSlotMarginalCoefficient J n γ := by
  have hp : (0 : ℝ) < (n.factorial : ℝ)^J.card := by positivity
  rw [one_div, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hp]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  congr 1
  rw [markDeficitFactorial, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  simp only [ENNReal.ofReal_natCast, gridMarkCount,
    markCount_eq_card_subtype]

/-- Every labelled slot projection of the actual symmetric grid law has the
exact complement-factorial density.  Its raw determinant is integrable and
nonnegative almost everywhere, inherited from the full law. -/
theorem gridSymmetricLaw_slot_marginal (J : Finset ℝ) {n k : ℕ}
    (μ : Measure ℝ) [SigmaFinite μ] (K : J → ℝ → J → ℝ → ℝ)
    (hrec : MarkedScalarRecursion μ K n) (F : (J → Fin n → ℝ) → ℝ)
    (hF : ∀ y, F y = (Matrix.of fun a b : J × Fin n => K a.1 (y a.1 a.2) b.1 (y b.1 b.2)).det)
    (hi : Integrable F (gridProductReference J n μ))
    (hn : ∀ᵐ y ∂gridProductReference J n μ, 0 ≤ F y)
    (slot : Fin k ↪ J × Fin n) :
    (gridSymmetricLaw J μ F).map (fun y i => y (slot i).1 (slot i).2) =
      (Measure.pi (fun _ : Fin k => μ)).withDensity
        (fun x => gridSlotMarginalCoefficient J n (fun i => (slot i).1) *
          ENNReal.ofReal (timeMarkedDeterminant K (fun i => (slot i).1) x)) ∧
    Integrable (timeMarkedDeterminant K (fun i => (slot i).1))
      (Measure.pi (fun _ : Fin k => μ)) ∧
    (∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      0 ≤ timeMarkedDeterminant K (fun i => (slot i).1) x) := by
  let q := gridSlotEnumeration J n
  let e := gridFlattenEquiv J n
  let Γ : Fin (Fintype.card (J × Fin n)) → J := fun i => (q i).1
  let γ : Fin k → J := fun i => (slot i).1
  let c : ℝ := 1 / (n.factorial : ℝ)^J.card
  have hc : 0 < c := by dsimp [c]; positivity
  have he := measurePreserving_gridFlattenEquiv J n μ
  have hflat (x : Fin (Fintype.card (J × Fin n)) → ℝ) :
      F (e.symm x) = timeMarkedDeterminant K Γ x := gridDeterminant_flatten K F hF x
  have hip := he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hi.const_mul c)
  change Integrable (fun x => c * F (e.symm x)) _ at hip
  simp_rw [hflat] at hip
  have hnp : ∀ᵐ x ∂Measure.pi (fun _ : Fin (Fintype.card (J × Fin n)) => μ),
      0 ≤ c * timeMarkedDeterminant K Γ x := by
    have hh := he.symm.quasiMeasurePreserving.ae hn
    change ∀ᵐ x ∂Measure.pi (fun _ : Fin (Fintype.card (J × Fin n)) => μ), 0 ≤ F (e.symm x) at hh
    filter_upwards [hh] with x hx
    rw [hflat] at hx
    exact mul_nonneg hc.le hx
  let slot' : Fin k ↪ Fin (Fintype.card (J × Fin n)) := slot.trans q.symm.toEmbedding
  have hmarks (i : Fin k) : Γ (slot' i) = γ i := by simp [Γ, γ, slot']
  have hm := map_timeMarkedDensity_full_embedding μ K hrec Γ γ slot' hmarks c
    (markCount_gridSlotEnumeration J n) hip hnp
  have hd : 0 < c * markDeficitFactorial n γ := mul_pos hc (markDeficitFactorial_pos n γ)
  have hmap : (gridSymmetricLaw J μ F).map e =
      (Measure.pi (fun _ : Fin (Fintype.card (J × Fin n)) => μ)).withDensity
        (fun x => ENNReal.ofReal (c * timeMarkedDeterminant K Γ x)) := by
    have hden : (fun y => ENNReal.ofReal (F y / (n.factorial : ℝ)^J.card)) =
        (fun y => ENNReal.ofReal (c * F y)) := by
      funext y
      congr 1
      dsimp [c]
      ring
    rw [gridSymmetricLaw, hden,
      map_withDensity_measurableEquiv_ae e he _
        (hi.const_mul c).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp_rw [hflat]
  have hselection : (fun y : J → Fin n → ℝ => fun i => y (slot i).1 (slot i).2) =
      (fun x => x ∘ slot') ∘ e := by
    funext y i
    simp [e, gridFlattenEquiv, slot', q]
  refine ⟨?_, ?_, ?_⟩
  · have hproj : Measurable (fun x : Fin (Fintype.card (J × Fin n)) → ℝ => x ∘ slot') :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply (slot' i))
    rw [hselection, ← Measure.map_map hproj e.measurable, hmap, hm.1]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul hd.le, ofReal_gridMarginalCoefficient]
  · have hh := hm.2.1.const_mul (c * markDeficitFactorial n γ)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd), one_mul] using hh
  · filter_upwards [hm.2.2] with x hx
    exact nonneg_of_mul_nonneg_right hx hd

end MatrixBMDrift.AppendixB
