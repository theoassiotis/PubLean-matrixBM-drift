module

public import MatrixBMDrift.UnitaryPolynomialRepresentationSemisimple

/-! Exact torus-weight projections and finite weight decomposition of
unitary-invariant tensor summands. These are actual coordinate projections,
not a highest-weight or Schur-character hypothesis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix Polynomial WithLp
open scoped BigOperators InnerProductSpace

namespace MatrixBMDrift.UnitaryPolynomialRepresentation

/-- Every coefficient of a subspace-valued polynomial curve belongs to
the same subspace. Values on the unit circle already suffice. -/
theorem polynomial_curve_coefficient_mem_of_unit_circle
    {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (S : Submodule ℂ E) (c : ι → E) (e : ι → ℕ)
    (h : ∀ z : ℂ, Complex.normSq z = 1 → ∑ i, z^(e i) • c i ∈ S) (n : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => e i = n), c i ∈ S := by
  classical
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S)]
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro l hl
  let p : Polynomial ℂ := ∑ i, Polynomial.C (l (c i)) * Polynomial.X^(e i)
  have heval (z : ℂ) : p.eval z = l (∑ i, z^(e i) • c i) := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hp : p = 0 := polynomial_eq_zero_of_unit_circle p (fun z hz => by
    rw [heval]
    exact (Submodule.mem_dualAnnihilator (W := S) l).mp hl _ (h z hz))
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff n) hp
  simpa [p, map_sum, Finset.sum_filter, Polynomial.coeff_C_mul_X_pow, eq_comm, apply_ite] using hc

/-- Projection onto the eigenspace for a single torus coordinate. -/
def coordinateWeightProjection {d r : ℕ} (j : Fin d) (n : ℕ)
    (v : (Fin r → Fin d) → ℂ) : (Fin r → Fin d) → ℂ :=
  fun w => if wordCount j w = n then v w else 0

theorem coordinateWeightProjection_eq_sum {d r : ℕ} (j : Fin d) (n : ℕ)
    (v : (Fin r → Fin d) → ℂ) :
    coordinateWeightProjection j n v =
      ∑ w ∈ Finset.univ.filter (fun w : Fin r → Fin d => wordCount j w = n),
        Pi.single w (v w) := by
  classical
  ext w
  simp [coordinateWeightProjection, Pi.single_apply]

/-- Each coordinate-weight projection preserves every actual
unitary-invariant tensor subspace. -/
theorem coordinateWeightProjection_mem {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S)
    (j : Fin d) (n : ℕ) (v : (Fin r → Fin d) → ℂ) (hv : v ∈ S) :
    coordinateWeightProjection j n v ∈ S := by
  rw [coordinateWeightProjection_eq_sum]
  apply polynomial_curve_coefficient_mem_of_unit_circle S
    (fun w => Pi.single w (v w)) (wordCount j) _ n
  intro z hz
  rw [← tensorPowerMatrix_coordinateScale_curve]
  exact hS ⟨coordinateScale j z, coordinateScale_mem_unitary j z hz⟩ v hv

/-- The complete nonnegative torus weight of a tensor word. -/
def wordWeight {d r : ℕ} (w : Fin r → Fin d) : Fin d → ℕ := fun j => wordCount j w

/-- Actual weights appearing in the finite tensor-word basis. -/
def tensorWeights (d r : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (wordWeight (d := d) (r := r))

/-- Projection onto the complete torus-weight space. -/
def tensorWeightProjection {d r : ℕ} (α : Fin d → ℕ)
    (v : (Fin r → Fin d) → ℂ) : (Fin r → Fin d) → ℂ :=
  fun w => if wordWeight w = α then v w else 0

/-- All tensor weights have exactly the original homogeneous degree. -/
theorem wordWeight_sum {d r : ℕ} (w : Fin r → Fin d) :
    ∑ j : Fin d, wordWeight w j = r := by
  classical
  simp only [wordWeight, wordCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem tensorWeights_sum {d r : ℕ} {α : Fin d → ℕ} (hα : α ∈ tensorWeights d r) :
    ∑ j : Fin d, α j = r := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hα
  exact wordWeight_sum w

/-- The full weight projection preserves each unitary-invariant summand. -/
theorem tensorWeightProjection_mem {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S)
    (α : Fin d → ℕ) (v : (Fin r → Fin d) → ℂ) (hv : v ∈ S) :
    tensorWeightProjection α v ∈ S := by
  classical
  have hs : ∀ s : Finset (Fin d),
      (fun w : Fin r → Fin d => if ∀ j ∈ s, wordCount j w = α j then v w else 0) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | @insert j s hj ih =>
      have he : (fun w : Fin r → Fin d =>
          if ∀ i ∈ insert j s, wordCount i w = α i then v w else 0) =
          coordinateWeightProjection j (α j)
            (fun w => if ∀ i ∈ s, wordCount i w = α i then v w else 0) := by
        funext w
        simp only [Finset.forall_mem_insert, coordinateWeightProjection]
        by_cases h1 : wordCount j w = α j <;>
          by_cases h2 : ∀ i ∈ s, wordCount i w = α i <;> simp [h1,h2]
      rw [he]
      exact coordinateWeightProjection_mem S hS j (α j) _ ih
  change (fun w : Fin r → Fin d =>
    if (fun j => wordCount j w) = α then v w else 0) ∈ S
  simpa only [funext_iff, Finset.mem_univ, forall_const] using hs Finset.univ

/-- Every vector is the finite sum of its actual torus-weight projections. -/
theorem sum_tensorWeightProjection {d r : ℕ} (v : (Fin r → Fin d) → ℂ) :
    ∑ α ∈ tensorWeights d r, tensorWeightProjection α v = v := by
  classical
  ext w
  have hw : wordWeight w ∈ tensorWeights d r := Finset.mem_image.mpr
    ⟨w, Finset.mem_univ w, rfl⟩
  simp [tensorWeightProjection, hw]

/-- Distinct weight projections are orthogonal in the actual Euclidean
tensor inner product. -/
theorem tensorWeightProjection_orthogonal {d r : ℕ} (α β : Fin d → ℕ) (hαβ : α ≠ β)
    (v w : (Fin r → Fin d) → ℂ) :
    inner ℂ (toLp 2 (tensorWeightProjection α v))
      (toLp 2 (tensorWeightProjection β w)) = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : wordWeight q = α
  · have hqb : wordWeight q ≠ β := fun h => hαβ (hq.symm.trans h)
    simp [tensorWeightProjection, hqb]
  · simp [tensorWeightProjection, hq]

/-- The diagonal character of one word is exactly its nonnegative-weight monomial. -/
theorem word_diagonal_product_eq_weight {d r : ℕ} (w : Fin r → Fin d) (z : Fin d → ℂ) :
    (∏ a : Fin r, z (w a)) = ∏ j : Fin d, z j^(wordWeight w j) := by
  simpa only [Finset.prod_const, wordWeight, wordCount] using
    (Finset.prod_fiberwise' (Finset.univ : Finset (Fin r)) w z).symm

/-- A full weight projection is an actual simultaneous eigenvector
projection for every diagonal matrix, with its exact weight monomial. -/
theorem tensorWeightProjection_diagonal_action {d r : ℕ} (α : Fin d → ℕ)
    (z : Fin d → ℂ) (v : (Fin r → Fin d) → ℂ) :
    tensorPowerMatrix r (Matrix.diagonal z) *ᵥ tensorWeightProjection α v =
      (∏ j : Fin d, z j^(α j)) • tensorWeightProjection α v := by
  classical
  rw [tensorPowerMatrix_diagonal]
  ext w
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, tensorWeightProjection]
  by_cases hw : wordWeight w = α
  · simp only [hw, ↓reduceIte]
    rw [word_diagonal_product_eq_weight, hw]
  · simp only [hw, ↓reduceIte, mul_zero]

@[simp] theorem tensorWeightProjection_idempotent {d r : ℕ} (α : Fin d → ℕ)
    (v : (Fin r → Fin d) → ℂ) :
    tensorWeightProjection α (tensorWeightProjection α v) = tensorWeightProjection α v := by
  classical
  ext w
  by_cases hw : wordWeight w = α <;> simp [tensorWeightProjection, hw]

/-- Every nonzero vector in an invariant summand has a nonzero pure-weight
component in that same summand. The component's weight has total degree `r`. -/
theorem exists_nonzero_tensor_weight_component {d r : ℕ}
    (S : Submodule ℂ ((Fin r → Fin d) → ℂ))
    (hS : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, ∀ v ∈ S,
      tensorPowerMatrix r U.val *ᵥ v ∈ S)
    (v : (Fin r → Fin d) → ℂ) (hv : v ∈ S) (hv0 : v ≠ 0) :
    ∃ α ∈ tensorWeights d r,
      tensorWeightProjection α v ∈ S ∧ tensorWeightProjection α v ≠ 0 ∧
        (∑ j : Fin d, α j = r) := by
  classical
  have hn : ∃ α ∈ tensorWeights d r, tensorWeightProjection α v ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ∑ α ∈ tensorWeights d r, tensorWeightProjection α v = 0 :=
      Finset.sum_eq_zero h
    rw [sum_tensorWeightProjection] at hz
    exact hv0 hz
  obtain ⟨α, hα, hnonzero⟩ := hn
  exact ⟨α, hα, tensorWeightProjection_mem S hS α v hv, hnonzero, tensorWeights_sum hα⟩

end MatrixBMDrift.UnitaryPolynomialRepresentation
