module

public import InfiniteDyson.DenseWegnerGUECentered
public import InfiniteDyson.DenseWegnerModelCorrespondenceFinal

/-! The fixed-vector APSSS bound uses normalized GUE with diagonal
variance 1/n. The source first-coordinate calculation is performed with
unscaled noise. This file checks the inverse scaling and law transport. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory CauchyMoments Matrix
open scoped ENNReal NNReal Matrix

namespace InfiniteDyson

/-- The centered variance-one first-coordinate input of the source's
Schur calculation. The threshold has no matrix-size factor at this scale. -/
def DenseWegnerCenteredFirstTail : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (A : HermitianMatrix (n + 1)) (r : ℝ), 1 ≤ r →
    denseWegnerCenteredEntryLaw (n + 1) {H | r ≤
      denseWegnerIntrinsicProbeNorm A (EuclideanSpace.single 0 1) H} ≤ ENNReal.ofReal (C / r)

private theorem denseWegner_inv_pos_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {s : ℝ} (hs : 0 < s) :
    (((s : ℂ) • A)⁻¹) = ((s⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsC,
      one_smul, A.mul_nonsing_inv hA]
  · have hScale : ¬ IsUnit ((s : ℂ) • A).det := by
      intro h
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h
      exact hA (isUnit_iff_ne_zero.mpr h.2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hScale, Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem denseWegner_inverse_action_norm_pos_smul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (g : EuclideanSpace ℂ (Fin n))
    {s : ℝ} (hs : 0 < s) :
    ‖((((s : ℂ) • A)⁻¹).toEuclideanLin) g‖ =
      ‖(A⁻¹).toEuclideanLin g‖ / s := by
  rw [denseWegner_inv_pos_smul A hs, map_smul, LinearMap.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
  exact (div_eq_inv_mul _ _).symm

private theorem denseGUELaw_vector_tail_of_centered_first
    {C : ℝ} (hFirst : ∀ (n : ℕ) (A : HermitianMatrix (n + 1)) (r : ℝ), 1 ≤ r →
      denseWegnerCenteredEntryLaw (n + 1) {H | r ≤
        denseWegnerIntrinsicProbeNorm A (EuclideanSpace.single 0 1) H} ≤ ENNReal.ofReal (C / r))
    (n : ℕ) (A : HermitianMatrix n) (g : EuclideanSpace ℂ (Fin n)) (hg : g ≠ 0)
    (r : ℝ) (hr : 1 ≤ r) :
    denseGUELaw n {V | r * Real.sqrt (n : ℝ) * ‖g‖ ≤
      ‖((((A : Matrix (Fin n) (Fin n) ℂ) + V)⁻¹).toEuclideanLin) g‖} ≤ ENNReal.ofReal (C / r) := by
  cases n with
  | zero => exact (hg (Subsingleton.elim _ _)).elim
  | succ n =>
    let s := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    let F := denseWegnerGUEIntrinsicPhysical (0 : Fin (n + 1) → ℝ) 1
    let T : Set (HermitianMatrix (n + 1)) :=
      {H | r * ‖g‖ ≤ denseWegnerIntrinsicProbeNorm (s • A) g H}
    have hT : MeasurableSet T := measurableSet_le measurable_const
      (measurable_denseWegnerIntrinsicProbeNorm _ _)
    have hPush : (denseWegnerCenteredEntryLaw (n + 1)) T ≤ ENNReal.ofReal (C / r) :=
      denseWegner_fixed_vector_tail_of_first_coordinate _ (denseWegner_centered_entryLaw_conjugate _)
        r _ (fun B => hFirst n B r hr) (s • A) g hg
    rw [← denseWegner_centered_entryLaw_eq_map,
      Measure.map_apply (measurable_denseWegnerGUEIntrinsicPhysical _ _) hT] at hPush
    let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      {V | r * s * ‖g‖ ≤ ‖((((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V)⁻¹).toEuclideanLin) g‖}
    have hPull : S =ᵐ[denseGUELaw (n + 1)] F ⁻¹' T := by
      filter_upwards [denseWegner_centered_intrinsicPhysical_ae_coe (n + 1)] with V hV
      change (r * s * ‖g‖ ≤ ‖((((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V)⁻¹).toEuclideanLin) g‖) =
        (r * ‖g‖ ≤ denseWegnerIntrinsicProbeNorm (s • A) g (F V))
      apply propext
      unfold denseWegnerIntrinsicProbeNorm
      change _ ↔ r * ‖g‖ ≤
        ‖(((((s : ℂ) • (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) +
          (F V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))⁻¹).toEuclideanLin) g‖
      rw [hV, ← smul_add, denseWegner_inverse_action_norm_pos_smul _ g hs]
      rw [le_div_iff₀ hs, mul_right_comm r s ‖g‖]
    change denseGUELaw (n + 1) S ≤ _
    exact (measure_congr hPull).le.trans hPush

private theorem denseWegnerGUEModel_tail_of_centered_first
    {C : ℝ} (hFirst : ∀ (n : ℕ) (A : HermitianMatrix (n + 1)) (r : ℝ), 1 ≤ r →
      denseWegnerCenteredEntryLaw (n + 1) {H | r ≤
        denseWegnerIntrinsicProbeNorm A (EuclideanSpace.single 0 1) H} ≤ ENNReal.ofReal (C / r))
    (n : ℕ) (y : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (g : EuclideanSpace ℂ (Fin n)) (hg : g ≠ 0) (r : ℝ) (hr : 1 ≤ r) :
    denseGUELaw n {V | r * Real.sqrt (n : ℝ) * ‖g‖ ≤
      ‖((denseWegnerNormalizedShift n t E (denseWegnerGUEPhysical y t) V)⁻¹).toEuclideanLin g‖}
      ≤ ENNReal.ofReal (C / r) := by
  cases n with
  | zero => exact (hg (Subsingleton.elim _ _)).elim
  | succ n =>
    let s := Real.sqrt (((n + 1 : ℕ) : ℝ) * t)
    let D : HermitianMatrix (n + 1) :=
      s⁻¹ • hermitianDiagonal y - (E / s) • hermitianDiagonal (fun _ => 1)
    have hOne : ((hermitianDiagonal (fun _ : Fin (n + 1) => 1) : HermitianMatrix (n + 1)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hermitianDiagonal, Matrix.one_apply, hij]
    have hNorm (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
        denseWegnerNormalizedShift (n + 1) t E (denseWegnerGUEPhysical y t) V =
          (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V := by
      rw [denseWegnerGUEPhysical_normalizedShift (Nat.succ_pos n) y ht]
      change _ = (s⁻¹ : ℝ) • Matrix.diagonal (fun i => (y i : ℂ)) -
        (E / s) • (hermitianDiagonal (fun _ : Fin (n + 1) => 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V
      rw [hOne]
      change (s : ℂ)⁻¹ • Matrix.diagonal (fun i => (y i : ℂ)) + V -
        ((E / s : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        ((s⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i => (y i : ℂ)) -
          ((E / s : ℝ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) + V
      rw [Complex.ofReal_inv]
      abel
    simp_rw [hNorm]
    exact denseGUELaw_vector_tail_of_centered_first hFirst (n + 1) D g hg r hr

/-- The unscaled first-coordinate estimate implies the exact uniform
fixed-vector premise for the actual finite Dyson models. -/
theorem denseWegnerUniformVectorTail_of_centered_first (hFirst : DenseWegnerCenteredFirstTail) :
    DenseWegnerUniformVectorTail denseWegnerGUEModels := by
  obtain ⟨C, hC, hFirst⟩ := hFirst
  refine ⟨C, hC, ?_⟩
  intro ξ P hs hf t ht E
  dsimp only
  intro g hg r hr
  let e := denseWegnerStrictEncoding ξ hs hf
  exact denseWegnerGUEModel_tail_of_centered_first hFirst e.size e.point.val ht E g hg r hr

end InfiniteDyson
