module

public import InfiniteDyson.DenseWegnerResolventGaussian

/-! Gaussian pair rotation and conditional directional detection for the
quadratic specialization of Kane's rotation argument (arXiv:1104.1209, Lemma 9). -/
@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfiniteDyson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rotate the two components of a pair, with the second component recording
the direction of increasing angle. -/
def denseGaussianRotatePair (c s : ℝ) (z : E × E) : E × E :=
  (c • z.1 + s • z.2, -s • z.1 + c • z.2)

private theorem denseGaussianRotatePair_inverse (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (z : E × E) :
    denseGaussianRotatePair c (-s) (denseGaussianRotatePair c s z) = z := by
  rcases z with ⟨x, y⟩
  simp only [denseGaussianRotatePair, Prod.mk.injEq]
  constructor
  · calc
      _ = (c ^ 2 + s ^ 2) • x := by module
      _ = x := by rw [h, one_smul]
  · calc
      _ = (c ^ 2 + s ^ 2) • y := by module
      _ = y := by rw [h, one_smul]

private def denseGaussianRotateIsometry (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun z := WithLp.toLp 2 (denseGaussianRotatePair c s z.ofLp)
  invFun z := WithLp.toLp 2 (denseGaussianRotatePair c (-s) z.ofLp)
  left_inv z := by simp [denseGaussianRotatePair_inverse c s h]
  right_inv z := by
    simpa using congrArg (WithLp.toLp 2)
      (denseGaussianRotatePair_inverse c (-s) (by simpa using h) z.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, denseGaussianRotatePair, Prod.fst_add,
      Prod.snd_add, smul_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> abel
  map_smul' a x := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, denseGaussianRotatePair,
      Prod.smul_fst, Prod.smul_snd, smul_add, Prod.smul_mk, Prod.mk.injEq, RingHom.id_apply]
    constructor <;> module
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • z.ofLp.1 + s • z.ofLp.2‖ ^ 2 +
      ‖-s • z.ofLp.1 + c • z.ofLp.2‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination (inner ℝ z.ofLp.1 z.ofLp.1 + inner ℝ z.ofLp.2 z.ofLp.2) * h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean direct sum Gaussian has independent standard components. -/
private theorem denseGaussian_ofLp_prod :
    (stdGaussian (WithLp 2 (E × E))).map WithLp.ofLp =
      (stdGaussian E).prod (stdGaussian E) := by
  have hm : Measurable (@WithLp.ofLp 2 (E × E)) := (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  have ht : Measurable (@WithLp.toLp 2 (E × E)) := (MeasurableEquiv.toLp 2 (E × E)).measurable
  rw [← charFun_eq_prod_iff]
  intro t
  rw [Measure.map_map ht hm]
  simp only [Function.comp_def, WithLp.toLp_ofLp, Measure.map_id', charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hreal : ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 t
  have h := congrArg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at h
  linear_combination -h / 2

/-- Orthogonal mixing preserves the joint law of two independent standard
Gaussians. -/
theorem denseGaussian_rotatePair (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (denseGaussianRotatePair c s : E × E → E × E)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  have hm : Measurable (denseGaussianRotatePair c s : E × E → E × E) := by
    unfold denseGaussianRotatePair
    fun_prop
  refine ⟨hm, ?_⟩
  rw [← denseGaussian_ofLp_prod]
  have hp : Measurable (@WithLp.ofLp 2 (E × E)) := (MeasurableEquiv.toLp 2 (E × E)).symm.measurable
  let rot := denseGaussianRotateIsometry (E := E) c s h
  have hrot := stdGaussian_map rot
  rw [Measure.map_map hm hp]
  change Measure.map (WithLp.ofLp ∘ rot) (stdGaussian (WithLp 2 (E × E))) = _
  rw [← Measure.map_map hp rot.continuous.measurable, hrot]

private theorem denseGaussian_probe_vector {u : E} (hu : u ≠ 0) :
    ENNReal.ofReal denseGaussianProbeProbability ≤
      stdGaussian E {g | ‖u‖ ≤ |inner ℝ u g|} := by
  let e := ‖u‖⁻¹ • u
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn : ‖e‖ = 1 := by
    simp [e, norm_smul, hp.ne']
  have hGauss := stdGaussian_map_unit_inner (E := E) hn
  have hTail : stdGaussian E {g | Real.sqrt 2 < inner ℝ e g} =
      gaussianReal 0 1 (Ioi (Real.sqrt 2)) := by
    rw [← hGauss, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  rw [show ENNReal.ofReal denseGaussianProbeProbability = gaussianReal 0 1 (Ioi (Real.sqrt 2))
    from ENNReal.ofReal_toReal (measure_ne_top _ _), ← hTail]
  apply measure_mono
  intro g hg
  change Real.sqrt 2 < inner ℝ e g at hg
  have hsqrt : 1 ≤ Real.sqrt 2 := by norm_num
  have hg' : 1 ≤ ‖u‖⁻¹ * inner ℝ u g :=
    hsqrt.trans (by simpa [e, real_inner_smul_left] using hg.le)
  have hi : ‖u‖ ≤ inner ℝ u g := by
    have h := (le_inv_mul_iff₀ hp).mp hg'
    simpa using h
  exact hi.trans (le_abs_self _)

/-- A fixed positive fraction of any measurable set on which the direction
is nonzero survives when the independent Gaussian probe must detect it at norm scale. -/
theorem denseGaussian_probe_cone {u : E → E} (hu : Measurable u)
    {A : Set E} (hA : MeasurableSet A) (hne : ∀ x ∈ A, u x ≠ 0) :
    ENNReal.ofReal denseGaussianProbeProbability * stdGaussian E A ≤
      ((stdGaussian E).prod (stdGaussian E))
        {z | z.1 ∈ A ∧ ‖u z.1‖ ≤ |inner ℝ (u z.1) z.2|} := by
  have hnorm : Measurable (fun z : E × E => ‖u z.1‖) := by fun_prop
  have hinner : Measurable (fun z : E × E => |inner ℝ (u z.1) z.2|) := by fun_prop
  have hM : MeasurableSet {z : E × E | z.1 ∈ A ∧ ‖u z.1‖ ≤ |inner ℝ (u z.1) z.2|} := by
    exact (measurable_fst hA).inter (measurableSet_le hnorm hinner)
  rw [Measure.prod_apply hM, ← lintegral_indicator_const hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    refine (denseGaussian_probe_vector (hne x hx)).trans (le_of_eq ?_)
    congr 1
    ext g
    simp [hx]
  · simp [hx]

end InfiniteDyson
end
