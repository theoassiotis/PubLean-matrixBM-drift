module

public import InfiniteDyson.FiniteStrongDysonExistence

/-! Globally Lipschitz cutoff construction for the finite linearly
confined Dyson equation. The existing cutoff and native Picard theorem
are reused on the supplied Brownian filtration. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
namespace InfiniteDyson

/-- The actual cutoff interaction plus linear confining drift. -/
def tsaiDampedCutoffDrift {ι : Type*} [Fintype ι] (β ell δ : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  dysonCutoffDrift β δ z i - ell * z i

theorem tsaiDampedCutoffDrift_coordinate_lipschitz {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (hδ : 0 < δ) (i : ι) :
    LipschitzWith (Real.toNNReal (3*|β| *(Fintype.card ι : ℝ)/δ^2) + ‖ell‖₊)
      (fun z : ι → ℝ => tsaiDampedCutoffDrift β ell δ z i) := by
  have hl : LipschitzWith ‖ell‖₊ (fun z : ι → ℝ => ell * z i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y i) (abs_nonneg ell)
  exact (dysonCutoffDrift_coordinate_lipschitz β δ hδ i).sub hl

theorem tsaiDampedCutoffDrift_vector_lipschitz {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (3*|β| *(Fintype.card ι : ℝ)/δ^2) + ‖ell‖₊)
      (tsaiDampedCutoffDrift (ι := ι) β ell δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  exact fun i => (tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).dist_le_mul x y

theorem tsaiDampedCutoff_picard_coefficients (n : ℕ) (β ell δ : ℝ) (hδ : 0 < δ) :
    ∃ Lb Lσ Cb Cσ : ℝ≥0,
      (∀ i : Fin n, LipschitzWith Lb (fun z : Fin n → ℝ => tsaiDampedCutoffDrift β ell δ z i)) ∧
      (∀ i j : Fin n, LipschitzWith Lσ (fun z : Fin n → ℝ => dysonUnitDiffusion z i j)) ∧
      (∀ (z : Fin n → ℝ) i, ‖tsaiDampedCutoffDrift β ell δ z i‖ ≤ (Cb : ℝ)*(1+‖z‖)) ∧
      (∀ (z : Fin n → ℝ) i j, ‖dysonUnitDiffusion z i j‖ ≤ (Cσ : ℝ)*(1+‖z‖)) := by
  obtain ⟨Lb,Lσ,Cb,Cσ,_,hσL,hb,hσ⟩ := dysonCutoff_picard_coefficients n β δ hδ
  refine ⟨Real.toNNReal (3*|β| *(n : ℝ)/δ^2)+‖ell‖₊,Lσ,Cb+‖ell‖₊,Cσ,?_,hσL,?_,hσ⟩
  · intro i
    simpa only [Fintype.card_fin] using tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i
  · intro z i
    have hn := norm_le_pi_norm z i
    have hh := hb z i
    have htri := norm_sub_le (dysonCutoffDrift β δ z i) (ell*z i)
    simp only [norm_mul] at htri
    change ‖dysonCutoffDrift β δ z i - ell*z i‖ ≤ _
    simp only [NNReal.coe_add, coe_nnnorm]
    nlinarith [mul_le_mul_of_nonneg_left hn (norm_nonneg ell), norm_nonneg ell]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem exists_tsaiDampedCutoff_fin (n : ℕ) (β ell δ : ℝ) (hδ : 0 < δ)
    (B : Fin n → Time → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (F : Filtration Time mΩ) (hBa : ∀ i, StronglyAdapted F (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (F s) P)
    (x : Fin n → ℝ) :
    ∃ X : Time → Ω → Fin n → ℝ,
      StronglyAdapted F X ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ i, ∀ s t : ℝ,
        IntervalIntegrable (fun r => tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
        ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) := by
  classical
  obtain ⟨Lb, Lσ, Cb, Cσ, hbL, hσL, hb, hσ⟩ := tsaiDampedCutoff_picard_coefficients n β ell δ hδ
  obtain ⟨X, hXa, hXc, J, hX2, hX0, hcap, _hJ, hXeq⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde n n B hB F hBa hind
      (tsaiDampedCutoffDrift β ell δ) dysonUnitDiffusion Lb Lσ Cb Cσ hbL hσL hb hσ
      (fun _ => x) stronglyMeasurable_const (memLp_const x)
  have hconst (i j : Fin n) := continuousLocalIto_of_constant (hB j) F (hBa j) (hind j)
    (fun t ω => dysonUnitDiffusion (X t ω) i j)
    (fun t => (hσL i j).continuous.comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ h => (hσL i j).continuous.comp h)
    (if i = j then 1 else 0) (fun _ _ => rfl)
  refine ⟨X, hXa, hXc, hX2, hcap, ?_, ?_⟩
  · filter_upwards [hXc] with ω hc
    intro i s t
    exact (((hbL i).continuous.comp hc).comp continuous_real_toNNReal).intervalIntegrable s t
  · filter_upwards [hXeq, hX0, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hconst i)),
      ae_all_iff.mpr (fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero)]
      with ω he hz hi hzero
    intro T i
    have h := he T i
    have hs : (∑ j, continuousLocalIto (hB j) F (hBa j) (hind j)
        (fun t ω => dysonUnitDiffusion (X t ω) i j)
        (fun t => (hσL i j).continuous.comp_stronglyMeasurable (hXa t))
        (hXc.mono fun _ h => (hσL i j).continuous.comp h) T ω) = B i T ω := by
      simp_rw [hi]
      simp [hzero]
    rw [hs, congrFun hz i, ← intervalIntegral.integral_of_le T.coe_nonneg] at h
    linarith



theorem tsaiDampedCutoffDrift_eq_reciprocal_sum {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (hδ : 0 < δ) (z : ι → ℝ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i-z j|) (i : ι) :
    tsaiDampedCutoffDrift β ell δ z i = β/2 * ∑ j, (z i-z j)⁻¹ - ell*z i := by
  rw [tsaiDampedCutoffDrift, dysonCutoffDrift_eq_reciprocal_sum β δ hδ z hgap]

theorem tsaiDampedCutoffDrift_eq_finiteDrift (I : Finset ℤ) (β ell δ : ℝ) (hδ : 0 < δ)
    (x : ℤ → ℝ) (hgap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ |x i-x j|) (i : I) :
    tsaiDampedCutoffDrift β ell δ (fun j : I => x j) i = β/2 * finiteDrift I x i - ell*x i := by
  rw [tsaiDampedCutoffDrift, dysonCutoffDrift_eq_finiteDrift I β δ hδ x hgap]

theorem tsaiDampedCutoffDrift_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (β ell δ : ℝ) (z : κ → ℝ) (i : ι) :
    tsaiDampedCutoffDrift β ell δ (fun j => z (e j)) i = tsaiDampedCutoffDrift β ell δ z (e i) := by
  rw [tsaiDampedCutoffDrift,tsaiDampedCutoffDrift,dysonCutoffDrift_equiv e β δ z i]

end InfiniteDyson
