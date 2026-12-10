module

public import InfiniteDyson.TsaiDampedFiniteDysonRadius

/-! Logarithmic collision control for linearly damped finite Dyson.
The damping contributes exactly minus ell times the number of pairs to
the separated log-Vandermonde generator. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.GeneralContinuousVectorIto
namespace InfiniteDyson

def tsaiDampedLogGenerator (n : ℕ) (β ell δ : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∑ i, vectorPartial (jacobiSmoothLogVandermonde n δ) i z * tsaiDampedCutoffDrift β ell δ z i) +
    (1/2 : ℝ) * ∑ i, vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z

theorem tsaiDampedLogGradient_euler (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j, i ≠ j → δ ≤ |z i-z j|) :
    (∑ i, z i * vectorPartial (jacobiSmoothLogVandermonde n δ) i z) =
      (n : ℝ)*((n : ℝ)-1)/2 := by
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have hg := hgap i j hij
    rw [he, sub_self, abs_zero] at hg
    linarith
  have hg (i : Fin n) : vectorPartial (jacobiSmoothLogVandermonde n δ) i z =
      ∑ j ∈ Finset.univ.erase i, (z i-z j)⁻¹ := by
    simpa only [one_div] using (jacobiSmoothLogVandermonde_source_jets n δ hδ z hgap i).1
  have he (i : Fin n) : (∑ j ∈ Finset.univ.erase i, (z i-z j)⁻¹) = ∑ j, (z i-z j)⁻¹ :=
    Finset.sum_erase _ (a := i) (f := fun j => (z i-z j)⁻¹) (by simp)
  simp_rw [hg, he, Finset.mul_sum]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sum_weighted_reciprocal_eq_card Finset.univ z (fun _ _ _ _ h => hinj h)

theorem tsaiDampedLogGenerator_eq (n : ℕ) (β ell δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hgap : ∀ i j, i ≠ j → δ ≤ |z i-z j|) :
    tsaiDampedLogGenerator n β ell δ z =
      dysonLogGenerator n β δ z - ell*((n : ℝ)*((n : ℝ)-1)/2) := by
  have he : (∑ i, vectorPartial (jacobiSmoothLogVandermonde n δ) i z * (ell*z i)) =
      ell * ∑ i, z i * vectorPartial (jacobiSmoothLogVandermonde n δ) i z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [tsaiDampedLogGenerator, tsaiDampedCutoffDrift, mul_sub, Finset.sum_sub_distrib]
  rw [he, tsaiDampedLogGradient_euler n δ hδ z hgap]
  change _ = (_+_)-_
  ring

theorem tsaiDampedLogGenerator_lower (n : ℕ) (β ell δ : ℝ) (hβ : 1 ≤ β)
    (hell : 0 ≤ ell) (hδ : 0 < δ) (z : Fin n → ℝ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |z i-z j|) :
    -(ell*(n : ℝ)^2) ≤ tsaiDampedLogGenerator n β ell δ z := by
  rw [tsaiDampedLogGenerator_eq n β ell δ hδ z hgap]
  have h := dysonLogGenerator_nonneg n β δ hβ hδ z hgap
  have hp : (n : ℝ)*((n : ℝ)-1)/2 ≤ (n : ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := mul_le_mul_of_nonneg_left hp hell
  linarith

theorem exists_tsaiDampedCutoff_log_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hδ : 0 < δ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) :
    ∃ M : Time → Ω → ℝ, Martingale M F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (M 0 =ᵐ[P] 0) ∧
      ∀ᵐ ω ∂P, ∀ T,
        jacobiSmoothLogVandermonde I.card δ (X T ω) -
          jacobiSmoothLogVandermonde I.card δ (X 0 ω) = M T ω +
            ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedLogGenerator I.card β ell δ (X r.toNNReal ω) := by
  classical
  let e := I.equivFin
  let a := fun t ω i => tsaiDampedCutoffDrift β ell δ (X t ω) i
  let K := fun (_t : Time) (_ω : Ω) (_i : Fin I.card) => (1 : ℝ)
  let f := jacobiSmoothLogVandermonde I.card δ
  have hf : ContDiff ℝ 2 f := jacobiSmoothLogVandermonde_contDiff I.card δ hδ
  have ha (i : Fin I.card) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => a r.toNNReal ω i) volume s t := by
    filter_upwards [hXc] with ω hc
    intro s t
    exact (((tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKa (i : Fin I.card) : StronglyAdapted F (fun t ω => K t ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : Fin I.card) : ∀ᵐ ω ∂P, Continuous (fun t => K t ω i) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i : Fin I.card) : ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => by norm_num [K]
  have hXI (i : Fin I.card) (S : Time) : ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
      (fun ω => X S ω i - X 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) =ᵐ[P]
        itoTerminalIsometry (hB.1 (e.symm i)).1.toIsPreBrownianReal F
          (hB.stronglyAdapted (e.symm i)) (hB.increment_indep_past (e.symm i)) H := by
    obtain ⟨H, hH, hI⟩ := exists_brownian_terminal_one (hB.1 (e.symm i)).1.toIsPreBrownianReal F
      (hB.stronglyAdapted (e.symm i)) (hB.increment_indep_past (e.symm i)) S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hXe, hI] with ω he hi
    rw [← hi, ← intervalIntegral.integral_of_le S.coe_nonneg, he S i, he 0 i]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    dsimp only [a, e]
    ring
  obtain ⟨C₁, hC₁⟩ := jacobiSmoothLogVandermonde_gradient_bounded I.card δ hδ
  obtain ⟨C₂, hC₂⟩ := jacobiSmoothLogVandermonde_hessian_bounded I.card δ hδ
  obtain ⟨J, hJ, hpath⟩ := vector_ito_C2_bounded_continuous
    (fun i => B (e.symm i)) (fun i => (hB.1 (e.symm i)).1) F
    (fun i => hB.stronglyAdapted (e.symm i)) (fun i => hB.increment_indep_past (e.symm i))
    (fun i j hij s t _ => hB.increments_indep
      (fun he => hij (e.symm.injective (Subtype.ext he))) s t)
    (fun i j _ s t hst => hB.pair_increment_indep_past (e.symm i) (e.symm j) s t hst)
    X a K hXa hXc ha hKa hKc (fun _ => 1) hKb hXI f hf C₁ C₂
    (Eventually.of_forall fun _ t i => hC₁ (X t _) i)
    (Eventually.of_forall fun _ t i j => hC₂ (X t _) i j)
  let M := fun t ω => ∑ i, J i t ω
  have hMm : Martingale M F P := martingale_finset_sum F J Finset.univ (fun i _ => (hJ i).2.1)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (hJ i).2.2.1] with ω hc
    exact continuous_finsetSum _ fun i _ => hc i
  have hM2 (t : Time) : MemLp (M t) 2 P :=
    memLp_finsetSum _ fun i _ => (hJ i).2.2.2.1 t
  have hM0 : M 0 =ᵐ[P] 0 := by
    filter_upwards [hpath] with ω hp
    have hh := hp 0
    change (∑ i, J i 0 ω) = 0
    simpa only [sub_self, NNReal.coe_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, Finset.sum_const_zero, mul_zero, add_zero] using hh.symm
  refine ⟨M, hMm, hMc, hM2, hM0, ?_⟩
  filter_upwards [hpath, hXc] with ω hp hc
  intro T
  let D := fun i (r : ℝ) => vectorPartial f i (X r.toNNReal ω) * a r.toNNReal ω i
  let Q := fun i (r : ℝ) => vectorSecondPartial f i i (X r.toNNReal ω)
  have hD (i : Fin I.card) : IntegrableOn (D i) (Ioc (0 : ℝ) (T : ℝ)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((((vectorPartial_continuous f hf i).comp hc).mul
        ((tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous.comp hc)).comp
          continuous_real_toNNReal).intervalIntegrable 0 T)
  have hQ (i : Fin I.card) : IntegrableOn (Q i) (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((vectorSecondPartial_continuous f hf i i).comp hc).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hDs : IntegrableOn (fun r => ∑ i, D i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ fun i _ => hD i
  have hQs : IntegrableOn (fun r => ∑ i, Q i r) (Ioc (0 : ℝ) (T : ℝ)) :=
    integrable_finsetSum _ fun i _ => hQ i
  have hreg : (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), D i r) +
      (1 / 2 : ℝ) * (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), Q i r) =
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedLogGenerator I.card β ell δ (X r.toNNReal ω) := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    change _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), (∑ i, D i r) + (1 / 2 : ℝ) * ∑ i, Q i r
    rw [integral_add hDs (hQs.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => hD i), integral_finsetSum _ (fun i _ => hQ i)]
  have hh := hp T
  simp only [K, one_pow, mul_one] at hh
  change f (X T ω) - f (X 0 ω) = M T ω + _ + _ at hh
  change f (X T ω) - f (X 0 ω) = M T ω + _
  linarith only [hh, hreg]



theorem continuous_tsaiDampedLogGenerator (n : ℕ) (β ell δ : ℝ) (hδ : 0 < δ) :
    Continuous (tsaiDampedLogGenerator n β ell δ) := by
  let f := jacobiSmoothLogVandermonde n δ
  have hf : ContDiff ℝ 2 f := jacobiSmoothLogVandermonde_contDiff n δ hδ
  exact (continuous_finsetSum _ (fun i _ =>
    (vectorPartial_continuous f hf i).mul (tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous)).add
      ((continuous_finsetSum _ (fun i _ => vectorSecondPartial_continuous f hf i i)).const_mul (1/2 : ℝ))

end InfiniteDyson
