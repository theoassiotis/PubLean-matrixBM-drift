module

public import InfiniteDyson.TsaiDampedFiniteDysonGluing

/-! Radial nonexplosion for the finite damped Dyson cutoff. Linear
confinement improves the radial generator; the actual finite-driver
product rule and bounded optional stopping are reused unchanged. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology
open LaguerreGeneral.Internal MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.LocalFiniteDriverItoSums MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousFiniteDriverItoProduct
namespace InfiniteDyson

def tsaiDampedCutoffRadiusGenerator {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (z : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) + ∑ i, 2*z i*tsaiDampedCutoffDrift β ell δ z i

theorem continuous_tsaiDampedCutoffRadiusGenerator {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (hδ : 0 < δ) : Continuous (tsaiDampedCutoffRadiusGenerator (ι := ι) β ell δ) := by
  exact continuous_const.add (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).const_mul 2).mul (tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous))

theorem tsaiDampedCutoffDrift_radius_generator_le {ι : Type*} [Fintype ι]
    (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ) (z : ι → ℝ) :
    tsaiDampedCutoffRadiusGenerator β ell δ z ≤
      (Fintype.card ι : ℝ)+β/2*(Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1) := by
  have he : tsaiDampedCutoffRadiusGenerator β ell δ z =
      dysonCutoffRadiusGenerator β δ z - 2*ell*∑ i, z i^2 := by
    simp only [tsaiDampedCutoffRadiusGenerator, dysonCutoffRadiusGenerator, tsaiDampedCutoffDrift,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  exact (sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))).trans
    (dysonCutoffDrift_radius_generator_bounds β δ hβ hδ z).2

theorem exists_tsaiDampedCutoff_radius_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ (i : I) T, MemLp (horizonIntegrand (fun t ω => X t ω i) T) 2 (volume.prod P))
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) :
    ∃ M : Time → Ω → ℝ,
      Martingale M F P ∧ (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      (M 0 =ᵐ[P] 0) ∧
      (∀ᵐ ω ∂P, ∀ T, dysonRadius (X T ω) - dysonRadius (X 0 ω) =
        (∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffRadiusGenerator β ell δ (X r.toNNReal ω)) + M T ω) := by
  classical
  let Xi := fun (i : I) t ω => X t ω i
  let a := fun (i : I) t ω => tsaiDampedCutoffDrift β ell δ (X t ω) i
  let K := fun (i j : I) (_t : Time) (_ω : Ω) => if i = j then (1 : ℝ) else 0
  have hXi (i : I) : StronglyAdapted F (Xi i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  have hXic (i : I) : ∀ᵐ ω ∂P, Continuous (fun t => Xi i t ω) :=
    hXc.mono fun _ hc => (continuous_apply i).comp hc
  have hKa (i j : I) : StronglyAdapted F (K i j) := fun _ => stronglyMeasurable_const
  have hKc (i j : I) : ∀ᵐ ω ∂P, Continuous (fun t => K i j t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i j : I) : ∀ᵐ ω ∂P, ∀ t, ‖K i j t ω‖ ≤ ((1 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun _ _ => by dsimp [K]; split_ifs <;> norm_num
  have hac (i : I) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r => a i r.toNNReal ω) volume s t := by
    filter_upwards [hXc] with ω hc
    intro s t
    exact (((tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous.comp hc).comp
      continuous_real_toNNReal).intervalIntegrable s t
  have hKI (i j : I) := continuousLocalIto_of_constant (hB.1 j).1 F
    (hB.stronglyAdapted j) (hB.increment_indep_past j) (K i j) (hKa i j) (hKc i j)
    (if i = j then 1 else 0) (fun _ _ => rfl)
  have hXI (i : I) (T : Time) : (fun ω => Xi i T ω - Xi i 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a i r.toNNReal ω) =ᵐ[P] fun ω =>
        ∑ j : I, continuousLocalIto (hB.1 j).1 F (hB.stronglyAdapted j)
          (hB.increment_indep_past j) (K i j) (hKa i j) (hKc i j) T ω := by
    filter_upwards [hXe, ae_all_iff.mpr (hKI i)] with ω he hk
    simp_rw [hk]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change X T ω i - X 0 ω i - _ = _
    rw [← intervalIntegral.integral_of_le T.coe_nonneg, he T i, he 0 i]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero]
    dsimp only [a]
    ring
  let J := fun (i j : I) => weightedLocalIto (hB.1 j).1 F (hB.stronglyAdapted j)
    (hB.increment_indep_past j) (Xi i) (K i j) (hXi i) (hKa i j) (hXic i) (hKc i j)
  have hJm (i j : I) : Martingale (J i j) F P :=
    weightedLocalIto_martingale_of_bounded (hB.1 j).1 F (hB.stronglyAdapted j)
      (hB.increment_indep_past j) (Xi i) (K i j) (hXi i) (hKa i j) (hXic i) (hKc i j)
      1 (hKb i j) (hXH i)
  have hJc (i j : I) : ∀ᵐ ω ∂P, Continuous (fun t => J i j t ω) :=
    (continuousLocalIto_spec (hB.1 j).1 F (hB.stronglyAdapted j)
      (hB.increment_indep_past j) _ _ _).2.1
  have hJ0 (i j : I) : J i j 0 =ᵐ[P] 0 := continuousLocalIto_zero_time
    (hB.1 j).1 F (hB.stronglyAdapted j) (hB.increment_indep_past j) _ _ _
  have hprod (i : I) := continuous_finite_driver_product_ito
    (fun j : I => B j) (fun j => (hB.1 j).1) F
    (fun j => hB.stronglyAdapted j) (fun j => hB.increment_indep_past j)
    (fun j k hjk s t _ => hB.increments_indep (fun he => hjk (Subtype.ext he)) s t)
    (fun j k _ s t hst => hB.pair_increment_indep_past j k s t hst)
    (Xi i) (Xi i) (a i) (a i) (hXi i) (hXi i) (hXic i) (hXic i) (hac i) (hac i)
    (K i) (K i) (hKa i) (hKa i) (hKc i) (hKc i) (hXI i) (hXI i)
  let W := fun t ω => ∑ i : I, ∑ j : I, J i j t ω
  have hWm : Martingale W F P := martingale_finset_sum F _ Finset.univ
    (fun i _ => martingale_finset_sum F _ Finset.univ (fun j _ => hJm i j))
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hJc i)] with ω hc
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j
  have hW0 : W 0 =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hJ0 i)] with ω hzero
    simp only [W, hzero, Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨fun t ω => W t ω + W t ω, hWm.add hWm,
    hWc.mono (fun _ hc => hc.add hc), ?_, ?_⟩
  · filter_upwards [hW0] with ω hzero
    simp only [hzero, Pi.zero_apply, zero_add]
  · filter_upwards [ae_all_iff.mpr hprod, hXc] with ω hp hc
    intro T
    have he := congrArg (fun f : I → ℝ => ∑ i, f i) (funext fun i => hp i T)
    have hgen : (∑ i : I, ∫ r in Ioc (0 : ℝ) (T : ℝ),
        Xi i r.toNNReal ω * a i r.toNNReal ω + Xi i r.toNNReal ω * a i r.toNNReal ω +
          ∑ j : I, K i j r.toNNReal ω * K i j r.toNNReal ω) =
        ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffRadiusGenerator β ell δ (X r.toNNReal ω) := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
      rw [← integral_finsetSum]
      · congr 1
        ext r
        simp only [K, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, tsaiDampedCutoffRadiusGenerator, Fintype.card_coe, Xi, a,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        simp only [two_mul, add_mul, Finset.sum_add_distrib]
        ring
      · intro i _
        have hcont : Continuous (fun r : ℝ =>
            Xi i r.toNNReal ω * a i r.toNNReal ω + Xi i r.toNNReal ω * a i r.toNNReal ω +
              ∑ j : I, K i j r.toNNReal ω * K i j r.toNNReal ω) := by
          have hxc := ((continuous_apply i).comp hc).comp continuous_real_toNNReal
          have hac := ((tsaiDampedCutoffDrift_coordinate_lipschitz β ell δ hδ i).continuous.comp hc).comp
            continuous_real_toNNReal
          exact ((hxc.mul hac).add (hxc.mul hac)).add
            (continuous_finsetSum _ fun j _ => by dsimp only [K]; exact continuous_const)
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
          (hcont.intervalIntegrable 0 T)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
    change (∑ i : I, Xi i T ω * Xi i T ω) - (∑ i : I, Xi i 0 ω * Xi i 0 ω) =
      _ + W T ω + W T ω at he
    rw [hgen] at he
    simpa only [dysonRadius, pow_two, Xi, add_assoc] using he


theorem tsaiDampedCutoff_stopped_radius_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXp : IsStronglyProgressive F X)
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i)
    (τ : Ω → WithTop Time) (hτ : IsStoppingTime F τ)
    (T : Time) (hτT : ∀ ω, τ ω ≤ (T : WithTop Time)) :
    Integrable (fun ω => dysonRadius (X (τ ω).untopA ω)) P ∧
      (∫ ω, dysonRadius (X (τ ω).untopA ω) ∂P) ≤
        (∫ ω, dysonRadius (X 0 ω) ∂P) +
          ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  let C := (I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)
  have hgen (z : I → ℝ) : tsaiDampedCutoffRadiusGenerator β ell δ z ≤ C := by
    simpa only [Fintype.card_coe] using tsaiDampedCutoffDrift_radius_generator_le β ell δ hβ hell hδ z
  have hC : 0 ≤ C := by
    have h := dysonCutoffDrift_radius_generator_bounds β δ hβ hδ (0 : I → ℝ)
    simpa only [Fintype.card_coe] using h.1.trans h.2
  obtain ⟨M, hM, hMc, hM0, he⟩ := exists_tsaiDampedCutoff_radius_martingale hB I β ell δ hδ X hXa hXc
    (horizonIntegrand_eval_memLp_of_vector_moments F X hXa hXc hX2 hcap) x hXe
  obtain ⟨hMi, hMs⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hMc τ hτ T hτT
  have hMmean : (∫ ω, stoppedValue M τ ω ∂P) = 0 := by
    have hm := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    exact hm.trans (martingale_integral_eq_zero_of_initial hM hM0 (T + 1))
  have hR0 : Integrable (fun ω => dysonRadius (X 0 ω)) P :=
    integrable_finsetSum _ fun i _ => ((hX2 0).eval i).integrable_sq
  have hbound : ∀ᵐ ω ∂P, dysonRadius (X (τ ω).untopA ω) ≤
      dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω := by
    filter_upwards [he, hXc] with ω heω hcω
    let t := (τ ω).untopA
    have ht : t ≤ T := WithTop.untopA_le (hτT ω)
    have hgc : Continuous (fun r : ℝ => tsaiDampedCutoffRadiusGenerator β ell δ (X r.toNNReal ω)) :=
      (continuous_tsaiDampedCutoffRadiusGenerator β ell δ hδ).comp (hcω.comp continuous_real_toNNReal)
    have hd : (∫ r in (0 : ℝ)..(t : ℝ), tsaiDampedCutoffRadiusGenerator β ell δ (X r.toNNReal ω)) ≤
        C * (T : ℝ) := by
      calc
        _ ≤ ∫ _r in (0 : ℝ)..(t : ℝ), C :=
          intervalIntegral.integral_mono_on t.coe_nonneg (hgc.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun _ _ => hgen _)
        _ = C * (t : ℝ) := by simp [mul_comm]
        _ ≤ C * (T : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hC
    have hh := heω t
    change dysonRadius (X t ω) ≤ dysonRadius (X 0 ω) + C * (T : ℝ) + M t ω
    linarith
  have hdom : Integrable (fun ω => dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω) P :=
    (hR0.add (integrable_const _)).add hMi
  have hRm : AEStronglyMeasurable (fun ω => dysonRadius (X (τ ω).untopA ω)) P := by
    have hs := (stronglyMeasurable_stoppedValue_of_le hXp hτ hτT).mono (F.le T)
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ => ((continuous_apply i).comp_stronglyMeasurable hs).pow 2).aestronglyMeasurable
  have hRi : Integrable (fun ω => dysonRadius (X (τ ω).untopA ω)) P := by
    apply hdom.mono' hRm
    filter_upwards [hbound] with ω hb
    rw [Real.norm_of_nonneg (show 0 ≤ dysonRadius (X (τ ω).untopA ω) from
      Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact hb
  refine ⟨hRi, ?_⟩
  have hi := integral_mono_ae hRi hdom hbound
  have hsum : (∫ ω, dysonRadius (X 0 ω) + C * (T : ℝ) + stoppedValue M τ ω ∂P) =
      (∫ ω, dysonRadius (X 0 ω) ∂P) + C * (T : ℝ) := by
    calc
      _ = (∫ ω, dysonRadius (X 0 ω) + C * (T : ℝ) ∂P) +
          ∫ ω, stoppedValue M τ ω ∂P := by
        convert! integral_add (hR0.add (integrable_const (C * (T : ℝ)))) hMi using 1
      _ = _ := by
        rw [hMmean, add_zero]
        convert! integral_add hR0 (integrable_const (C * (T : ℝ))) using 1; simp
  exact hi.trans_eq hsum


theorem exists_tsaiDampedCutoff_relative_stopped_radius
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) :
    ∃ V : Time → Ω → I → ℝ,
      StronglyAdapted (relativeFiltration P F) V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = X t ω) ∧
      ∀ (τ : Ω → WithTop Time), IsStoppingTime (relativeFiltration P F) τ →
        ∀ T : Time, (∀ ω, τ ω ≤ (T : WithTop Time)) →
          Integrable (fun ω => dysonRadius (V (τ ω).untopA ω)) P ∧
          (∫ ω, dysonRadius (V (τ ω).untopA ω) ∂P) ≤ dysonRadius x +
            ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  obtain ⟨V, hVa, hVc, hVX⟩ := exists_everywhere_continuous_relative_version hXa hXc
  have hV2 (t : Time) : MemLp (V t) 2 P :=
    (hX2 t).ae_eq (hVX.mono fun _ hv => (hv t).symm)
  have hVcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖V t ω‖ ^ 2 ∂P) ≤ C := by
    intro T
    obtain ⟨C, hC, hb⟩ := hcap T
    refine ⟨C, hC, fun t ht => ?_⟩
    calc
      _ = ∫ ω, ‖X t ω‖ ^ 2 ∂P := integral_congr_ae
        (hVX.mono fun _ hv => congrArg (fun z => ‖z‖ ^ 2) (hv t))
      _ ≤ C := hb t ht
  have hVe : ∀ᵐ ω ∂P, ∀ T i, V T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (V r.toNNReal ω) i := by
    filter_upwards [hXe, hVX] with ω he hv
    intro T i
    simp_rw [hv]
    exact he T i
  have hV0 : (fun ω => V 0 ω) =ᵐ[P] (fun _ => x) := by
    filter_upwards [hVe, ae_all_iff.mpr (fun i : I =>
      (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω he hz
    ext i
    rw [he 0 i, hz i]
    simp
  refine ⟨V, hVa, hVc, hVX, ?_⟩
  intro τ hτ T hτT
  obtain ⟨hi, hb⟩ := tsaiDampedCutoff_stopped_radius_bound hB.on_relativeFiltration I β ell δ hβ hell hδ
    V hVa (Eventually.of_forall hVc) (hVa.isStronglyProgressive_of_continuous hVc)
    hV2 hVcap x hVe τ hτ T hτT
  refine ⟨hi, ?_⟩
  have hinit : (∫ ω, dysonRadius (V 0 ω) ∂P) = dysonRadius x := by
    calc
      _ = ∫ _ : Ω, dysonRadius x ∂P := integral_congr_ae
        (hV0.mono fun _ hz => congrArg dysonRadius hz)
      _ = _ := by simp
  rwa [hinit] at hb


theorem exists_tsaiDampedCutoff_relative_radius_hit_bound
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i) :
    ∃ V : Time → Ω → I → ℝ,
      StronglyAdapted (relativeFiltration P F) V ∧
      (∀ ω, Continuous (fun t => V t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, V t ω = X t ω) ∧
      ∀ (r : ℝ), 0 ≤ r → ∀ T : Time,
        r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} ≤ dysonRadius x +
          ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  obtain ⟨V, hVa, hVc, hVX, hstop⟩ := exists_tsaiDampedCutoff_relative_stopped_radius hB I β ell δ hβ hell hδ
    X hXa hXc hX2 hcap x hXe
  refine ⟨V, hVa, hVc, hVX, ?_⟩
  intro r hr T
  apply continuous_nonneg_hit_probability_of_stopped_bound (relativeFiltration P F)
    (fun t ω => dysonRadius (V t ω))
    (fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      ((continuous_apply i).comp_stronglyMeasurable (hVa t)).pow 2)
    (fun ω => continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hVc ω)).pow 2)
    (fun t ω => Finset.sum_nonneg fun i _ => sq_nonneg _) T _ ?_ r hr
  exact fun τ hτ hτT => hstop τ hτ T hτT


theorem tsaiDampedCutoff_radius_hit_probability_bound_of_ae_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (X : Time → Ω → I → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : I → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i)
    (r : ℝ) (hr : 0 ≤ r) (T : Time) :
    r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ≤ dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  obtain ⟨V, _hVa, _hVc, hVX, hb⟩ := exists_tsaiDampedCutoff_relative_radius_hit_bound hB I β ell δ hβ hell hδ
    X hXa hXc hX2 hcap x hXe
  have he : {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} =ᵐ[P]
      {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} := by
    filter_upwards [hVX] with ω hv
    simp only [hv]
  have hm : P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} =
      P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (V s ω)} :=
    congrArg ENNReal.toReal (measure_congr he)
  rw [hm]
  exact hb r hr T

theorem tsaiDampedCutoff_fin_radius_hit_probability
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (I : Finset ℤ) (β ell δ : ℝ) (hβ : 0 ≤ β) (hell : 0 ≤ ell) (hδ : 0 < δ)
    (X : Time → Ω → Fin I.card → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX2 : ∀ t, MemLp (X t) 2 P)
    (hcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C)
    (x : Fin I.card → ℝ)
    (hXe : ∀ᵐ ω ∂P, ∀ T i, X T ω i = x i + B (I.equivFin.symm i) T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (X r.toNNReal ω) i)
    (r : ℝ) (hr : 0 ≤ r) (T : Time) :
    r * P.real {ω | ∃ s ≤ T, r ≤ dysonRadius (X s ω)} ≤ dysonRadius x +
      ((I.card : ℝ) + β / 2 * (I.card : ℝ) * ((I.card : ℝ) - 1)) * (T : ℝ) := by
  classical
  let e := I.equivFin
  let Y := fun t ω (i : I) => X t ω (e i)
  have hnorm (z : Fin I.card → ℝ) : ‖fun i : I => z (e i)‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (e i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      simpa only [Equiv.apply_symm_apply] using norm_le_pi_norm (fun i : I => z (e i)) (e.symm k)
  have hrad (z : Fin I.card → ℝ) : dysonRadius (fun i : I => z (e i)) = dysonRadius z :=
    e.sum_comp (fun k => z k ^ 2)
  have hYa : StronglyAdapted F Y := fun t =>
    (continuous_pi fun i : I => continuous_apply (e i)).comp_stronglyMeasurable (hXa t)
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hXc.mono fun _ hc =>
    continuous_pi fun i => (continuous_apply (e i)).comp hc
  have hY2 (t : Time) : MemLp (Y t) 2 P := MemLp.of_eval fun i => (hX2 t).eval (e i)
  have hYcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ C := by
    intro T
    obtain ⟨C, hC, hb⟩ := hcap T
    refine ⟨C, hC, fun t ht => ?_⟩
    simpa only [Y, hnorm] using hb t ht
  have hYe : ∀ᵐ ω ∂P, ∀ T (i : I), Y T ω i = x (e i) + B i T ω +
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiDampedCutoffDrift β ell δ (Y r.toNNReal ω) i := by
    filter_upwards [hXe] with ω he
    intro T i
    dsimp only [Y]
    simp_rw [tsaiDampedCutoffDrift_equiv]
    have hh := he T (e i)
    simp only [e, Equiv.symm_apply_apply] at hh
    convert! hh using 1
  have hb := tsaiDampedCutoff_radius_hit_probability_bound_of_ae_continuous hB I β ell δ hβ hell hδ Y hYa hYc
    hY2 hYcap (fun i => x (e i)) hYe r hr T
  simpa only [Y, hrad] using hb


end InfiniteDyson
