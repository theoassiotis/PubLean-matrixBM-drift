module

public import InfiniteDyson.BesselNormalizedDriver
public import InfiniteDyson.DysonLogBarrier
public import LaguerreEvolution.Internal.ContinuousScalarItoFormula

/-! The stopped scalar logarithmic estimate in Tsai, arXiv:1405.6692v3,
Lemma 3.3 and (3.14), with adjacent Brownian variance two. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation
open scoped NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Particles Ω}

private theorem exists_tsai_gap_log_martingale (hB : BrownianFamily P F B)
    (i : ℤ) (δ : ℝ) (hδ : 0 < δ) (a : ℝ)
    (X D : Time → Ω → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = a + (B (i + 1) t ω - B i t ω) +
      ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω) :
    ∃ M : Time → Ω → ℝ, Martingale M F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ M 0 =ᵐ[P] 0 ∧
      ∀ᵐ ω ∂P, ∀ T, (∀ t ≤ T, δ ≤ X t ω) →
        Real.log (X T ω) - Real.log a = M T ω +
          ∫ r in (0 : ℝ)..(T : ℝ),
            (X r.toNNReal ω)⁻¹ * D r.toNNReal ω - ((X r.toNNReal ω)^2)⁻¹ := by
  obtain ⟨hW, hWa, hWind⟩ := hB.normalized_gap_driver_inputs i
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hzero : X 0 =ᵐ[P] (fun _ => a) := by
    filter_upwards [he, (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      (hB.1 (i + 1)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h hi hj
    simp [h 0, hi, hj]
  let K : Time → Ω → ℝ := fun _ _ => Real.sqrt 2
  have hXI (T : Time) : ∃ H : predictableL2Closure F P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T ∧
      (fun ω => X T ω - X 0 ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), D r.toNNReal ω)) =ᵐ[P]
        itoTerminalIsometry hW.toIsPreBrownianReal F hWa hWind H := by
    obtain ⟨H,hH,hI⟩ := exists_brownian_terminal_const hW.toIsPreBrownianReal F hWa hWind
      (Real.sqrt 2) T
    refine ⟨H,hH,?_⟩
    filter_upwards [he, hzero, hI, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω he h0 hI hw0
    rw [← hI, hw0, sub_zero, he T, h0, intervalIntegral.integral_of_le T.coe_nonneg]
    field_simp
    ring
  let f := jacobiSmoothLogGap δ
  obtain ⟨C₁,h₁⟩ := jacobiSmoothLogGap_deriv_bounded δ hδ
  obtain ⟨C₂,h₂⟩ := jacobiSmoothLogGap_second_bounded δ hδ
  let C : ℝ≥0 := ⟨Real.sqrt 2, hs.le⟩
  obtain ⟨M,_,hM,hMc,_,hMI,hMlog⟩ := scalar_ito_C2_bounded_continuous
    hW F hWa hWind X D K hXa hXc
    (hDc.mono fun _ hc a b => (hc.comp continuous_real_toNNReal).intervalIntegrable a b)
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) C
    (Eventually.of_forall fun _ _ => by exact (Real.norm_of_nonneg hs.le).le) hXI f
    (jacobiSmoothLogGap_contDiff δ hδ) C₁ C₂
    (Eventually.of_forall fun _ t => h₁ _) (Eventually.of_forall fun _ t => h₂ _)
  obtain ⟨H, hH, hM0⟩ := hMI 0
  have hM0' := hM0.trans (ito_terminal_cutoff_zero hW.toIsPreBrownianReal F hWa hWind _ H hH)
  refine ⟨M, hM, hMc, hM0', ?_⟩
  filter_upwards [hMlog, hXc, hDc, hzero] with ω hLog hXc hDc h0
  intro T hsep
  have hlogs (t : Time) (ht : t ≤ T) :
      f (X t ω) = Real.log (X t ω) ∧ deriv f (X t ω) = 1 / X t ω ∧
      iteratedDeriv 2 f (X t ω) = -(1 / (X t ω)^2) := by
    have hx := hsep t ht
    simpa only [abs_of_pos (hδ.trans_le hx)] using
      jacobiSmoothLogGap_log_jets δ hδ (X t ω) (by simpa only [abs_of_pos (hδ.trans_le hx)] using hx)
  have hf₀ : f (X 0 ω) = Real.log a := (hlogs 0 bot_le).1.trans (congrArg Real.log h0)
  have hA : Continuous (fun r : ℝ => deriv f (X r.toNNReal ω) * D r.toNNReal ω) :=
    (((jacobiSmoothLogGap_contDiff δ hδ).continuous_deriv (by norm_num)).comp
      (hXc.comp continuous_real_toNNReal)).mul (hDc.comp continuous_real_toNNReal)
  have hQ : Continuous (fun r : ℝ => iteratedDeriv 2 f (X r.toNNReal ω) * (Real.sqrt 2)^2) :=
    (((jacobiSmoothLogGap_contDiff δ hδ).continuous_iteratedDeriv' 2).comp
      (hXc.comp continuous_real_toNNReal)).mul continuous_const
  rw [← hf₀, ← (hlogs T le_rfl).1, hLog T]
  have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [K]
  rw [← intervalIntegral.integral_of_le T.coe_nonneg,
    ← intervalIntegral.integral_of_le T.coe_nonneg, add_assoc,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hA.intervalIntegrable _ _)
      ((hQ.const_mul (1/2 : ℝ)).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le T.coe_nonneg] at hr
  have hj := (hlogs r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).2
  dsimp only
  rw [hj.1, hj.2, hsq]
  rw [one_div, one_div]
  ring

/-- A hit at the lower end of a compact interval costs a logarithmic
penalty. Only the scalar generator bound in that interval is needed. -/
theorem tsai_gap_lower_hit_log_bound_of_continuous (hB : BrownianFamily P F B)
    (i : ℤ) (δ a R K : ℝ) (hδ : 0 < δ) (hδa : δ ≤ a) (haR : a ≤ R)
    (hK : 0 ≤ K) (X D : Time → Ω → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = a + (B (i + 1) t ω - B i t ω) +
      ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω)
    (T : Time)
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, δ ≤ X t ω → X t ω ≤ R →
      -K ≤ (X t ω)⁻¹ * D t ω - ((X t ω)^2)⁻¹) :
    (Real.log R - Real.log δ) * P.real
      {ω | (∃ t ≤ T, X t ω ≤ δ) ∧ (∀ t ≤ T, X t ω < R)} ≤
        Real.log R - Real.log a + K * T := by
  let V : Time → Ω → ℝ := fun t ω => max (δ - X t ω) (X t ω - R)
  have hVa : StronglyAdapted F V := fun t =>
    ((stronglyMeasurable_const.sub (hXa t)).measurable.max
      ((hXa t).sub stronglyMeasurable_const).measurable).stronglyMeasurable
  have hVc (ω : Ω) : Continuous (fun t => V t ω) :=
    (continuous_const.sub (hXc ω)).max ((hXc ω).sub continuous_const)
  let τ : Ω → WithTop Time := upperThresholdTime V 0
  let ρ : Ω → WithTop Time := fun ω => min (T : WithTop Time) (τ ω)
  have hρ : IsStoppingTime F ρ :=
    (isStoppingTime_const F T).min (upperThresholdTime_isStoppingTime hVa.adapted hVc 0)
  have hρT (ω : Ω) : ρ ω ≤ (T : WithTop Time) := min_le_left _ _
  have hρcoe (ω : Ω) : ((ρ ω).untopA : WithTop Time) = ρ ω := by
    have hn : ρ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hρT ω)
    rw [WithTop.untopA_eq_untop hn]
    exact WithTop.coe_untop _ _
  have h0 : X 0 =ᵐ[P] (fun _ => a) := by
    filter_upwards [he, (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero,
      (hB.1 (i + 1)).1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h hi hj
    simp [h 0, hi, hj]
  have hregion : ∀ᵐ ω ∂P, ∀ t ≤ (ρ ω).untopA, δ ≤ X t ω ∧ X t ω ≤ R := by
    filter_upwards [h0] with ω hzero
    intro t ht
    have hv₀ : V 0 ω ≤ 0 := by
      simp only [V, hzero, max_le_iff, sub_nonpos]
      exact ⟨hδa, haR⟩
    have htτ : (t : WithTop Time) ≤ τ ω := calc
      _ ≤ ((ρ ω).untopA : WithTop Time) := WithTop.coe_le_coe.mpr ht
      _ = ρ ω := hρcoe ω
      _ ≤ τ ω := min_le_right _ _
    have hv := upperThresholdTime_monitor_le_of_le V 0 ω (hVc ω) hv₀ t htτ
    simpa only [V, max_le_iff, sub_nonpos] using hv
  obtain ⟨M,hM,hMc,hM0,hlog⟩ :=
    exists_tsai_gap_log_martingale hB i δ hδ a X D hXa (Eventually.of_forall hXc) hDc he
  obtain ⟨hMi,hMs⟩ := continuous_martingale_bounded_stopped_setIntegral F M hM hMc ρ hρ T hρT
  have hMean : (∫ ω, stoppedValue M ρ ω ∂P) = 0 := by
    have H := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at H
    exact H.trans (martingale_integral_eq_zero_of_initial hM hM0 (T+1))
  have hZmeas : AEStronglyMeasurable (fun ω => X (ρ ω).untopA ω) P :=
    ((stronglyMeasurable_stoppedValue_of_le (hXa.isStronglyProgressive_of_continuous hXc)
      hρ hρT).mono (F.le T)).aestronglyMeasurable
  let f := jacobiSmoothLogGap δ
  let W : Ω → ℝ := fun ω => Real.log R - f (X (ρ ω).untopA ω)
  have hW : ∀ᵐ ω ∂P, W ω = Real.log R - Real.log (X (ρ ω).untopA ω) := by
    filter_upwards [hregion] with ω hr
    have hx := (hr _ le_rfl).1
    change Real.log R - jacobiSmoothLogGap δ (X (ρ ω).untopA ω) = _
    rw [
      (jacobiSmoothLogGap_log_jets δ hδ _ (by rwa [abs_of_pos (hδ.trans_le hx)])).1,
      abs_of_pos (hδ.trans_le hx)]
  have hWi : Integrable W P := by
    apply (integrable_const (Real.log R - Real.log δ)).mono'
      (aestronglyMeasurable_const.sub
        ((jacobiSmoothLogGap_contDiff δ hδ).continuous.comp_aestronglyMeasurable hZmeas))
    filter_upwards [hregion,hW] with ω hr hw
    obtain ⟨hxl,hxu⟩ := hr _ le_rfl
    have hlo := Real.strictMonoOn_log.monotoneOn hδ (hδ.trans_le hxl) hxl
    have hup := Real.strictMonoOn_log.monotoneOn (hδ.trans_le hxl) (hδ.trans_le (hδa.trans haR)) hxu
    change ‖W ω‖ ≤ _
    rw [hw, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hup)]
    exact sub_le_sub_left hlo _
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω := by
    filter_upwards [hregion,hW] with ω hr hw
    obtain ⟨hxl,hxu⟩ := hr _ le_rfl
    rw [hw, sub_nonneg]
    exact Real.strictMonoOn_log.monotoneOn (hδ.trans_le hxl) (hδ.trans_le (hδa.trans haR)) hxu
  have hEvent : ∀ᵐ ω ∂P, ω ∈ {ω | (∃ t ≤ T, X t ω ≤ δ) ∧
      (∀ t ≤ T, X t ω < R)} → Real.log R - Real.log δ ≤ W ω := by
    filter_upwards [hregion,hW] with ω hreg hw
    rintro ⟨⟨t,ht,hx⟩,hAll⟩
    have hτ : τ ω ≤ (T : WithTop Time) := (upperThresholdTime_le_iff (hVc ω)).mpr
      ⟨t,ht, (sub_nonneg.mpr hx).trans (le_max_left _ _)⟩
    have hρτ : ρ ω = τ ω := min_eq_right hτ
    have hva : 0 ≤ V (ρ ω).untopA ω :=
      upperThresholdTime_value_ge V 0 ω (hVc ω) _ ((hρcoe ω).trans hρτ).symm
    have htime : (ρ ω).untopA ≤ T := WithTop.coe_le_coe.mp ((hρcoe ω).trans_le (hρT ω))
    have hlow : X (ρ ω).untopA ω ≤ δ := by
      rcases le_max_iff.mp hva with h | h
      · exact sub_nonneg.mp h
      · exact ((hAll _ htime).not_ge (sub_nonneg.mp h)).elim
    rw [hw, le_antisymm hlow (hreg _ le_rfl).1]
  have hWA : (∫ ω, W ω ∂P) ≤ Real.log R - Real.log a + K * T := by
    have hprefix : ∀ᵐ ω ∂P, W ω ≤ Real.log R - Real.log a + K*T - stoppedValue M ρ ω := by
      filter_upwards [hregion,hW,hlog,hD,hDc,Eventually.of_forall hXc] with ω hreg hw hlog hd hdc hxc
      let s := (ρ ω).untopA
      have hsT : s ≤ T := WithTop.coe_le_coe.mp ((hρcoe ω).trans_le (hρT ω))
      have hI := hlog s (fun t ht => (hreg t ht).1)
      have hsub : (-K) * (s : ℝ) ≤ ∫ r in (0 : ℝ)..(s : ℝ),
          (X r.toNNReal ω)⁻¹ * D r.toNNReal ω - ((X r.toNNReal ω)^2)⁻¹ := by
        calc
          _ = ∫ r in (0 : ℝ)..(s : ℝ), (-K) := by
            simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ _ := by
            have hcont : ContinuousOn (fun r : ℝ =>
                (X r.toNNReal ω)⁻¹ * D r.toNNReal ω - ((X r.toNNReal ω)^2)⁻¹)
                (Icc 0 (s : ℝ)) := by
              have hxc' := (hxc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (s : ℝ))
              have hnz (r : ℝ) (hr : r ∈ Icc 0 (s : ℝ)) : X r.toNNReal ω ≠ 0 :=
                (hδ.trans_le (hreg _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1).ne'
              exact ((hxc'.inv₀ hnz).mul (hdc.comp continuous_real_toNNReal).continuousOn).sub
                ((hxc'.pow 2).inv₀ (fun r hr => pow_ne_zero 2 (hnz r hr)))
            apply intervalIntegral.integral_mono_on s.coe_nonneg
              (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable_of_Icc s.coe_nonneg)
            intro r hr
            have hrs := Real.toNNReal_le_iff_le_coe.mpr hr.2
            exact hd r.toNNReal (hrs.trans hsT) (hreg _ hrs).1 (hreg _ hrs).2
      rw [hw]
      change Real.log R - Real.log (X s ω) ≤ _ - M s ω
      linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsT) hK]
    have hInt := integral_mono_ae hWi ((integrable_const _).sub hMi) hprefix
    change (∫ ω, W ω ∂P) ≤ ∫ ω, Real.log R - Real.log a + K * T - stoppedValue M ρ ω ∂P at hInt
    rw [integral_sub (integrable_const _) hMi, hMean] at hInt
    simpa using hInt
  exact stopped_barrier_event_probability_bound W hWi hW0 _ _
    (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hδ (hδ.trans_le (hδa.trans haR))
      (hδa.trans haR))) hWA _ hEvent


/-- The lower-hit bound applies to the original adapted paths with almost
sure continuity. A continuous modification is used only for optional sampling. -/
theorem tsai_gap_lower_hit_log_bound (hB : BrownianFamily P F B)
    (i : ℤ) (δ a R K : ℝ) (hδ : 0 < δ) (hδa : δ ≤ a) (haR : a ≤ R)
    (hK : 0 ≤ K) (X D : Time → Ω → ℝ) (hXa : StronglyAdapted F X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = a + (B (i + 1) t ω - B i t ω) +
      ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω)
    (T : Time)
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ T, δ ≤ X t ω → X t ω ≤ R →
      -K ≤ (X t ω)⁻¹ * D t ω - ((X t ω)^2)⁻¹) :
    (Real.log R - Real.log δ) * P.real
      {ω | (∃ t ≤ T, X t ω ≤ δ) ∧ (∀ t ≤ T, X t ω < R)} ≤
        Real.log R - Real.log a + K * T := by
  obtain ⟨V,hVa,hVc,hVX⟩ := exists_everywhere_continuous_relative_version hXa hXc
  have hVe : ∀ᵐ ω ∂P, ∀ t, V t ω = a + (B (i + 1) t ω - B i t ω) +
      ∫ r in (0 : ℝ)..(t : ℝ), D r.toNNReal ω := by
    filter_upwards [he,hVX] with ω h hv
    intro t
    exact (hv t).trans (h t)
  have hVD : ∀ᵐ ω ∂P, ∀ t ≤ T, δ ≤ V t ω → V t ω ≤ R →
      -K ≤ (V t ω)⁻¹ * D t ω - ((V t ω)^2)⁻¹ := by
    filter_upwards [hD,hVX] with ω h hv
    simpa only [hv] using h
  have heq : {ω | (∃ t ≤ T, X t ω ≤ δ) ∧ (∀ t ≤ T, X t ω < R)} =ᵐ[P]
      {ω | (∃ t ≤ T, V t ω ≤ δ) ∧ (∀ t ≤ T, V t ω < R)} := by
    filter_upwards [hVX] with ω hv
    simp [hv]
  have hm := congrArg ENNReal.toReal (measure_congr heq)
  change P.real _ = P.real _ at hm
  rw [hm]
  exact tsai_gap_lower_hit_log_bound_of_continuous hB.on_relativeFiltration
    i δ a R K hδ hδa haR hK V D hVa hVc hDc hVe T hVD


end
end InfiniteDyson
