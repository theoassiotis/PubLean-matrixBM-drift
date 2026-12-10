module

public import InfiniteDyson.RestartDysonCoordinateConcentrationExponential

/-! Actual compact-prefix upper Dynkin bounds for local C¹,² Dyson tests.
The stochastic integral and signed-generator inequality are derived from the
checked finite-driver Itô formula, rather than assumed. -/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 32
set_option maxRecDepth 1000
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal
open scoped ENNReal NNReal Topology BigOperators
namespace InfiniteDyson
noncomputable section

private theorem concentration_integral_c12PrefixGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ℝ} (J : C12Jets F)
    (X : ℝ≥0 → ι → ℝ) (hX : Continuous X) (a K : ℝ≥0 → ι → ℝ)
    (ha : ∀ i s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal i) volume s t)
    (hK : ∀ i, Continuous (fun t => K t i)) (T : ℝ≥0) :
    (∫ r in Ioc (0 : ℝ) (T : ℝ), c12PrefixGenerator J (a r.toNNReal) (K r.toNNReal) r.toNNReal (X r.toNNReal)) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), J.time r.toNNReal (X r.toNNReal)) +
      (∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), J.partial i r.toNNReal (X r.toNNReal) * a r.toNNReal i) +
      (1 / 2 : ℝ) * ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), J.secondPartial i i r.toNNReal (X r.toNNReal) * K r.toNNReal i ^ 2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let D : ℝ → ℝ := fun r => J.time r.toNNReal (X r.toNNReal)
  let A : ι → ℝ → ℝ := fun i r => J.partial i r.toNNReal (X r.toNNReal) * a r.toNNReal i
  let Q : ι → ℝ → ℝ := fun i r => J.secondPartial i i r.toNNReal (X r.toNNReal) * K r.toNNReal i ^ 2
  have hV : Continuous (fun t : ℝ≥0 => ((t : ℝ), X t)) := NNReal.continuous_coe.prodMk hX
  have hD : Integrable D μ :=
    (((J.continuous_time.comp hV).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hA (i) : Integrable (A i) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    exact (ha i 0 T).continuousOn_mul
      (((J.continuous_partial i).comp hV).comp continuous_real_toNNReal).continuousOn
  have hQ (i) : Integrable (Q i) μ :=
    (((((J.continuous_secondPartial i i).comp hV).mul ((hK i).pow 2)).comp continuous_real_toNNReal).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hAs := integrable_finsetSum Finset.univ (fun i _ => hA i)
  have hQs := integrable_finsetSum Finset.univ (fun i _ => hQ i)
  change (∫ r, (D r + ∑ i, A i r) + (1 / 2 : ℝ) * ∑ i, Q i r ∂μ) = _
  have ho := integral_add (hD.add hAs) (hQs.const_mul (1 / 2 : ℝ))
  have hi := integral_add hD hAs
  simp only [Pi.add_apply] at ho hi
  rw [ho, hi, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hA i),
    integral_finsetSum Finset.univ (fun i _ => hQ i)]

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration Time m}
    {B X : Particles Ω} {β : ℝ} {I : Finset ℤ} {x : ℤ → ℝ}

theorem FiniteDysonSolution.exists_c12_martingale_upper_on_prefix
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : ι ≃ I) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f)
    (hgen : ∀ r y, (r, y) ∈ U → finiteDysonBackwardGenerator J β r y ≤ 0)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : Ω → Time)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ), fun i => X (e i) r ω) ∈ C) :
    ∃ M : Time → Ω → ℝ, Martingale M ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun r => M r ω)) ∧ M 0 =ᵐ[P] 0 ∧
      ∀ᵐ ω ∂P, ∀ r ≤ ρ ω,
        f r (fun i => X (e i) r ω) - f 0 (fun i => X (e i) 0 ω) ≤ M r ω := by
  classical
  obtain ⟨E⟩ := J.exists_extension hU hC hCU
  obtain ⟨D₁, D₂, hD₁, hD₂⟩ := E.bounded_partials
  let Y : Time → Ω → ι → ℝ := fun r ω i => X (e i) r ω
  let a : Time → Ω → ι → ℝ := fun r ω i => β / 2 *
    finiteDrift I (fun j => X j r ω) (e i)
  let K : Time → Ω → ι → ℝ := fun _ _ _ => 1
  let Q : ι → Ω → StieltjesFunction Time := fun _ _ => StieltjesFunction.const Time 0
  let W : ι → Time → Ω → ℝ := fun i => B (e i)
  have hW (i : ι) : IsBrownianReal (W i) P := (hB.1 (e i)).1
  have hWa (i : ι) : StronglyAdapted ℱ (W i) := hB.stronglyAdapted (e i)
  have hbase := hB.finite_driver_inputs I
  have hind (i : ι) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => W i t ω - W i s ω) inferInstance) (ℱ s) P :=
    hbase.2.2.1 (e i) s t hst
  have hcross (i j : ι) (hij : i ≠ j) (s t : Time) (hst : s ≤ t) :
      IndepFun (fun ω => W i t ω - W i s ω) (fun ω => W j t ω - W j s ω) P :=
    hbase.2.2.2.1 (e i) (e j) (fun h => hij (e.injective h)) s t hst
  have hjoint (i j : ι) (hij : i ≠ j) (s t : Time) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap
        (fun ω => (W i t ω - W i s ω, W j t ω - W j s ω)) inferInstance) (ℱ s) P :=
    hbase.2.2.2.2 (e i) (e j) (fun h => hij (e.injective h)) s t hst
  have hYa : StronglyAdapted ℱ Y := by
    intro t
    have hi (i : ι) := (hX.stronglyAdapted (e i).property) t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => (hi i).measurable).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [hX.2] with ω hω
    exact continuous_pi fun i => hω.1 _ (e i).property
  have ha (i : ι) : ∀ᵐ ω ∂P, ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t :=
    hX.ae_intervalIntegrable_drift.mono fun _ h => h _ (e i).property
  have hKa (i : ι) : StronglyAdapted ℱ (fun r ω => K r ω i) :=
    fun _ => stronglyMeasurable_const
  have hKc (i : ι) : ∀ᵐ ω ∂P, Continuous (fun r => K r ω i) :=
    Eventually.of_forall fun _ => continuous_const
  have hKb (i : ι) : ∀ᵐ ω ∂P, ∀ r, ‖K r ω i‖ ≤ ((fun _ : ι => (1 : NNReal)) i : ℝ) :=
    Eventually.of_forall fun _ _ => by simp [K]
  have hQc (i : ι) : ∀ᵐ ω ∂P, Continuous (Q i ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hYI (i : ι) (T : Time) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun r ω => K r ω i) T ∧
      (fun ω => Y T ω i - Y 0 ω i - (∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω i) -
        (Q i ω T - Q i ω T)) =ᵐ[P]
        itoTerminalIsometry (hW i).toIsPreBrownianReal ℱ (hWa i) (hind i) H := by
    obtain ⟨H, hH, hW⟩ := exists_brownian_terminal_one
      (hW i).toIsPreBrownianReal ℱ (hWa i) (hind i) T
    refine ⟨H, hH, ?_⟩
    apply Filter.EventuallyEq.trans _ hW
    filter_upwards [hX.ae_drift_residual_Ioc] with ω ho
    simpa only [Y, a, W, sub_self, sub_zero] using ho _ (e i).property T
  obtain ⟨A, hA, hformula⟩ := timeDependent_ito_C12_bounded_finiteVariation_continuous
    W hW ℱ hWa hind hcross hjoint Y a K hYa hYc ha hKa hKc _ hKb Q Q hQc hQc hYI
    E.value E.jets D₁ D₂
    (Eventually.of_forall fun ω r i => hD₁ r (Y r ω) i)
    (Eventually.of_forall fun ω r i j => hD₂ r (Y r ω) i j)
  have hF : C12PrefixFormula P E.value E.jets Y a K Q Q A := hformula
  have htraceE : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ), Y r ω) ∈ E.neighborhood :=
    htrace.mono fun _ hω r hr => E.subset_neighborhood (hω r hr)
  have hgenE : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω,
      c12PrefixGenerator E.jets (a r ω) (K r ω) r (Y r ω) ≤ 0 := by
    filter_upwards [htraceE] with ω ht r hr
    have hp := ht r hr
    have ht' := E.eqOn_time hp
    have hs (i : ι) := congrArg (fun f : (ι → ℝ) →L[ℝ] ℝ => f (Pi.single i 1)) (E.eqOn_space hp)
    have hh (i : ι) := congrArg (fun f : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) =>
      f (Pi.single i 1) (Pi.single i 1)) (E.eqOn_hessian hp)
    change E.jets.time r (Y r ω) = J.time r (Y r ω) at ht'
    have hsp (i : ι) : E.jets.partial i r (Y r ω) = J.partial i r (Y r ω) := hs i
    have hhp (i : ι) : E.jets.secondPartial i i r (Y r ω) = J.secondPartial i i r (Y r ω) := hh i
    simp only [c12PrefixGenerator, K, one_pow, mul_one, ht', hsp, hhp, a,
      ← finiteVectorDrift_eq_finiteDrift e (fun j => X j r ω)]
    exact hgen _ _ (E.neighborhood_subset hp)
  let M : Time → Ω → ℝ := fun t ω => ∑ i, A i t ω
  have hm : Martingale M ℱ P := martingale_finset_sum ℱ A Finset.univ fun i _ => (hA i).2.1
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hA i).2.2.1)] with ω hω
    exact continuous_finsetSum _ (fun i _ => hω i)
  have hM0 : M 0 =ᵐ[P] 0 := by
    filter_upwards [hF] with ω hω
    have hh := hω 0
    simpa [M,C12PrefixFormula,c12TimeIntegral,c12TimeWeight,Q] using hh.symm
  refine ⟨M,hm,hc,hM0,?_⟩
  filter_upwards [hF,hYc,ae_all_iff.mpr ha,ae_all_iff.mpr hKc,hgenE,htraceE]
    with ω hf hc haω hKω hg ht T hT
  have hi := concentration_integral_c12PrefixGenerator E.jets (fun r => Y r ω) hc
    (fun r => a r ω) (fun r => K r ω) haω hKω T
  have hnonpos : (∫ r in Ioc (0:ℝ) (T:ℝ),
      c12PrefixGenerator E.jets (a r.toNNReal ω) (K r.toNNReal ω) r.toNNReal (Y r.toNNReal ω)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hg r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hT)
  have hh := hf T
  have hvalue : E.value T (Y T ω) = f T (Y T ω) := E.eqOn_value (ht T hT)
  have hzero : E.value 0 (Y 0 ω) = f 0 (Y 0 ω) := E.eqOn_value (ht 0 bot_le)
  simp only [Q, StieltjesFunction.measure_const, integral_zero_measure, sub_self,
    Finset.sum_const_zero, add_zero,c12TimeIntegral,c12TimeWeight,hvalue,hzero] at hh
  change _ = M T ω + _ + _ + _ at hh
  linarith only [hh,hi,hnonpos]

/-- Genuine upper Dynkin expectation at an arbitrary bounded stopping time
inside a compact local chart. No martingale or signed-Dynkin input remains. -/
theorem FiniteDysonSolution.integral_c12_stopped_le_initial
    (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : ι ≃ I) {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    {f : ℝ → (ι → ℝ) → ℝ} (J : C12JetsOn U f) (hf : Measurable (uncurry f))
    (hgen : ∀ r y, (r, y) ∈ U → finiteDysonBackwardGenerator J β r y ≤ 0)
    (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C) (hCU : C ⊆ U)
    (ρ : Ω → Time) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop Time)))
    (H : Time) (hρH : ∀ ω, ρ ω ≤ H)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ ρ ω, ((r : ℝ), fun i => X (e i) r ω) ∈ C)
    (D : ℝ) (hD : ∀ r : Time, ∀ y, ((r:ℝ),y) ∈ U → ‖f r y‖ ≤ D)
    (c : ℝ) (h0 : ∀ᵐ ω ∂P, f 0 (fun i => X (e i) 0 ω) = c) :
    Integrable (fun ω => f (ρ ω) (fun i => X (e i) (ρ ω) ω)) P ∧
      (∫ ω, f (ρ ω) (fun i => X (e i) (ρ ω) ω) ∂P) ≤ c := by
  classical
  let Y : Time → Ω → ι → ℝ := fun r ω i => X (e i) r ω
  have hYa : StronglyAdapted ℱ Y := by
    intro r
    let : MeasurableSpace Ω := ℱ r
    exact (Measurable.of_eval (fun i => hX.1 _ (e i).property r)).stronglyMeasurable
  have hYc : ∀ᵐ ω ∂P, Continuous (fun r => Y r ω) :=
    hX.2.mono (fun ω hω => continuous_pi (fun i => hω.1 _ (e i).property))
  obtain ⟨V,hVp,hVY⟩ := exists_stronglyProgressive_indistinguishable ℱ Y hYa hYc
  have hτH : ∀ ω, (ρ ω : WithTop Time) ≤ (H : WithTop Time) := fun ω => WithTop.coe_le_coe.mpr (hρH ω)
  have hVs : Measurable (fun ω => V (ρ ω) ω) := by
    have hm := ((stronglyMeasurable_stoppedValue_of_le hVp hρ hτH).mono (ℱ.le H)).measurable
    have he : stoppedValue V (fun ω => (ρ ω : WithTop Time)) = (fun ω => V (ρ ω) ω) := by
      funext ω
      change V ((ρ ω : WithTop Time).untopA) ω = _
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [he] at hm
    exact hm
  have hYs : AEMeasurable (fun ω => Y (ρ ω) ω) P :=
    hVs.aemeasurable.congr (hVY.mono (fun ω hω => hω (ρ ω)))
  have hρm : Measurable ρ := by
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      ((hρ.measurable_of_le hτH).mono (ℱ.le H) le_rfl).untopA
  have hfm : AEStronglyMeasurable (fun ω => f (ρ ω) (Y (ρ ω) ω)) P :=
    (hf.comp_aemeasurable ((NNReal.continuous_coe.measurable.comp hρm).aemeasurable.prodMk hYs)).aestronglyMeasurable
  have hfi : Integrable (fun ω => f (ρ ω) (Y (ρ ω) ω)) P :=
    (integrable_const D).mono' hfm (htrace.mono (fun ω ht => hD (ρ ω) _ (hCU (ht _ le_rfl))))
  refine ⟨hfi,?_⟩
  obtain ⟨M,hm,hmc,hm0,hupper⟩ :=
    hX.exists_c12_martingale_upper_on_prefix hB e hU J hgen C hC hCU ρ htrace
  obtain ⟨hMi,hMs⟩ := continuous_martingale_bounded_stopped_setIntegral ℱ M hm hmc
    (fun ω => (ρ ω : WithTop Time)) hρ H hτH
  have hmean : (∫ ω, M (ρ ω) ω ∂P) = 0 := by
    have hh := hMs univ MeasurableSet.univ
    simp only [setIntegral_univ] at hh
    exact hh.trans (martingale_integral_eq_zero_of_initial hm hm0 (H+1))
  have hMi' : Integrable (fun ω => M (ρ ω) ω) P := by
    have he : stoppedValue M (fun ω => (ρ ω : WithTop Time)) = (fun ω => M (ρ ω) ω) := by
      funext ω
      change M ((ρ ω : WithTop Time).untopA) ω = _
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    rw [he] at hMi
    exact hMi
  have hb : ∀ᵐ ω ∂P, f (ρ ω) (Y (ρ ω) ω) ≤ c + M (ρ ω) ω := by
    filter_upwards [hupper,h0] with ω hu hz
    have hh := hu (ρ ω) le_rfl
    change f (ρ ω) (Y (ρ ω) ω) - f 0 (Y 0 ω) ≤ M (ρ ω) ω at hh
    rw [hz] at hh
    linarith
  have hi := integral_mono_ae hfi ((integrable_const c).add hMi') hb
  change (∫ ω, f (ρ ω) (Y (ρ ω) ω) ∂P) ≤ ∫ ω, c + M (ρ ω) ω ∂P at hi
  rw [integral_add (integrable_const c) hMi',hmean,add_zero] at hi
  simpa using hi

/-- Compact localization is removed for bounded nonpositive-generator
chamber tests, strictly before the terminal time. -/
theorem FiniteDysonSolution.integral_c12_before_terminal_le_initial
    {n : ℕ} (hX : FiniteDysonSolution P ℱ B β I x X) (hB : BrownianFamily P ℱ B)
    (e : Fin n ≃o I) {T : ℝ} {f : ℝ → (Fin n → ℝ) → ℝ}
    (J : C12JetsOn (Iio T ×ˢ InterlacingDiffusions.strictChamber n) f)
    (hf : Measurable (uncurry f))
    (hgen : ∀ r y, (r, y) ∈ Iio T ×ˢ InterlacingDiffusions.strictChamber n →
      finiteDysonBackwardGenerator J β r y ≤ 0)
    (H : Time) (hHT : (H:ℝ) < T)
    (D : ℝ) (hD : ∀ r : Time, ∀ y, ((r:ℝ),y) ∈ Iio T ×ˢ InterlacingDiffusions.strictChamber n → ‖f r y‖ ≤ D)
    (c : ℝ) (h0 : ∀ᵐ ω ∂P, f 0 (fun i => X (e i) 0 ω) = c) :
    (∫ ω, f H (fun i => X (e i) H ω) ∂P) ≤ c := by
  classical
  obtain ⟨τ,C,hτ,hC,hCU,htrace,hexhaust⟩ := hX.exists_chamber_compact_exhaustion hB e H hHT
  let ρ : ℕ → Ω → Time := fun k ω => capStoppingTime H (τ k ω)
  have hρ (k : ℕ) : IsStoppingTime ℱ (fun ω => (ρ k ω : WithTop Time)) := by
    simpa only [ρ,coe_capStoppingTime] using (isStoppingTime_const ℱ H).min (hτ k)
  have hd (k : ℕ) := hX.integral_c12_stopped_le_initial hB e.toEquiv
    (isOpen_Iio.prod (InterlacingDiffusions.isOpen_strictChamber n)) J hf hgen
    (C k) (hC k) (hCU k) (ρ k) (hρ k) H (fun ω => capStoppingTime_le _ _)
    (htrace k) D hD c h0
  have hlim : Tendsto (fun k => ∫ ω, f (ρ k ω) (fun i => X (e i) (ρ k ω) ω) ∂P)
      atTop (𝓝 (∫ ω, f H (fun i => X (e i) H ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D)
    · exact fun k => (hd k).1.aestronglyMeasurable
    · exact integrable_const D
    · intro k
      filter_upwards [htrace k] with ω ht
      exact hD (ρ k ω) _ (hCU k (ht _ le_rfl))
    · filter_upwards [hexhaust] with ω he
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with k hk
      rw [show ρ k ω = H from capStoppingTime_of_le hk]
  exact le_of_tendsto hlim (Eventually.of_forall fun k => (hd k).2)

end
end InfiniteDyson
