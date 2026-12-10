module

public import MatrixBMDrift.Section3DirichletStopping

/-! Time-integral evolution of the actual killed compact-test expectations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

private theorem stoppedIntervalIntegral_eq_killed {f : ℝ → ℝ} (τ t : Time) :
    (∫ r in (0 : ℝ)..((min τ t : Time) : ℝ), f r) =
      ∫ r in (0 : ℝ)..(t : ℝ), if r.toNNReal < τ then f r else 0 := by
  rw [← intervalIntegral.integral_indicator (μ := volume) (f := f)
    (show ((min τ t : Time) : ℝ) ∈ Icc 0 (t : ℝ) from
      ⟨(min τ t).coe_nonneg,NNReal.coe_le_coe.mpr (min_le_right _ _)⟩)]
  apply intervalIntegral.integral_congr_ae'
  · filter_upwards [(volume : Measure ℝ).ae_ne (τ : ℝ)] with r hr hrt
    have hrt' : r.toNNReal ≤ t := by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hrt.2
    have he : r.toNNReal < τ ↔ r ≤ (min τ t : Time) := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hrt.1.le,NNReal.coe_min,le_min_iff]
      exact ⟨fun h => ⟨h.le,hrt.2⟩,fun h => h.1.lt_of_ne hr⟩
    simp only [indicator,mem_ofPred_eq,he]
  · exact Eventually.of_forall fun _ h => (not_lt_of_ge t.coe_nonneg (h.1.trans_le h.2)).elim

/-- The actual killed means of the compact Dirichlet test and forcing satisfy
      `m_g(t) = g(x) + ∫₀ᵗ (rate m_g(s) - m_f(s)) ds` before the cap. -/
theorem SolvesDiffusionMartingaleProblem.killed_dirichlet_mean_integral
    {I : Set ℝ} {a b f g : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P]
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    {l u x rate : ℝ} (hx : x ∈ Ioo l u) (hInit : ∀ᵐ w ∂P, w.val 0 = x)
    (hg : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (hsupp : tsupport g ⊆ I)
    (hf : Continuous f) (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf) (hgB : ∀ y, ‖g y‖ ≤ Cg)
    (hEq : ∀ y ∈ Icc l u, rate*g y - diffusionGenerator a b g y = f y)
    (hgl : g l = 0) (hgu : g u = 0) {T t : Time} (ht : t < T) :
    let τ := scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T
    let m (h : ℝ → ℝ) (s : Time) := ∫ w, (if s < τ w then h (w.val s) else 0) ∂P
    m g t = g x + ∫ r in (0 : ℝ)..(t : ℝ), rate*m g r.toNNReal - m f r.toNNReal := by
  let X (s : Time) (w : RealPath) := w.val s
  let τ := scalarInteriorExit X l u T
  let F (h : ℝ → ℝ) (r : ℝ) (w : RealPath) :=
    if r.toNNReal < τ w then h (w.val r.toNNReal) else 0
  let H (r : ℝ) (w : RealPath) := if r.toNNReal < τ w then
    rate*g (w.val r.toNNReal)-f (w.val r.toNNReal) else 0
  let m (h : ℝ → ℝ) (s : Time) := ∫ w, (if s < τ w then h (w.val s) else 0) ∂P
  have hmτ : Measurable τ := measurable_scalarPath_compactExit l u T
  have hmF {h : ℝ → ℝ} (hh : Continuous h) : Measurable (F h).uncurry :=
    measurable_scalarPath_killedTest hmτ hh
  have hmH : Measurable H.uncurry := hmF ((continuous_const.mul hg.continuous).sub hf)
  have hf0 := (norm_nonneg (f 0)).trans (hfB 0)
  have hg0 := (norm_nonneg (g 0)).trans (hgB 0)
  have hB (r : ℝ) (w : RealPath) : ‖H r w‖ ≤ ‖rate‖*Cg+Cf := by
    by_cases h : r.toNNReal < τ w
    · dsimp [H]
      rw [ite_eq_left h]
      exact (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _)) (hfB _))
    · simpa only [H,ite_eq_right h,norm_zero] using add_nonneg (mul_nonneg (norm_nonneg _) hg0) hf0
  let v := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))
  let : IsFiniteMeasure v := Real.isFiniteMeasure_restrict_Ioc _ _
  have hi : Integrable (fun p : RealPath × ℝ => H p.2 p.1) (P.prod v) :=
    Integrable.of_bound (hmH.comp measurable_swap).aestronglyMeasurable _ (ae_of_all _ fun p => hB p.2 p.1)
  have hFubini : (∫ w, (∫ r in (0 : ℝ)..(t : ℝ), H r w) ∂P) =
      ∫ r in (0 : ℝ)..(t : ℝ), (∫ w, H r w ∂P) := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact integral_integral_swap hi
  have hSplit (r : ℝ) : (∫ w, H r w ∂P) = rate*m g r.toNNReal - m f r.toNNReal := by
    have hInt {h : ℝ → ℝ} (hh : Continuous h) (C : ℝ) (h0 : 0 ≤ C) (hC : ∀ y, ‖h y‖ ≤ C) :
        Integrable (F h r) P := by
      apply Integrable.of_bound ((hmF hh).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      refine ae_of_all _ fun w => ?_
      change ‖F h r w‖ ≤ C
      by_cases h' : r.toNNReal < τ w
      · simpa only [F,ite_eq_left h'] using hC (w.val r.toNNReal)
      · simpa only [F,ite_eq_right h',norm_zero] using h0
    have he : H r = fun w => rate * F g r w - F f r w := by
      funext w
      by_cases h : r.toNNReal < τ w <;> simp only [H,F,h,ite_true,ite_false,mul_zero,sub_zero]
    rw [he,integral_sub ((hInt hg.continuous Cg hg0 hgB).const_mul _) (hInt hf Cf hf0 hfB),integral_const_mul]
  have hTerm : Integrable (fun w => if t < τ w then g (w.val t) else 0) P := by
    have hmTerm : Measurable (fun w => if t < τ w then g (w.val t) else 0) := by
      have hmPair : Measurable (fun w : RealPath => ((t : ℝ),w)) := measurable_const.prodMk measurable_id
      simpa only [Function.comp_def,Function.uncurry_apply_pair,F,Real.toNNReal_coe] using
        (hmF hg.continuous).comp hmPair
    apply Integrable.of_bound hmTerm.aestronglyMeasurable Cg
    refine ae_of_all _ fun w => ?_
    change ‖if t < τ w then g (w.val t) else 0‖ ≤ Cg
    by_cases h : t < τ w
    · simpa only [ite_eq_left h] using hgB (w.val t)
    · simpa only [ite_eq_right h,norm_zero] using hg0
  have hOccupation : Integrable (fun w => ∫ r in (0 : ℝ)..(t : ℝ), H r w) P := by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using hi.integral_prod_left
  have hStop := (hMP.stopped_dirichlet_mean hI ha hb hx hInit hg hcomp hsupp hEq hgl hgu ht).2
  change (∫ w, (if t < τ w then g (w.val t) else 0) - g x -
    (∫ r in (0 : ℝ)..((min (τ w) t : Time) : ℝ), rate*g (w.val r.toNNReal) - f (w.val r.toNNReal)) ∂P) = 0 at hStop
  simp_rw [stoppedIntervalIntegral_eq_killed] at hStop
  change (∫ w, (if t < τ w then g (w.val t) else 0) - g x -
    (∫ r in (0 : ℝ)..(t : ℝ), H r w) ∂P) = 0 at hStop
  have hTermSub : Integrable (fun w => (if t < τ w then g (w.val t) else 0) - g x) P :=
    hTerm.sub (integrable_const (g x))
  rw [integral_sub hTermSub hOccupation,integral_sub hTerm (integrable_const (g x)),
    integral_const,hFubini] at hStop
  simp_rw [hSplit] at hStop
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hStop
  change m g t = _
  linarith only [hStop]

end MatrixBMDrift
