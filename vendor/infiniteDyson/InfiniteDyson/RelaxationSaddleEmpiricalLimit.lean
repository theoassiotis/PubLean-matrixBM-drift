module
public import InfiniteDyson.RelaxationCompactRootIntegrals
public import InfiniteDyson.RelaxationExactSaddle
public import InfiniteDyson.RelaxationSaddleBetaIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The zero/compact/infinity gluing step for the actual empirical saddle
integral in Assiotis–Li arXiv:2609.26386v1, Lemmas 7.5–7.6.

Source map: HTML lines 2387–2393 give (7.15), (7.17), and (7.18),
already checked in `RelaxationEmpiricalMeasure`. Lines 2410–2412 give
the compact/zero/infinity decomposition; lines 2418–2419 evaluate its
real resolvent profile, checked separately in `RelaxationSaddleBetaIntegral`.
Lines 2449–2452 give (7.23) and monotone squeezing of the exact saddle.
This module proves that real resolvent consequence and supplies the
previously explicit input to `RelaxationExactSaddle`; it does not assert
complex phase differentiation or curvature convergence. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical
namespace InfiniteDyson

def empiricalSaddleKernel (w u : ℝ) : ℝ := (u^2+w^2)⁻¹

private theorem empiricalSaddleKernel_nonneg (w u : ℝ) : 0 ≤ empiricalSaddleKernel w u := by
  exact inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem empiricalSaddleKernel_le_inv_sq {w : ℝ} (hw : 0 < w) (u : ℝ) :
    empiricalSaddleKernel w u ≤ (w^2)⁻¹ := by
  unfold empiricalSaddleKernel
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hw) (by nlinarith only [sq_nonneg u] : w^2 ≤ u^2+w^2)

private theorem empiricalSaddleKernel_le_inverseSquare {w u : ℝ} (hu : 0 < u) :
    empiricalSaddleKernel w u ≤ u⁻¹^2 := by
  unfold empiricalSaddleKernel
  rw [inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hu) (by nlinarith only [sq_nonneg w] : u^2 ≤ u^2+w^2)

/-- The actual saddle integral differs from its compact truncation only by
the checked zero and inverse-square tails. -/
theorem saddleIntegral_truncation_error (μ : Measure ℝ) {w q C D δ R : ℝ}
    (hw : 0 < w) (hC : 0 < C) (hD : 0 < D) (hδ : 0 < δ) (hδR : δ < R)
    (hi : Integrable (empiricalSaddleKernel w) μ) (hzero : μ (Iic 0) = 0)
    (hcount : μ (Ioc 0 δ) ≤ ENNReal.ofReal (C*δ^q))
    (htail : (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹^2) ∂μ) ≤ ENNReal.ofReal (D*R^(q-2))) :
    ‖(∫ u, empiricalSaddleKernel w u ∂μ) - ∫ u in Ioc δ R, empiricalSaddleKernel w u ∂μ‖ ≤
      (w^2)⁻¹*C*δ^q + D*R^(q-2) := by
  have hR := hδ.trans hδR
  have hlofin : μ (Ioc 0 δ) < ∞ := hcount.trans_lt ENNReal.ofReal_lt_top
  have hlow : ‖∫ u in Ioc 0 δ, empiricalSaddleKernel w u ∂μ‖ ≤ (w^2)⁻¹*C*δ^q := by
    have hh := norm_setIntegral_le_of_norm_le_const hlofin
      (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (empiricalSaddleKernel_nonneg w u)]; exact empiricalSaddleKernel_le_inv_sq hw u)
    have hmass : (μ (Ioc 0 δ)).toReal ≤ C*δ^q := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcount
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _))] using he
    exact hh.trans (by simpa only [mul_assoc, Measure.real_def] using mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr (sq_nonneg w)))
  have hhigh : ‖∫ u in Ioi R, empiricalSaddleKernel w u ∂μ‖ ≤ D*R^(q-2) := by
    have hlin : (∫⁻ u in Ioi R, ENNReal.ofReal (empiricalSaddleKernel w u) ∂μ) ≤ ENNReal.ofReal (D*R^(q-2)) := by
      calc
        _ ≤ ∫⁻ u in Ioi R, ENNReal.ofReal (u⁻¹^2) ∂μ :=
          setLIntegral_mono' measurableSet_Ioi (fun u hu => ENNReal.ofReal_le_ofReal
            (empiricalSaddleKernel_le_inverseSquare (hR.trans hu)))
        _ ≤ ∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹^2) ∂μ :=
          lintegral_mono_set Ioi_subset_Ici_self
        _ ≤ _ := htail
    have he : ENNReal.ofReal (∫ u in Ioi R, empiricalSaddleKernel w u ∂μ) =
        ∫⁻ u in Ioi R, ENNReal.ofReal (empiricalSaddleKernel w u) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := Ioi R))
        (Eventually.of_forall (fun u => empiricalSaddleKernel_nonneg w u))
    rw [← he] at hlin
    have hpos : 0 ≤ ∫ u in Ioi R, empiricalSaddleKernel w u ∂μ := integral_nonneg (fun u => empiricalSaddleKernel_nonneg w u)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D*R^(q-2))).mp hlin
  have hwhole : (∫ u, empiricalSaddleKernel w u ∂μ) = ∫ u in Ioi 0, empiricalSaddleKernel w u ∂μ := by
    apply integral_eq_setIntegral
    rw [ae_iff]
    convert hzero using 1
    congr 1
    ext u
    simp
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := (0:ℝ)) (b := δ)) (hi.intervalIntegrable (a := δ) (b := R))
  rw [intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le hδR.le,
    intervalIntegral.integral_of_le hR.le] at ha
  have hb := intervalIntegral.integral_interval_add_Ioi
    (hi.integrableOn (s := Ioi (0:ℝ))) (hi.integrableOn (s := Ioi R))
  rw [intervalIntegral.integral_of_le hR.le] at hb
  have heq : (∫ u, empiricalSaddleKernel w u ∂μ) - ∫ u in Ioc δ R, empiricalSaddleKernel w u ∂μ =
      (∫ u in Ioc 0 δ, empiricalSaddleKernel w u ∂μ) + ∫ u in Ioi R, empiricalSaddleKernel w u ∂μ := by
    rw [hwhole]
    linarith only [ha, hb]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hlow hhigh)

private def saddleCutoffLow (N : ℕ) : ℝ := ((N+1 : ℕ) : ℝ)⁻¹
private def saddleCutoffHigh (N : ℕ) : ℝ := ((N+2 : ℕ) : ℝ)

private theorem saddleCutoffLow_pos (N : ℕ) : 0 < saddleCutoffLow N := by
  unfold saddleCutoffLow
  positivity

private theorem saddleCutoffHigh_gt (N : ℕ) : saddleCutoffLow N < saddleCutoffHigh N := by
  have hn : (1 : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hi : ((N+1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hh : (1 : ℝ) < ((N+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < N+2 by omega)
  exact hi.trans_lt hh

private theorem saddleCutoffHigh_tendsto : Tendsto saddleCutoffHigh atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

private theorem saddleCutoffLow_tendsto : Tendsto saddleCutoffLow atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private theorem saddleCutoff_sets_mono : Monotone (fun N => Ioc (saddleCutoffLow N) (saddleCutoffHigh N)) := by
  intro n m hnm u hu
  refine ⟨lt_of_le_of_lt ?_ hu.1, hu.2.trans ?_⟩
  · unfold saddleCutoffLow
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  · unfold saddleCutoffHigh
    exact_mod_cast Nat.add_le_add_right hnm 2

private theorem saddleCutoff_sets_union : (⋃ N, Ioc (saddleCutoffLow N) (saddleCutoffHigh N)) = Ioi (0:ℝ) := by
  ext u
  constructor
  · intro hu
    obtain ⟨N, hN⟩ := mem_iUnion.mp hu
    exact (saddleCutoffLow_pos N).trans hN.1
  · intro hu
    have hl := (tendsto_order.1 saddleCutoffLow_tendsto).2 u hu
    have hh := saddleCutoffHigh_tendsto.eventually (eventually_ge_atTop u)
    obtain ⟨N, hN, hN'⟩ := (hl.and hh).exists
    exact mem_iUnion.mpr ⟨N, hN, hN'⟩

private theorem saddleCutoff_error_tendsto {w q C D : ℝ} (hq : 0 < q) (hq₂ : q < 2) :
    Tendsto (fun N => (w^2)⁻¹*C*(saddleCutoffLow N)^q + D*(saddleCutoffHigh N)^(q-2)) atTop (𝓝 0) := by
  have hl : Tendsto (fun N => (saddleCutoffLow N)^q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, saddleCutoffLow, ← Real.rpow_neg_eq_inv_rpow] using
      (tendsto_rpow_neg_atTop hq).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hh : Tendsto (fun N => (saddleCutoffHigh N)^(q-2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hq₂)).comp saddleCutoffHigh_tendsto
  simpa using (hl.const_mul ((w^2)⁻¹*C)).add (hh.const_mul D)

/-- The full empirical saddle integral converges from the compact interior
limit and the source's bounds at zero and infinity. -/
theorem PowerCounting.tendsto_integral_empirical_saddleProfile
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun T => ∫ u, empiricalSaddleKernel w u ∂empiricalPositiveRootMeasure a T)
      atTop (𝓝 (∫ u in Ioi 0, (q*u^(q-1))*empiricalSaddleKernel w u)) := by
  obtain ⟨C, hC, hc⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  obtain ⟨D, hD, hd⟩ := h.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
  have href : Tendsto (fun N => ∫ u in Ioc (saddleCutoffLow N) (saddleCutoffHigh N),
      (q*u^(q-1))*empiricalSaddleKernel w u) atTop
      (𝓝 (∫ u in Ioi 0, (q*u^(q-1))*empiricalSaddleKernel w u)) := by
    have hi := integrableOn_powerCounting_saddleProfile h.2.1 h.2.2.1 hw
    rw [← saddleCutoff_sets_union] at hi ⊢
    exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) saddleCutoff_sets_mono hi
  have herr := saddleCutoff_error_tendsto (w := w) (C := C) (D := D) h.2.1 h.2.2.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he3 : 0 < ε/3 := by positivity
  have hre := (Metric.tendsto_nhds.mp href) (ε/3) he3
  have hee := (tendsto_order.mp herr).2 (ε/3) he3
  obtain ⟨N, hNr, hNe⟩ := (hre.and hee).exists
  have hδ := saddleCutoffLow_pos N
  have hδR := saddleCutoffHigh_gt N
  have hk : Continuous (empiricalSaddleKernel w) := by
    unfold empiricalSaddleKernel
    fun_prop (disch := intro u; positivity)
  have hmid := h.tendsto_setIntegral_empirical_compact_density hδ hδR
    (empiricalSaddleKernel w) hk.continuousOn
  have hmide := (Metric.tendsto_nhds.mp hmid) (ε/3) he3
  filter_upwards [hc, hd, h.eventually_relaxationLength_bounds, hmide] with T hcT hdT hT hmT
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have htr := saddleIntegral_truncation_error (empiricalPositiveRootMeasure a T) hw hC hD hδ hδR
    (h.integrable_empiricalPositiveRootMeasure_saddle hL hT.2.1 w)
    (empiricalPositiveRootMeasure_Iic_zero h.1 hL) (hcT _ hδ)
    (hdT _ (hδ.trans hδR))
  simp only [dist_eq_norm, smul_eq_mul] at hmT hNr ⊢
  have ht := norm_add_le
    ((∫ u, empiricalSaddleKernel w u ∂empiricalPositiveRootMeasure a T) -
      ∫ u in Ioc (saddleCutoffLow N) (saddleCutoffHigh N), empiricalSaddleKernel w u ∂empiricalPositiveRootMeasure a T)
    ((∫ u in Ioc (saddleCutoffLow N) (saddleCutoffHigh N), empiricalSaddleKernel w u ∂empiricalPositiveRootMeasure a T) -
      ∫ u in Ioi 0, (q*u^(q-1))*empiricalSaddleKernel w u)
  have ht' := norm_sub_le_norm_sub_add_norm_sub
    (∫ u in Ioc (saddleCutoffLow N) (saddleCutoffHigh N), empiricalSaddleKernel w u ∂empiricalPositiveRootMeasure a T)
    (∫ u in Ioc (saddleCutoffLow N) (saddleCutoffHigh N), (q*u^(q-1))*empiricalSaddleKernel w u)
    (∫ u in Ioi 0, (q*u^(q-1))*empiricalSaddleKernel w u)
  rw [sub_add_sub_cancel] at ht
  linarith only [ht, ht', htr, hmT, hNr, hNe]

/-- The actual empirical saddle limit, including the evaluated real beta
constant. This discharges the analytic premise in `RelaxationExactSaddle`. -/
theorem PowerCounting.saddleIntegralLimit {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : RelaxationSaddleIntegralLimit a q := by
  intro w hw
  have hh := h.tendsto_integral_empirical_saddleProfile hw
  simpa only [empiricalSaddleKernel, integral_powerCounting_saddleProfile h.2.1 h.2.2.1 hw,
    limitingSaddleQ] using hh

/-- Equation (7.23)'s pointwise limiting saddle equation for both choices
of the central atom, with no empirical-integral premise remaining. -/
theorem PowerCounting.saddlePointwiseLimit {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (ε : Bool) : RelaxationSaddlePointwiseLimit a ε q :=
  h.saddlePointwiseLimit_of_empiricalIntegralLimit h.saddleIntegralLimit ε

/-- The existence and uniqueness part of Lemma 7.6, with its analytic
convergence input now discharged from the power-counting hypotheses. -/
theorem PowerCounting.eventually_existsUnique_exactSaddle_unconditional
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop, ∃! w : ℝ, 0 < w ∧ relaxationSaddleQ a ε T w = 1 :=
  h.eventually_existsUnique_exactSaddle ε (h.saddlePointwiseLimit ε)

/-- The exact saddle height tends to the source's `u_q`. -/
theorem PowerCounting.tendsto_exactSaddle_unconditional
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    Tendsto (relaxationExactSaddle a ε) atTop (𝓝 (limitingSaddleHeight q)) :=
  h.tendsto_exactSaddle ε (h.saddlePointwiseLimit ε)

/-- Equation (7.25), with the exact displayed lower and upper heights. -/
theorem PowerCounting.eventually_exactSaddle_bounds_unconditional
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool) :
    ∀ᶠ T : ℝ in atTop, limitingSaddleHeight q / 2 < relaxationExactSaddle a ε T ∧
      relaxationExactSaddle a ε T < 3 * limitingSaddleHeight q / 2 :=
  h.eventually_exactSaddle_bounds ε (h.saddlePointwiseLimit ε)

end InfiniteDyson
