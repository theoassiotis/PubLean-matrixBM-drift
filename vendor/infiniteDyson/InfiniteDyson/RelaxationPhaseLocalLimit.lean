module

public import InfiniteDyson.RelaxationCompactLogTails
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Cauchy

/-! Local uniform existence of the complex phase limit in Lemma 7.5 of
Assiotis–Li, arXiv:2609.26386v1, before evaluation of the limiting integral.
The limit is used for the phase geometry in §7.6. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

private theorem isOpen_offReal : IsOpen {z : ℂ | z.im ≠ 0} :=
  isOpen_ne_fun Complex.continuous_im continuous_const

/-- The compact empirical integral and its two uniform errors make the
actual phases uniformly Cauchy on each compact off the real axis. -/
theorem PowerCounting.uniformCauchySeqOn_relaxationLogPhase
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool)
    {K : Set ℂ} (hK : IsCompact K) (hOff : ∀ z ∈ K, z.im ≠ 0) :
    UniformCauchySeqOn (relaxationLogPhase a origin) atTop K := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hQuarter : 0 < ε / 4 := by positivity
  obtain ⟨δ, R, hδ, _, hδR, hTruncate⟩ :=
    h.exists_relaxationLogPart_uniform_truncation origin hK hOff (ε / 4) hQuarter
  let central (z : ℂ) := ∫ u in Ioc δ R, (q * u ^ (q - 1)) • compactRootLog z u
  have hCentral := Metric.tendstoUniformlyOn_iff.mp
    (h.tendstoUniformlyOn_compactRootLog hδ hδR hK hOff) (ε / 4) hQuarter
  have hApprox : ∀ᶠ T in atTop, ∀ z ∈ K,
      dist (relaxationLogPart a origin T z) (central z) < ε / 2 := by
    filter_upwards [hTruncate, hCentral] with T hT hCT z hz
    have h₁ : dist (relaxationLogPart a origin T z)
        (∫ u in Ioc δ R, compactRootLog z u ∂empiricalPositiveRootMeasure a T) < ε / 4 :=
      by simpa only [dist_eq_norm, compactRootLog] using hT z hz
    have h₂ : dist (∫ u in Ioc δ R, compactRootLog z u ∂empiricalPositiveRootMeasure a T)
        (central z) < ε / 4 := by simpa only [dist_comm] using hCT z hz
    apply (dist_triangle _ (∫ u in Ioc δ R, compactRootLog z u ∂empiricalPositiveRootMeasure a T) _).trans_lt
    linarith only [h₁, h₂]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hApprox
  refine ⟨T₀, fun T hT U hU z hz => ?_⟩
  have hTz := hT₀ T hT z hz
  have hUz := hT₀ U hU z hz
  rw [show dist (relaxationLogPhase a origin T z) (relaxationLogPhase a origin U z) =
      dist (relaxationLogPart a origin T z) (relaxationLogPart a origin U z) by
    simp only [dist_eq_norm, relaxationLogPart]
    congr 1
    ring]
  exact (dist_triangle_right _ _ (central z)).trans_lt (by linarith only [hTz, hUz])

/-- The pointwise limit of the actual full phase is also its locally
uniform limit off the real axis. Evaluation of this limit is separate. -/
theorem PowerCounting.tendstoLocallyUniformlyOn_relaxationLogPhase_limit
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) :
    TendstoLocallyUniformlyOn (relaxationLogPhase a origin)
      (fun z => limUnder atTop fun T => relaxationLogPhase a origin T z) atTop
      {z : ℂ | z.im ≠ 0} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_offReal]
  intro K hSubset hK
  have hCauchy := h.uniformCauchySeqOn_relaxationLogPhase origin hK hSubset
  apply hCauchy.tendstoUniformlyOn_of_tendsto
  intro z hz
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hz)
  rw [hv.limUnder_eq]
  exact hv

/-- Every finite-time phase at a positive spatial scale is holomorphic
off the real axis, with the principal branches from the root product. -/
theorem PowerCounting.differentiableOn_relaxationLogPhase
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool)
    {T : ℝ} (hT : 0 < relaxationLength a T) :
    DifferentiableOn ℂ (relaxationLogPhase a origin T) {z : ℂ | z.im ≠ 0} := by
  let b (j : ℕ) := a (j + 1) / relaxationLength a T
  have hb (j : ℕ) : 0 < b j := div_pos (h.1.1 _ (Nat.succ_pos j)) hT
  have hInfinity : Tendsto b atTop atTop :=
    (h.1.2.2.comp (tendsto_add_atTop_nat 1)).atTop_div_const hT
  have hTerm (j : ℕ) : DifferentiableOn ℂ (fun w => compactRootLog w (b j))
      {z : ℂ | z.im ≠ 0} := by
    intro w hw
    have hp : DifferentiableAt ℂ (fun w : ℂ => 1 - w ^ 2 / (b j : ℂ) ^ 2) w := by fun_prop
    exact (hp.clog (rootLogArgument_mem_slitPlane hw (hb j))).differentiableWithinAt
  have hSeries : DifferentiableOn ℂ (reciprocalRootLogSeries b) {z : ℂ | z.im ≠ 0} := by
    intro z hz
    obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp isOpen_offReal z hz
    let K := Metric.closedBall z (r / 2)
    let M := ‖z‖ + r
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hK : K ⊆ {w : ℂ | w.im ≠ 0} := by
      intro w hw
      exact hR (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
    have hNorm (w : ℂ) (hw : w ∈ K) : ‖w‖ ≤ M := by
      have hdist : ‖w - z‖ ≤ r / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
      dsimp only [M]
      exact (norm_le_norm_sub_add w z).trans (by linarith)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hInfinity.eventually_ge_atTop (2 * M))
    have hBound (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ w ∈ K, ‖compactRootLog w (b j)‖ ≤ A := by
      have hc := (hTerm j).continuousOn.mono hK |>.norm
      have hKcompact : IsCompact K := isCompact_closedBall z (r / 2)
      obtain ⟨w, _, hmax⟩ := hKcompact.exists_isMaxOn
        ⟨z, Metric.mem_closedBall_self (by positivity)⟩ hc
      exact ⟨_, norm_nonneg _, hmax⟩
    choose A hA hBoundA using hBound
    let bound (j : ℕ) := 2 * M ^ 2 * (b j)⁻¹ ^ 2 + if j < J then A j else 0
    have hSummable : Summable bound :=
      (h.summable_inverseSquare_rescaledRoots T).mul_left _ |>.add
        (summable_of_ne_finset_zero (s := Finset.range J) fun j hj =>
          ite_eq_right (fun hj' => hj (Finset.mem_range.mpr hj')))
    have hdiff : DifferentiableOn ℂ (reciprocalRootLogSeries b) (Metric.ball z (r / 2)) := by
      apply Complex.differentiableOn_tsum_of_summable_norm hSummable
        (fun j => (hTerm j).mono (Metric.ball_subset_closedBall.trans hK)) Metric.isOpen_ball
      intro j w hw
      have hwK : w ∈ K := Metric.ball_subset_closedBall hw
      by_cases hj : j < J
      · apply (hBoundA j w hwK).trans
        simp only [bound, ite_eq_left hj]
        exact le_add_of_nonneg_left (by positivity)
      · simpa only [bound, ite_eq_right hj, add_zero, compactRootLog] using
          rootLog_norm_bound_at_infinity hM (hb j) (hNorm w hwK) (hJ j (le_of_not_gt hj))
    exact (hdiff.differentiableAt (Metric.ball_mem_nhds z (half_pos hr))).differentiableWithinAt
  intro z hz
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 / 2) z := by fun_prop
  have hl := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inr hz))).differentiableAt
  have hs := hSeries.differentiableAt (isOpen_offReal.mem_nhds hz)
  exact (hp.add (((hl.const_mul _).add hs).div_const _)).differentiableWithinAt

/-- The actual complex derivative families of every fixed order converge locally
uniformly to the derivatives of the locally uniform phase limit. -/
theorem PowerCounting.tendstoLocallyUniformlyOn_deriv_relaxationLogPhase_limit
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun T => deriv^[k] (relaxationLogPhase a origin T))
      (deriv^[k] (fun z => limUnder atTop fun T => relaxationLogPhase a origin T z)) atTop
      {z : ℂ | z.im ≠ 0} := by
  have hDiff : ∀ᶠ T in atTop, DifferentiableOn ℂ (relaxationLogPhase a origin T) {z | z.im ≠ 0} := by
    filter_upwards [h.eventually_relaxationLength_bounds] with T hT
    exact h.differentiableOn_relaxationLogPhase origin ((h.1.1 _ hT.2.1).trans_le hT.2.2.1)
  have hIter : ∀ k : ℕ, ∀ᶠ T in atTop,
      DifferentiableOn ℂ (deriv^[k] (relaxationLogPhase a origin T)) {z | z.im ≠ 0} := by
    intro k
    induction k with
    | zero => exact hDiff
    | succ k hk =>
      filter_upwards [hk] with T hT
      simpa only [Function.iterate_succ_apply'] using hT.deriv isOpen_offReal
  induction k with
  | zero => exact h.tendstoLocallyUniformlyOn_relaxationLogPhase_limit origin
  | succ k hk =>
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hk.deriv (hIter k) isOpen_offReal

/-- The derivative of the limiting phase on both imaginary rays is
already evaluated by the source's real beta integral. -/
theorem PowerCounting.deriv_relaxationLogPhase_limit_imaginary
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (origin : Bool)
    {w : ℝ} (hw : w ≠ 0) :
    deriv (fun z => limUnder atTop fun T => relaxationLogPhase a origin T z)
        (Complex.I * (w : ℂ)) =
      (Complex.I * (w : ℂ)) * (1 - (limitingSaddleQ q |w| : ℂ)) := by
  have hz : Complex.I * (w : ℂ) ∈ {z : ℂ | z.im ≠ 0} := by simpa using hw
  have hLocal := (h.tendstoLocallyUniformlyOn_deriv_relaxationLogPhase_limit origin 1).tendsto_at hz
  simp only [Function.iterate_one] at hLocal
  have hQ : Tendsto (fun T => relaxationSaddleQ a origin T w) atTop
      (𝓝 (limitingSaddleQ q |w|)) := by
    simpa only [relaxationSaddleQ, positiveSaddleQ, reciprocalSquareSaddleSeries, sq_abs] using
      h.saddlePointwiseLimit origin |w| (abs_pos.mpr hw)
  have hCast : Tendsto (fun T => (relaxationSaddleQ a origin T w : ℂ)) atTop
      (𝓝 (limitingSaddleQ q |w| : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hQ
  have hSub : Tendsto (fun T => 1 - (relaxationSaddleQ a origin T w : ℂ)) atTop
      (𝓝 (1 - (limitingSaddleQ q |w| : ℂ))) := tendsto_const_nhds.sub hCast
  apply tendsto_nhds_unique hLocal
  apply (hSub.const_mul (Complex.I * (w : ℂ))).congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  exact (h.hasDerivAt_relaxationLogPhase_imaginary origin
    ((h.1.1 _ hT.2.1).trans_le hT.2.2.1) hw).deriv.symm

end InfiniteDyson
