module

public import InfiniteDyson.BesselGapConstruction
public import InfiniteDyson.BesselGapComparison
public import InfiniteDyson.BrownianPrefixExponential

/-! Deterministic compact-prefix bounds and moments of the constructed
zero-start reciprocal-drift comparison processes. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace InfiniteDyson
noncomputable section

/-- A reciprocal-drift path is bounded by twice its driver maximum plus
the deterministic square-root drift scale. The argument differentiates
the squared positive part of the integrated drift minus the driver bound. -/
theorem NonnegativeReciprocalPath.le_two_prefixAbs_add_sqrt
    {β : ℝ} {G Q : Time → ℝ} (hQ : NonnegativeReciprocalPath β G Q)
    (hβ : 0 ≤ β) (hG : Continuous G) (hpos : ∀ t, 0 < t → 0 < Q t)
    (T : Time) {t : Time} (ht : t ≤ T) :
    Q t ≤ 2 * compactPrefixAbs G T + Real.sqrt (2 * β * (T : ℝ)) := by
  let M := compactPrefixAbs G T
  have hM : 0 ≤ M := compactPrefixAbs_nonneg hG T
  have hG0 : G 0 = 0 := by
    have hh := (hQ.2.2.2 0).2.1
    simpa only [hQ.2.2.1, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero] using hh.symm
  let A : ℝ → ℝ := fun r => Q r.toNNReal - G r.toNNReal
  let d : ℝ → ℝ := fun r => β * (Q r.toNNReal)⁻¹
  let E : ℝ → ℝ := fun r => max (A r - M) 0 ^ 2 - 2 * β * r
  have hAc : Continuous A := (hQ.1.comp continuous_real_toNNReal).sub (hG.comp continuous_real_toNNReal)
  have hEc : Continuous E := ((hAc.sub continuous_const).max continuous_const).pow 2 |>.sub
    (continuous_const.mul continuous_id)
  have hAd (r : ℝ) (hr : 0 < r) : HasDerivAt A (d r) r := by
    let f : ℝ → ℝ := fun u => (Q u.toNNReal)⁻¹
    have hi : IntervalIntegrable f volume 0 r := by
      simpa only [f, Real.coe_toNNReal r hr.le] using (hQ.2.2.2 r.toNNReal).1
    have hm : Measurable f := (hQ.1.comp continuous_real_toNNReal).measurable.inv
    have hc : ContinuousAt f r :=
      (hQ.1.comp continuous_real_toNNReal).continuousAt.inv₀
        (ne_of_gt (hpos r.toNNReal (Real.toNNReal_pos.mpr hr)))
    have hh := (intervalIntegral.integral_hasDerivAt_right hi
      hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc).const_mul β
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with u hu
    have he := (hQ.2.2.2 u.toNNReal).2.1
    rw [Real.coe_toNNReal u hu.le] at he
    dsimp only [A]
    linarith
  have hEd (r : ℝ) (hr : 0 < r) :
      HasDerivAt E (2 * max (A r - M) 0 * d r - 2 * β) r := by
    convert! (((hasDerivAt_max_zero_sq (A r - M)).comp r ((hAd r hr).sub_const M)).sub
      ((hasDerivAt_id r).const_mul (2 * β))) using 1
    simp
  have hanti : AntitoneOn E (Icc 0 (T : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hEc.continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      exact (hEd r hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hEd r hr.1).deriv]
      have hrt : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
      have hq : 0 < Q r.toNNReal := hpos _ (Real.toNNReal_pos.mpr hr.1)
      by_cases hd : 0 < A r - M
      · have hGbound := le_compactPrefixAbs hG hrt
        have hDq : max (A r - M) 0 ≤ Q r.toNNReal := by
          rw [max_eq_left hd.le]
          dsimp only [A, M] at *
          linarith [neg_le_abs (G r.toNNReal)]
        have hratio := mul_le_mul_of_nonneg_right hDq (inv_nonneg.mpr hq.le)
        rw [mul_inv_cancel₀ hq.ne'] at hratio
        have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * β by positivity)
        dsimp only [d]
        nlinarith
      · rw [max_eq_right (le_of_not_gt hd), mul_zero, zero_mul]
        linarith
  have hE0 : E 0 = 0 := by
    simp only [E, A, Real.toNNReal_zero, hQ.2.2.1, hG0, sub_self,
      zero_sub, max_eq_right (neg_nonpos.mpr hM), zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hEt : E (t : ℝ) ≤ 0 := by
    simpa only [hE0] using hanti
      (show (0 : ℝ) ∈ Icc 0 (T : ℝ) from ⟨le_rfl, T.coe_nonneg⟩)
      (show (t : ℝ) ∈ Icc 0 (T : ℝ) from ⟨t.coe_nonneg, ht⟩) t.coe_nonneg
  have hscale : 0 ≤ 2 * β * (T : ℝ) := by positivity
  have hmaxSq : max (A (t : ℝ) - M) 0 ^ 2 ≤ 2 * β * (T : ℝ) := by
    dsimp only [E] at hEt
    have hh := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) (show 0 ≤ 2 * β by positivity)
    linarith
  have hmax : max (A (t : ℝ) - M) 0 ≤ Real.sqrt (2 * β * (T : ℝ)) := by
    have hs := Real.sq_sqrt hscale
    nlinarith [Real.sqrt_nonneg (2 * β * (T : ℝ)), le_max_right (A (t : ℝ) - M) 0]
  have hGb := le_compactPrefixAbs hG ht
  have hAm := le_max_left (A (t : ℝ) - M) 0
  dsimp only [A, M] at *
  rw [Real.toNNReal_coe] at hmax hAm
  linarith [le_abs_self (G t)]

theorem compactPrefixAbs_sub_le {f g : Time → ℝ} (hf : Continuous f) (hg : Continuous g)
    (T : Time) :
    compactPrefixAbs (fun t => f t - g t) T ≤ compactPrefixAbs f T + compactPrefixAbs g T := by
  obtain ⟨t, ht, he⟩ := compactPrefixAbs_attained (hf.sub hg) T
  change compactPrefixAbs (f - g) T ≤ _
  rw [he]
  change |f t - g t| ≤ _
  exact (abs_sub _ _).trans (add_le_add (le_compactPrefixAbs hf ht) (le_compactPrefixAbs hg ht))

theorem NonnegativeReciprocalPath.compactPrefixAbs_le
    {β : ℝ} {G Q : Time → ℝ} (hQ : NonnegativeReciprocalPath β G Q)
    (hβ : 0 ≤ β) (hG : Continuous G) (hpos : ∀ t, 0 < t → 0 < Q t) (T : Time) :
    compactPrefixAbs Q T ≤ 2 * compactPrefixAbs G T + Real.sqrt (2 * β * (T : ℝ)) := by
  obtain ⟨t, ht, he⟩ := compactPrefixAbs_attained hQ.1 T
  rw [he, abs_of_nonneg (hQ.2.1 t)]
  exact hQ.le_two_prefixAbs_add_sqrt hβ hG hpos T ht

/-- The source's compact Bessel supremum agrees with the absolute-prefix
maximum because the actual Bessel path is nonnegative. -/
theorem besselPrefixSup_zero_eq_compactPrefixAbs {Q : Time → ℝ}
    (hQ : ∀ t, 0 ≤ Q t) (T : Time) : besselPrefixSup Q 0 T = compactPrefixAbs Q T := by
  have he : (fun t => |Q t|) = Q := funext fun t => abs_of_nonneg (hQ t)
  simp only [besselPrefixSup, compactPrefixAbs, he]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem integrable_exp_mul_add_of_double_exponentials {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) (c : ℝ)
    (hXI : Integrable (fun ω => Real.exp ((2 * c) * X ω)) P)
    (hYI : Integrable (fun ω => Real.exp ((2 * c) * Y ω)) P) :
    Integrable (fun ω => Real.exp (c * (X ω + Y ω))) P := by
  have hxm := Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul c)
  have hym := Real.continuous_exp.comp_aestronglyMeasurable (hY.const_mul c)
  have hx2 : MemLp (fun ω => Real.exp (c * X ω)) 2 P := by
    apply (memLp_two_iff_integrable_sq hxm).mpr
    apply hXI.congr
    exact Eventually.of_forall fun ω => by
      change Real.exp ((2 * c) * X ω) = Real.exp (c * X ω) ^ 2
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  have hy2 : MemLp (fun ω => Real.exp (c * Y ω)) 2 P := by
    apply (memLp_two_iff_integrable_sq hym).mpr
    apply hYI.congr
    exact Eventually.of_forall fun ω => by
      change Real.exp ((2 * c) * Y ω) = Real.exp (c * Y ω) ^ 2
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  have hi : Integrable (fun ω => Real.exp (c * X ω) * Real.exp (c * Y ω)) P :=
    memLp_one_iff_integrable.mp (hx2.mul hy2)
  apply hi.congr
  exact Eventually.of_forall fun ω => by
    change Real.exp (c * X ω) * Real.exp (c * Y ω) = Real.exp (c * (X ω + Y ω))
    rw [← Real.exp_add]
    congr 1
    ring

/-- Actual constructed adjacent-noise reciprocal paths have every compact
exponential moment. No moment or Bessel-distribution premise is required. -/
theorem BrownianFamily.integrable_exp_besselPrefix
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 0 ≤ β) (i : ℤ) (Q : Time → Ω → ℝ) (hQa : StronglyAdapted F Q)
    (hQ : ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧ ∀ t, 0 < t → 0 < Q t ω)
    (T : Time) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * compactPrefixAbs (fun t => Q t ω) T)) P := by
  let X := fun ω => compactPrefixAbs (fun t => Q t ω) T
  let Y := fun ω => compactPrefixAbs (fun t => B (i + 1) t ω) T
  let Z := fun ω => compactPrefixAbs (fun t => B i t ω) T
  let k := Real.sqrt (2 * β * (T : ℝ))
  have hXm : AEStronglyMeasurable X P := InfiniteDyson.aestronglyMeasurable_compactPrefixAbs Q
    (fun t => (hQa t).measurable.mono (F.le t) le_rfl) (hQ.mono fun _ h => h.1.1) T
  have hYm := hB.aestronglyMeasurable_compactPrefixAbs (i + 1) T
  have hZm := hB.aestronglyMeasurable_compactPrefixAbs i T
  have hbase := integrable_exp_mul_add_of_double_exponentials hYm hZm (2 * |θ|)
    (hB.integrable_exp_compactPrefixAbs (i + 1) T (2 * (2 * |θ|)))
    (hB.integrable_exp_compactPrefixAbs i T (2 * (2 * |θ|)))
  have hdom : ∀ᵐ ω ∂P, ‖Real.exp (θ * X ω)‖ ≤
      Real.exp ((2 * |θ|) * (Y ω + Z ω)) * Real.exp (|θ| * k) := by
    filter_upwards [hQ, (hB.1 (i + 1)).1.cont, (hB.1 i).1.cont] with ω hq hy hz
    have hx0 : 0 ≤ X ω := compactPrefixAbs_nonneg hq.1.1 T
    have hx := (hq.1.compactPrefixAbs_le hβ (hy.sub hz) hq.2 T).trans
      (add_le_add (mul_le_mul_of_nonneg_left (compactPrefixAbs_sub_le hy hz T)
        (show 0 ≤ (2 : ℝ) by norm_num)) le_rfl)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self θ) hx0
    have h₂ := mul_le_mul_of_nonneg_left hx (abs_nonneg θ)
    dsimp only [X, Y, Z, k] at *
    nlinarith
  exact (hbase.mul_const _).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hXm.const_mul θ)) hdom

/-- The Bessel compact-prefix expectation has an explicit vanishing
square-root-horizon bound, obtained from the actual adjacent Brownian maxima. -/
theorem BrownianFamily.integral_besselPrefix_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 0 ≤ β) (i : ℤ) (Q : Time → Ω → ℝ) (hQa : StronglyAdapted F Q)
    (hQ : ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧ ∀ t, 0 < t → 0 < Q t ω)
    (T : Time) :
    Integrable (fun ω => compactPrefixAbs (fun t => Q t ω) T) P ∧
      (∫ ω, compactPrefixAbs (fun t => Q t ω) T ∂P) ≤
        4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) + Real.sqrt (2 * β * (T : ℝ)) := by
  let X := fun ω => compactPrefixAbs (fun t => Q t ω) T
  let Y := fun ω => compactPrefixAbs (fun t => B (i + 1) t ω) T
  let Z := fun ω => compactPrefixAbs (fun t => B i t ω) T
  let k := Real.sqrt (2 * β * (T : ℝ))
  have hXm : AEStronglyMeasurable X P := InfiniteDyson.aestronglyMeasurable_compactPrefixAbs Q
    (fun t => (hQa t).measurable.mono (F.le t) le_rfl) (hQ.mono fun _ h => h.1.1) T
  obtain ⟨hYi, hYmean⟩ := hB.integral_compactPrefixAbs_le (i + 1) T
  obtain ⟨hZi, hZmean⟩ := hB.integral_compactPrefixAbs_le i T
  change Integrable Y P at hYi
  change Integrable Z P at hZi
  have hDi : Integrable (fun ω => 2 * (Y ω + Z ω) + k) P :=
    ((hYi.add hZi).const_mul 2).add (integrable_const k)
  have hdom : ∀ᵐ ω ∂P, ‖X ω‖ ≤ 2 * (Y ω + Z ω) + k := by
    filter_upwards [hQ, (hB.1 (i + 1)).1.cont, (hB.1 i).1.cont] with ω hq hy hz
    rw [Real.norm_of_nonneg (compactPrefixAbs_nonneg hq.1.1 T)]
    exact (hq.1.compactPrefixAbs_le hβ (hy.sub hz) hq.2 T).trans
      (add_le_add (mul_le_mul_of_nonneg_left (compactPrefixAbs_sub_le hy hz T)
        (show 0 ≤ (2 : ℝ) by norm_num)) le_rfl)
  have hXi := hDi.mono' hXm hdom
  refine ⟨hXi, ?_⟩
  have hh := integral_mono_ae hXi hDi (hdom.mono fun ω h => (le_abs_self (X ω)).trans h)
  have hadd := integral_add ((hYi.add hZi).const_mul 2) (integrable_const k)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_const_mul, integral_add hYi hZi, integral_const] at hh
  simp only [probReal_univ, smul_eq_mul, one_mul] at hh
  dsimp only [X, Y, Z, k] at *
  linarith

theorem BrownianFamily.integral_besselPrefix_tendsto_zero
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 0 ≤ β) (i : ℤ) (Q : Time → Ω → ℝ) (hQa : StronglyAdapted F Q)
    (hQ : ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧ ∀ t, 0 < t → 0 < Q t ω) :
    Tendsto (fun T : Time => ∫ ω, compactPrefixAbs (fun t => Q t ω) T ∂P) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero (fun T => integral_nonneg_of_ae
    (hQ.mono fun ω h => compactPrefixAbs_nonneg h.1.1 T))
    (fun T => (hB.integral_besselPrefix_le hβ i Q hQa hQ T).2)
  have hc : Continuous (fun T : Time => 4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) +
      Real.sqrt (2 * β * (T : ℝ))) := by fun_prop
  simpa only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero] using hc.tendsto (0 : Time)

/-- The checked zero-start construction supplies both the path equation and
all compact-prefix moment conclusions, with no additional stochastic input. -/
theorem exists_zero_bessel_gap_with_prefix_moments
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (i : ℤ) :
    ∃ Q : Time → Ω → ℝ, StronglyAdapted F Q ∧
      (∀ᵐ ω ∂P, NonnegativeReciprocalPath β
        (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧ ∀ t, 0 < t → 0 < Q t ω) ∧
      (∀ T : Time, ∀ θ : ℝ,
        Integrable (fun ω => Real.exp (θ * compactPrefixAbs (fun t => Q t ω) T)) P) ∧
      (∀ T : Time, Integrable (fun ω => compactPrefixAbs (fun t => Q t ω) T) P ∧
        (∫ ω, compactPrefixAbs (fun t => Q t ω) T ∂P) ≤
          4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) + Real.sqrt (2 * β * (T : ℝ))) ∧
      Tendsto (fun T : Time => ∫ ω, compactPrefixAbs (fun t => Q t ω) T ∂P) (𝓝 0) (𝓝 0) := by
  obtain ⟨Q, hQa, hQ⟩ := exists_zero_bessel_gap hB β hβ i
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  exact ⟨Q, hQa, hQ, hB.integrable_exp_besselPrefix hβ0 i Q hQa hQ,
    hB.integral_besselPrefix_le hβ0 i Q hQa hQ,
    hB.integral_besselPrefix_tendsto_zero hβ0 i Q hQa hQ⟩

end
end InfiniteDyson
