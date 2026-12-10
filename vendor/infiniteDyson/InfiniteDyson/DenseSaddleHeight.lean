module

public import InfiniteDyson.DenseSaddleTruncations
public import InfiniteDyson.RelaxationExactSaddle

/-! The positive height of the finite dense saddle. The exact counting
range and the two uniform height estimates are those of Lemma 5.6 in
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

theorem denseRadialResolvent_two (v r : ℝ) :
    denseRadialResolvent 2 v r = (r ^ 2 + v ^ 2)⁻¹ := by
  unfold denseRadialResolvent
  rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- Each root at distance at most the height contributes at least
`1 / (2*v²)` to the finite saddle resolvent. -/
theorem denseSaddleResolvent_two_ge_count (a : ℕ → ℝ) (N : ℕ) (u : ℝ)
    {v : ℝ} (hv : 0 < v) :
    (densePairRoots a N (Icc (u - v) (u + v))).toReal / (2 * v ^ 2) ≤
      denseSaddleResolvent a N 2 u v := by
  let μ := (densePairRoots a N).map (fun x => |u - x|)
  let c := (2 * v ^ 2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
  have hM := lintegral_densePairRoots_radial a N 2 u v
  change (∫⁻ r in Ici 0, ENNReal.ofReal (denseRadialResolvent 2 v r) ∂μ) = _ at hM
  have hPoint (r : ℝ) : (Icc (0 : ℝ) v).indicator (fun _ => ENNReal.ofReal c) r ≤
      (Ici 0).indicator (fun r => ENNReal.ofReal (denseRadialResolvent 2 v r)) r := by
    by_cases hr : r ∈ Icc (0 : ℝ) v
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show r ∈ Ici 0 from hr.1)]
      apply ENNReal.ofReal_le_ofReal
      rw [denseRadialResolvent_two]
      have hsq := pow_le_pow_left₀ hr.1 hr.2 2
      exact (inv_le_inv₀ (by positivity : 0 < 2 * v ^ 2) (by positivity : 0 < r ^ 2 + v ^ 2)).2
        (by nlinarith only [hsq])
    · rw [Set.indicator_of_notMem hr]
      exact bot_le
  have hi := lintegral_mono (μ := μ) hPoint
  rw [lintegral_indicator_const measurableSet_Icc, lintegral_indicator measurableSet_Ici, hM] at hi
  have hMap : Measurable (fun x : ℝ => |u - x|) := by fun_prop
  have hSet : (fun x : ℝ => |u - x|) ⁻¹' Icc (0 : ℝ) v = Icc (u - v) (u + v) := by
    ext x
    simp only [mem_preimage, mem_Icc, abs_nonneg, true_and, abs_le]
    constructor <;> intro hx <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hμ : μ (Icc 0 v) = densePairRoots a N (Icc (u - v) (u + v)) := by
    dsimp only [μ]
    rw [Measure.map_apply hMap measurableSet_Icc, hSet]
  have hFin : IsFiniteMeasure (densePairRoots a N) := by unfold densePairRoots; infer_instance
  have hmass : densePairRoots a N (Icc (u - v) (u + v)) ≠ ⊤ := measure_ne_top _ _
  rw [hμ, ← ENNReal.ofReal_toReal hmass, ← ENNReal.ofReal_mul hc] at hi
  have hsum : 0 ≤ denseSaddleResolvent a N 2 u v := by
    unfold denseSaddleResolvent
    simp only [denseRadialResolvent_two]
    positivity
  simpa only [c, div_eq_mul_inv, mul_comm (2 * v ^ 2)⁻¹] using (ENNReal.ofReal_le_ofReal_iff hsum).mp hi

theorem continuousOn_denseSaddleResolvent_two (a : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    ContinuousOn (denseSaddleResolvent a N 2 u) (Ioi 0) := by
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  apply continuousOn_finsetSum
  intro j _
  have hpos (b : ℝ) (v : ℝ) (hv : v ∈ Ioi 0) : b ^ 2 + v ^ 2 ≠ 0 := by
    have hp : 0 < v := hv
    positivity
  exact ((continuousOn_const.add (continuous_id.pow 2).continuousOn).inv₀ (hpos (u - a (j + 1)))).add
    ((continuousOn_const.add (continuous_id.pow 2).continuousOn).inv₀ (hpos (u + a (j + 1))))

theorem strictAntiOn_denseSaddleResolvent_two (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    StrictAntiOn (denseSaddleResolvent a N 2 u) (Ioi 0) := by
  intro v hv w _ hvw
  have hvp : 0 < v := hv
  have hww : 0 < w := hvp.trans hvw
  have hterm (b : ℝ) : (b ^ 2 + w ^ 2)⁻¹ < (b ^ 2 + v ^ 2)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2
      (add_lt_add_right (pow_lt_pow_left₀ hvw hvp.le two_ne_zero) _)
  unfold denseSaddleResolvent
  simp only [denseRadialResolvent_two]
  refine Finset.sum_lt_sum_of_nonempty ?_ (fun j _ => add_lt_add (hterm _) (hterm _))
  exact ⟨0, Finset.mem_range.mpr hN⟩

private theorem eventually_denseSaddle_window_scales {q C₀ l r : ℝ}
    (hq : 1 < q) (hq₂ : q < 2) (hl : 0 < l) :
    ∀ᶠ u : ℝ in atTop, 0 < u ∧ 1 ≤ l * u ^ (q - 1) ∧
      C₀ * u ^ (1 - q) ≤ l * u ^ (q - 1) ∧ r * u ^ (q - 1) ≤ u / 4 := by
  let θ := q - 1
  have hθ : 0 < θ := sub_pos.mpr hq
  have hθ₁ : θ < 1 := by dsimp only [θ]; linarith
  have hLow : Tendsto (fun u : ℝ => l * u ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).const_mul_atTop hl
  have hScale : Tendsto (fun u : ℝ => C₀ * u ^ (1 - q)) atTop (𝓝 0) := by
    have he : 1 - q = -θ := by dsimp only [θ]; ring
    simpa only [he, mul_zero] using (tendsto_rpow_neg_atTop hθ).const_mul C₀
  have hRatio : Tendsto (fun u : ℝ => r * u ^ (θ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)).const_mul r
  filter_upwards [eventually_gt_atTop (0 : ℝ), hScale.eventually_lt_const zero_lt_one,
    hLow.eventually_gt_atTop 1, hRatio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with u hu hSm hLg hRatio
  refine ⟨hu, hLg.le, hSm.le.trans hLg.le, ?_⟩
  have h := mul_le_mul_of_nonneg_right hRatio.le hu.le
  have he : u ^ (θ - 1) * u = u ^ θ := by
    calc
      _ = u ^ (θ - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu, sub_add_cancel]
  rw [mul_assoc, he] at h
  linarith

/-- A finite density lower bound at the low test height, independent of
the cutoff. Testing the source count inequality at this height proves
both existence of a crossing and the correct lower order. -/
private theorem eventually_denseSaddle_low_bracket {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hc₀ : 0 < c₀) (ht : 0 < t)
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ r → r ≤ u / 4 →
      c₀ * r * u ^ (q - 1) ≤ (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ u in atTop, ∀ N : ℕ, 1 ≤ N → u ≤ a N / 4 →
      1 < t * denseSaddleResolvent a N 2 u (l * u ^ (q - 1)) := by
  let l := t * c₀ / 4
  have hl : 0 < l := by dsimp only [l]; positivity
  refine ⟨l, hl, ?_⟩
  filter_upwards [eventually_ge_atTop U₀, eventually_denseSaddle_window_scales
    (C₀ := C₀) (r := l) hq hq₂ hl] with u hU ⟨hu, hLg, hC₀, hvr⟩ N hN huN
  let v := l * u ^ (q - 1)
  have hv : 0 < v := zero_lt_one.trans_le hLg
  have hCount := hLower u v hU hC₀ hvr
  rw [hξ, ← densePairRoots_apply_eq_source_of_saddle_window ha origin hN hu huN hvr] at hCount
  have h := (div_le_div_of_nonneg_right hCount (by positivity : 0 ≤ 2 * v ^ 2)).trans
    (denseSaddleResolvent_two_ge_count a N u hv)
  have hvEq : v = l * u ^ (q - 1) := rfl
  have hTerm : c₀ * v * u ^ (q - 1) / (2 * v ^ 2) = c₀ / (2 * l) := by
    have hPow : u ^ (q - 1) = v / l := (eq_div_iff hl.ne').mpr (by rw [hvEq, mul_comm])
    rw [hPow]
    field_simp [hv.ne']
  rw [hTerm] at h
  have h2 : t * (c₀ / (2 * l)) = 2 := by
    dsimp only [l]
    field_simp
    ring
  have htwo := mul_le_mul_of_nonneg_left h ht.le
  rw [h2] at htwo
  exact one_lt_two.trans_le htwo

/-- Lemma 5.6. The positive saddle exists and is unique in the source
range. Its two height bounds are uniform in the finite pair cutoff. -/
theorem exists_denseSaddleHeight_bracket {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C C₀ c₀ U₀ t : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hC : 0 < C) (hc₀ : 0 < c₀) (ht : 0 < t)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q))
    (hLower : ∀ u r : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ r → r ≤ u / 4 →
      c₀ * r * u ^ (q - 1) ≤ (ξ.mass (Icc (u - r) (u + r) ∩ Ioi 0)).toReal) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ ∀ᶠ u in atTop, ∀ N : ℕ, 1 ≤ N → u ≤ a N / 4 →
      ∃ v : ℝ, l * u ^ (q - 1) ≤ v ∧ v ≤ r * u ^ (q - 1) ∧ 0 < v ∧
        t * denseSaddleResolvent a N 2 u v = 1 ∧
        ∀ w : ℝ, 0 < w → t * denseSaddleResolvent a N 2 u w = 1 → w = v := by
  obtain ⟨l, hl, hLow⟩ := eventually_denseSaddle_low_bracket ha hξ hq hq₂ hc₀ ht hLower
  obtain ⟨K, hK, hUpper⟩ := exists_denseSaddleResolvent_bound hξ hq hq₂ hC hUpper
  let θ := q - 1
  let D : ℝ := (2 : ℝ) ^ θ
  let r := max (l + 1) (4 * (t * K) * D)
  have hθ : 0 < θ := sub_pos.mpr hq
  have hlr : l < r := (lt_add_of_pos_right l zero_lt_one).trans_le (le_max_left _ _)
  have hr : 0 < r := hl.trans hlr
  have hR : Tendsto (fun u : ℝ => r * u ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).const_mul_atTop hr
  have hDecay : Tendsto (fun v : ℝ => t * K * (v ^ (-(2 : ℝ)) + v ^ (q - 2))) atTop (𝓝 0) := by
    have hSum := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).add
      (tendsto_rpow_neg_atTop (sub_pos.mpr hq₂))
    simpa only [neg_sub, add_zero, mul_zero] using hSum.const_mul (t * K)
  refine ⟨l, r, hl, hlr, ?_⟩
  filter_upwards [hLow, eventually_ge_atTop (1 : ℝ),
    (hDecay.comp hR).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with u hLow hu huDecay N hN huN
  have huPos : 0 < u := zero_lt_one.trans_le hu
  have hPow : 0 < u ^ θ := Real.rpow_pos_of_pos huPos _
  let vₗ := l * u ^ θ
  let vᵣ := r * u ^ θ
  have hLeft : 0 < vₗ := mul_pos hl hPow
  have hRight : 0 < vᵣ := mul_pos hr hPow
  have hOrder : vₗ ≤ vᵣ := mul_le_mul_of_nonneg_right hlr.le hPow.le
  have huPow : (1 + u) ^ θ ≤ D * u ^ θ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) huPos.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
  have hMid : t * K * ((1 + u) ^ θ * vᵣ ^ (1 - (2 : ℝ))) ≤ 1 / 4 := by
    rw [show 1 - (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv, ← mul_div_assoc]
    apply (div_le_iff₀ hRight).mpr
    have hPre := mul_le_mul_of_nonneg_left huPow (mul_nonneg ht.le hK.le)
    have hRBound : 4 * (t * K) * D ≤ r := le_max_right _ _
    have hScaled := mul_le_mul_of_nonneg_right hRBound hPow.le
    dsimp only [vᵣ]
    nlinarith only [hPre, hScaled]
  have hUpperBracket : t * denseSaddleResolvent a N 2 u vᵣ < 1 := by
    have h := mul_le_mul_of_nonneg_left (hUpper N u vᵣ huPos.le hRight) ht.le
    change t * K * (vᵣ ^ (-(2 : ℝ)) + vᵣ ^ (q - 2)) < 1 / 2 at huDecay
    dsimp only [θ] at hMid
    refine h.trans_lt ?_
    rw [← mul_assoc, add_right_comm, mul_add]
    exact (add_lt_add_of_lt_of_le huDecay hMid).trans (by norm_num)
  let f := fun v => t * denseSaddleResolvent a N 2 u v
  have hCont : ContinuousOn f (Icc vₗ vᵣ) :=
    ((continuousOn_denseSaddleResolvent_two a N u).const_mul t).mono
      (fun v hv => hLeft.trans_le hv.1)
  have hBetween : (1 : ℝ) ∈ Icc (f vᵣ) (f vₗ) := ⟨hUpperBracket.le, (hLow N hN huN).le⟩
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hOrder hCont hBetween
  have hvPos : 0 < v := hLeft.trans_le hv.1
  have hAnti : StrictAntiOn f (Ioi 0) := fun v hv w hw hvw =>
    mul_lt_mul_of_pos_left (strictAntiOn_denseSaddleResolvent_two a hN u hv hw hvw) ht
  exact ⟨v, hv.1, hv.2, hvPos, he, fun w hw hwEq => hAnti.injOn hw hvPos (hwEq.trans he.symm)⟩

/-- Equation (5.14) for every height in the uniform bracket. The
second conclusion is the close-root count used in Lemmas 5.7 and 5.10. -/
theorem eventually_denseSaddle_window_count {ξ : Configuration} {a : ℕ → ℝ}
    {origin : Bool} {q C₀ c₀ U₀ l r : ℝ} (ha : PositiveRootSequence a)
    (hξ : ξ.mass = symmetricRootMeasure origin a) (hq : 1 < q) (hq₂ : q < 2)
    (hc : 0 < c₀) (hl : 0 < l) (hr : 0 < r)
    (hLower : ∀ u s : ℝ, U₀ ≤ u → C₀ * u ^ (1 - q) ≤ s → s ≤ u / 4 →
      c₀ * s * u ^ (q - 1) ≤ (ξ.mass (Icc (u - s) (u + s) ∩ Ioi 0)).toReal) :
    ∀ᶠ u in atTop, ∀ N : ℕ, 1 ≤ N → u ≤ a N / 4 →
      ∀ v : ℝ, l * u ^ (q - 1) ≤ v → v ≤ r * u ^ (q - 1) →
        c₀ * v * u ^ (q - 1) ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal ∧
        (c₀ / r) * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal := by
  filter_upwards [eventually_ge_atTop U₀, eventually_denseSaddle_window_scales
    (C₀ := C₀) (r := r) hq hq₂ hl] with u hU ⟨hu, hLg, hC, hR⟩ N hN huN v hvₗ hvᵣ
  have hv : 0 < v := zero_lt_one.trans_le (hLg.trans hvₗ)
  have hvr : v ≤ u / 4 := hvᵣ.trans hR
  have hCount := hLower u v hU (hC.trans hvₗ) hvr
  rw [hξ, ← densePairRoots_apply_eq_source_of_saddle_window ha origin hN hu huN hvr] at hCount
  refine ⟨hCount, le_trans ?_ hCount⟩
  have hScaled := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hvᵣ)) (mul_nonneg hc.le hv.le)
  calc
    c₀ / r * v ^ 2 = c₀ * v * (v / r) := by ring
    _ ≤ _ := hScaled

end InfiniteDyson
