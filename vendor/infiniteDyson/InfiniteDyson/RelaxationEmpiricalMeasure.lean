module

public import InfiniteDyson.RelaxationRootCounts
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The empirical positive-root measure in Assiotis–Li, arXiv:2609.26386v1,
§7.4 and Lemma 7.4. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace InfiniteDyson

noncomputable section

/-- The paper's measure `ν_T`, indexed by the positive root labels `j+1`. -/
def empiricalPositiveRootMeasure (a : ℕ → ℝ) (T : ℝ) : Measure ℝ :=
  ((criticalIndex a T : ℝ≥0∞)⁻¹) •
    Measure.sum (fun j : ℕ => Measure.dirac (a (j + 1) / relaxationLength a T))

/-- Identify the sum of Dirac measures with the pushforward of counting measure. -/
theorem map_count_eq_sum_dirac_nat (f : ℕ → ℝ) :
    Measure.map f Measure.count = Measure.sum (fun j : ℕ => Measure.dirac (f j)) := by
  have hf : Measurable f := Measurable.of_discrete
  ext A hA
  rw [Measure.map_apply hf hA, Measure.count, Measure.sum_apply _ (hf hA), Measure.sum_apply _ hA]
  apply tsum_congr
  intro j
  rw [← Measure.map_apply hf hA, Measure.map_dirac' hf]

theorem empiricalPositiveRootMeasure_Iic_zero {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {T : ℝ} (hL : 0 < relaxationLength a T) : empiricalPositiveRootMeasure a T (Iic 0) = 0 := by
  unfold empiricalPositiveRootMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ measurableSet_Iic]
  have hd (j : ℕ) : Measure.dirac (a (j + 1) / relaxationLength a T) (Iic 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    have hnot : a (j + 1) / relaxationLength a T ∉ Iic (0 : ℝ) :=
      not_le.mpr (div_pos (ha.1 _ (Nat.succ_pos j)) hL)
    rw [Set.indicator_of_notMem hnot]
  simp [hd, smul_eq_mul]

/-- Exact normalized count at every positive radius on the admissible scales. -/
theorem empiricalPositiveRootMeasure_Ioc {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {T : ℝ} (hL : 0 < relaxationLength a T) (r : ℝ) :
    empiricalPositiveRootMeasure a T (Ioc 0 r) =
      (positiveRootCount a (r * relaxationLength a T) : ℝ≥0∞) /
        (criticalIndex a T : ℝ≥0∞) := by
  let f (j : ℕ) := a (j + 1) / relaxationLength a T
  let S : Set ℕ := {j | 1 ≤ j ∧ a j ≤ r * relaxationLength a T}
  have hpre : f ⁻¹' Ioc 0 r = (fun j : ℕ => j + 1) ⁻¹' S := by
    ext j
    simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, f, S]
    rw [div_le_iff₀ hL]
    simp [div_pos (ha.1 _ (Nat.succ_pos _)) hL]
  have hrange : S ⊆ range (fun j : ℕ => j + 1) := by
    intro j hj
    refine ⟨j - 1, ?_⟩
    exact Nat.sub_add_cancel hj.1
  have hinj : Function.Injective (fun j : ℕ => j + 1) := Nat.succ_injective
  have hfin : ((fun j : ℕ => j + 1) ⁻¹' S).Finite :=
    (ha.finite_positiveRootLabels _).preimage hinj.injOn
  have hct : (f ⁻¹' Ioc 0 r).ncard = S.ncard := by
    rw [hpre, ncard_preimage_of_injective_subset_range hinj hrange]
  unfold empiricalPositiveRootMeasure
  rw [Measure.smul_apply]
  change (criticalIndex a T : ℝ≥0∞)⁻¹ * Measure.sum (fun j => Measure.dirac (f j)) (Ioc 0 r) = _
  rw [← map_count_eq_sum_dirac_nat f, Measure.map_apply Measurable.of_discrete measurableSet_Ioc,
    Measure.count_apply MeasurableSet.of_discrete]
  have he : ((f ⁻¹' Ioc 0 r).encard : ℝ≥0∞) = ((f ⁻¹' Ioc 0 r).ncard : ℝ≥0∞) := by
    have hfin' : (f ⁻¹' Ioc 0 r).Finite := hpre ▸ hfin
    rw [← hfin'.cast_ncard_eq]
    simp
  rw [he, hct, div_eq_mul_inv, mul_comm]
  rfl

theorem empiricalPositiveRootMeasure_Ioc_toReal {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {T : ℝ} (hL : 0 < relaxationLength a T) (r : ℝ) :
    (empiricalPositiveRootMeasure a T (Ioc 0 r)).toReal =
      (positiveRootCount a (r * relaxationLength a T) : ℝ) / (criticalIndex a T : ℝ) := by
  rw [empiricalPositiveRootMeasure_Ioc ha hL r, ENNReal.toReal_div]
  simp

/-- Equation (7.18), as a statement about the actual empirical measure. -/
theorem PowerCounting.tendsto_empiricalPositiveRootMeasure_Ioc {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => (empiricalPositiveRootMeasure a T (Ioc 0 r)).toReal) atTop (𝓝 (r ^ q)) := by
  apply (h.tendsto_rescaled_positiveRootCount hr).congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  exact (empiricalPositiveRootMeasure_Ioc_toReal h.1 hL r).symm

/-- Equation (7.15), as an eventual bound on all positive radii for `ν_T`. -/
theorem PowerCounting.eventually_empiricalPositiveRootMeasure_Ioc_le {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r > 0, empiricalPositiveRootMeasure a T (Ioc 0 r) ≤ ENNReal.ofReal (C * r ^ q) := by
  obtain ⟨C, hC, hb⟩ := h.eventually_positiveRootCount_rescaled_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, h.eventually_relaxationLength_bounds] with T hbound hT
  intro r hr
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hn : 0 < (criticalIndex a T : ℝ) := by exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  have he : empiricalPositiveRootMeasure a T (Ioc 0 r) ≠ ⊤ := by
    rw [empiricalPositiveRootMeasure_Ioc h.1 hL r]
    exact ENNReal.div_ne_top (by simp) (by exact_mod_cast (ne_of_gt hT.2.1))
  have hreal : (empiricalPositiveRootMeasure a T (Ioc 0 r)).toReal ≤ C * r ^ q := by
    rw [empiricalPositiveRootMeasure_Ioc_toReal h.1 hL r]
    apply (div_le_iff₀ hn).2
    simpa only [mul_assoc, mul_comm (r ^ q)] using hbound r hr
  rw [← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem exists_inverseSquare_shell {R u : ℝ} (hR : 0 < R) (hu : R ≤ u) :
    ∃ n : ℕ, (2 : ℝ) ^ n * R ≤ u ∧ u < (2 : ℝ) ^ (n + 1) * R := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hR
  have hex : ∃ n : ℕ, u < (2 : ℝ) ^ n * R := (ht.eventually_gt_atTop u).exists
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    have hfirst := Nat.find_spec hex
    rw [h0, pow_zero, one_mul] at hfirst
    exact (not_lt_of_ge hu) hfirst
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨n, le_of_not_gt (Nat.find_min hex (by rw [hn]; omega)), ?_⟩
  have hfirst := Nat.find_spec hex
  rw [hn] at hfirst
  exact hfirst

/-- Integrate the reciprocal-square tail from a power-law distribution bound.
The dyadic majorant uses only the positive half-line distribution function. -/
theorem lintegral_inverseSquare_tail_le_of_power_count (μ : Measure ℝ) {q C : ℝ}
    (hq : q < 2) (hC : 0 < C)
    (hcount : ∀ r > 0, μ (Ioc 0 r) ≤ ENNReal.ofReal (C * r ^ q))
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹ ^ 2) ∂μ) ≤
      ENNReal.ofReal (((C * (2 : ℝ) ^ q) / (1 - (2 : ℝ) ^ (q - 2 : ℝ))) * R ^ (q - 2 : ℝ)) := by
  let r (n : ℕ) : ℝ := (2 : ℝ) ^ n * R
  let W (n : ℕ) : Set ℝ := Ioc 0 (r (n + 1))
  let g (n : ℕ) : ℝ → ℝ≥0∞ := (W n).indicator (fun _ => ENNReal.ofReal ((r n)⁻¹ ^ 2))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hmeas (n : ℕ) : AEMeasurable (g n) μ :=
    (measurable_const.indicator measurableSet_Ioc).aemeasurable
  have hdom (u : ℝ) : (Ici R).indicator (fun x => ENNReal.ofReal (x⁻¹ ^ 2)) u ≤
      ∑' n, g n u := by
    by_cases hu : u ∈ Ici R
    · obtain ⟨n, hn, huu⟩ := exists_inverseSquare_shell hR hu
      have hm : u ∈ W n := ⟨hR.trans_le hu, huu.le⟩
      rw [Set.indicator_of_mem hu]
      calc
        _ ≤ g n u := by
          dsimp only [g]
          rw [Set.indicator_of_mem hm]
          apply ENNReal.ofReal_le_ofReal
          exact pow_le_pow_left₀ (inv_nonneg.2 (hR.trans_le hu).le)
            ((inv_le_inv₀ (hR.trans_le hu) (hr n)).2 hn) 2
        _ ≤ _ := ENNReal.le_tsum (f := fun i => g i u) n
    · rw [Set.indicator_of_notMem hu]
      exact bot_le
  let A : ℝ := (C * (2 : ℝ) ^ q) * R ^ (q - 2 : ℝ)
  let s : ℝ := (2 : ℝ) ^ (q - 2 : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq)
  have hterm (n : ℕ) : (∫⁻ u, g n u ∂μ) ≤ ENNReal.ofReal (A * s ^ n) := by
    dsimp only [g]
    rw [lintegral_indicator_const measurableSet_Ioc]
    have hbound := mul_le_mul' (le_rfl (a := ENNReal.ofReal ((r n)⁻¹ ^ 2)))
      (hcount (r (n + 1)) (hr (n + 1)))
    refine hbound.trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hsuc : r (n + 1) = 2 * r n := by dsimp [r]; rw [pow_succ']; ring
    rw [hsuc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hr n).le]
    have he : (r n)⁻¹ ^ 2 * (r n) ^ q = (r n) ^ (q - 2 : ℝ) := by
      rw [Real.rpow_sub (hr n), Real.rpow_two, inv_pow, div_eq_mul_inv, mul_comm]
    have hsplit : (r n) ^ (q - 2 : ℝ) = s ^ n * R ^ (q - 2 : ℝ) := by
      dsimp [r, s]
      rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]
    calc
      _ = C * (2 : ℝ) ^ q * ((r n)⁻¹ ^ 2 * (r n) ^ q) := by ring
      _ = _ := by rw [he, hsplit]; dsimp [A]; ring
  have hsum := (hasSum_geometric_of_lt_one hs0 hs1).mul_left A
  rw [← lintegral_indicator measurableSet_Ici]
  refine (lintegral_mono hdom).trans ?_
  rw [lintegral_tsum hmeas]
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by dsimp [A]; positivity) (pow_nonneg hs0 _))
    hsum.summable, hsum.tsum_eq]
  congr 1
  dsimp [A, s]
  ring

/-- Equation (7.17) for the empirical root measure. -/
theorem PowerCounting.eventually_empiricalPositiveRootMeasure_inverseSquare_tail_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ R > 0,
      (∫⁻ u in Ici R, ENNReal.ofReal (u⁻¹ ^ 2) ∂empiricalPositiveRootMeasure a T) ≤
        ENNReal.ofReal (C * R ^ (q - 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  refine ⟨C * (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (q - 2 : ℝ)), ?_, ?_⟩
  · have hr : (2 : ℝ) ^ (q - 2 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h.2.2.1)
    exact div_pos (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)) (sub_pos.mpr hr)
  · filter_upwards [hbound] with T hT
    exact fun R hR => lintegral_inverseSquare_tail_le_of_power_count _ h.2.2.1 hC hT hR

private theorem exists_logarithmic_shell {δ u : ℝ} (hu : 0 < u) (hud : u ≤ δ) :
    ∃ n : ℕ, δ / (2 : ℝ) ^ (n + 1) < u ∧ u ≤ δ / (2 : ℝ) ^ n := by
  have hd : 0 < δ := hu.trans_le hud
  obtain ⟨n, h₁, h₂⟩ := exists_inverseSquare_shell (inv_pos.2 hd)
    ((inv_le_inv₀ hd hu).2 hud)
  refine ⟨n, ?_, ?_⟩
  · have hp : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    have h' := (inv_lt_inv₀ (mul_pos hp (inv_pos.2 hd)) (inv_pos.2 hu)).2 h₂
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using h'
  · have hp : 0 < (2 : ℝ) ^ n := by positivity
    have h' := (inv_le_inv₀ (inv_pos.2 hu) (mul_pos hp (inv_pos.2 hd))).2 h₁
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv] using h'

private theorem summable_logarithmic_shell_weights {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    Summable (fun n : ℕ => (1 + ((n : ℝ) + 1) * Real.log 2) * s ^ n) := by
  have hnorm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs]
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm).mul_left (Real.log 2)
  have h0 := (summable_geometric_of_lt_one hs hs₁).mul_left (1 + Real.log 2)
  apply (h0.add h1).congr
  intro n
  simp only [pow_one]
  ring

/-- The logarithmic integral near zero obtained from the same power count.
Splitting into dyadic intervals gives the Stieltjes bound (7.16). -/
theorem exists_lintegral_logarithmic_tail_le_of_power_count {q C : ℝ}
    (hq : 0 < q) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure ℝ,
      (∀ r > 0, μ (Ioc 0 r) ≤ ENNReal.ofReal (C * r ^ q)) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ u in Ioc 0 δ, ENNReal.ofReal (1 + |Real.log u|) ∂μ) ≤
        ENNReal.ofReal (D * δ ^ q * (1 + |Real.log δ|)) := by
  let s : ℝ := (2 : ℝ) ^ (-q : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hq)
  let H (n : ℕ) : ℝ := (1 + ((n : ℝ) + 1) * Real.log 2) * s ^ n
  have hH : Summable H := summable_logarithmic_shell_weights hs0 hs1
  have hln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hHn (n : ℕ) : 0 ≤ H n := by dsimp [H]; positivity
  let D := C * ∑' n, H n
  have hsum : 0 < ∑' n, H n := by
    have hh : 0 < H 0 := by dsimp [H]; simp; linarith
    exact hh.trans_le (hH.le_tsum 0 (fun n _ => hHn n))
  refine ⟨D, mul_pos hC hsum, ?_⟩
  intro μ hcount δ hδ hδ₁
  let r (n : ℕ) : ℝ := δ / (2 : ℝ) ^ n
  let w (n : ℕ) : ℝ := (1 + |Real.log δ|) * (1 + ((n : ℝ) + 1) * Real.log 2)
  let g (n : ℕ) : ℝ → ℝ≥0∞ := (Ioc 0 (r n)).indicator (fun _ => ENNReal.ofReal (w n))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hg (n : ℕ) : AEMeasurable (g n) μ := (measurable_const.indicator measurableSet_Ioc).aemeasurable
  have hdom (u : ℝ) : (Ioc 0 δ).indicator (fun u => ENNReal.ofReal (1 + |Real.log u|)) u ≤
      ∑' n, g n u := by
    by_cases hu : u ∈ Ioc 0 δ
    · obtain ⟨n, hlo, hhi⟩ := exists_logarithmic_shell hu.1 hu.2
      have hu1 : u ≤ 1 := hu.2.trans hδ₁
      have hlogu : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu1
      have hlogd : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ₁
      have hlog := Real.log_le_log (hr (n + 1)) hlo.le
      have hrlog : Real.log (r (n + 1)) = Real.log δ - ((n : ℝ) + 1) * Real.log 2 := by
        dsimp [r]
        rw [Real.log_div hδ.ne' (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0), Real.log_pow]
        push_cast
        rfl
      rw [hrlog] at hlog
      rw [Set.indicator_of_mem hu]
      calc
        _ ≤ g n u := by
          dsimp only [g]
          rw [Set.indicator_of_mem (show u ∈ Ioc 0 (r n) from ⟨hu.1, hhi⟩)]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [w]
          rw [abs_of_nonpos hlogu, abs_of_nonpos hlogd]
          nlinarith [mul_nonneg (neg_nonneg.2 hlogd)
            (mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) hln)]
        _ ≤ _ := ENNReal.le_tsum (f := fun i => g i u) n
    · rw [Set.indicator_of_notMem hu]
      exact bot_le
  let A : ℝ := C * δ ^ q * (1 + |Real.log δ|)
  have hAn : 0 ≤ A := by dsimp [A]; positivity
  have hterm (n : ℕ) : (∫⁻ u, g n u ∂μ) ≤ ENNReal.ofReal (A * H n) := by
    dsimp only [g]
    rw [lintegral_indicator_const measurableSet_Ioc]
    refine (mul_le_mul' (le_rfl (a := ENNReal.ofReal (w n))) (hcount (r n) (hr n))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (hw n)]
    congr 1
    have hrpow : (r n) ^ q = δ ^ q * s ^ n := by
      dsimp [r, s]
      rw [Real.div_rpow hδ.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num), Real.rpow_neg (by norm_num), inv_pow,
        div_eq_mul_inv]
    rw [hrpow]
    dsimp [A, H, w]
    ring
  have htotal := hH.mul_left A
  rw [← lintegral_indicator measurableSet_Ioc]
  refine (lintegral_mono hdom).trans ?_
  rw [lintegral_tsum hg]
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hAn (hHn n)) htotal, tsum_mul_left]
  congr 1
  dsimp [A, D]
  ring

/-- Equation (7.16) for the actual empirical root measures. -/
theorem PowerCounting.eventually_empiricalPositiveRootMeasure_logarithmic_tail_le
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫⁻ u in Ioc 0 δ, ENNReal.ofReal (1 + |Real.log u|) ∂empiricalPositiveRootMeasure a T) ≤
        ENNReal.ofReal (C * δ ^ q * (1 + |Real.log δ|)) := by
  obtain ⟨C, hC, hbound⟩ := h.eventually_empiricalPositiveRootMeasure_Ioc_le
  obtain ⟨D, hD, hTail⟩ := exists_lintegral_logarithmic_tail_le_of_power_count h.2.1 hC
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound] with T hT
  exact hTail _ hT

end
end InfiniteDyson
