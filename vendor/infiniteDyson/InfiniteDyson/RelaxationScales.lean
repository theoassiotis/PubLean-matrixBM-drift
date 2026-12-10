module

public import InfiniteDyson.TheoremA
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Canonical long-time scales (7.7), (7.10)–(7.11), Assiotis–Li,
arXiv:2609.26386v1. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- The spatial scale before taking the local inverse-density factor. -/
def relaxationLength (a : ℕ → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt (T * (criticalIndex a T : ℝ))

private theorem growth_square_div_nat (c q : ℝ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) :
    Real.rpow ((n : ℝ) / c) (1 / q) ^ 2 / (n : ℝ) =
      (Real.rpow c (2 / q))⁻¹ * Real.rpow (n : ℝ) (2 / q - 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ = Real.rpow ((n : ℝ) / c) (2 / q) / (n : ℝ) := by
      change (((n : ℝ) / c) ^ (1 / q : ℝ)) ^ 2 / (n : ℝ) =
        ((n : ℝ) / c) ^ (2 / q : ℝ) / (n : ℝ)
      rw [show (2 : ℝ) / q = (1 / q) * (2 : ℕ) by norm_num; ring,
        Real.rpow_mul_natCast (div_nonneg hn'.le hc.le)]
    _ = _ := by
      change ((n : ℝ) / c) ^ (2 / q : ℝ) / (n : ℝ) =
        (c ^ (2 / q : ℝ))⁻¹ * (n : ℝ) ^ (2 / q - 1 : ℝ)
      rw [Real.div_rpow hn'.le hc.le, Real.rpow_sub_one hn'.ne']
      ring

/-- The threshold values in Lemma 7.2 grow to infinity because q<2. -/
theorem PowerCounting.tendsto_sq_div_nat_atTop {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun n : ℕ => a n ^ 2 / (n : ℝ)) atTop atTop := by
  obtain ⟨ha, hq, hq2, hc, ht⟩ := h
  have hp : 0 < 2 / q - 1 := by
    rw [sub_pos, lt_div_iff₀ hq]
    simpa using hq2
  let C := (Real.rpow c (2 / q))⁻¹
  have hC : 0 < C := inv_pos.mpr (Real.rpow_pos_of_pos hc _)
  have hnorm : Tendsto (fun n : ℕ => C / 4 * Real.rpow (n : ℝ) (2 / q - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hC (by norm_num))
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  apply tendsto_atTop_mono' atTop _ hnorm
  filter_upwards [ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with n hsmall hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let g := Real.rpow ((n : ℝ) / c) (1 / q)
  have hg : 0 < g := Real.rpow_pos_of_pos (div_pos hn' hc) _
  have hr : (1 / 2 : ℝ) * g ≤ a n := (lt_div_iff₀ hg).1 hsmall |>.le
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) hg.le) hr 2
  calc
    _ = ((1 / 2 : ℝ) * g) ^ 2 / (n : ℝ) := by
      dsimp only [g, C]
      rw [mul_pow, mul_div_assoc, growth_square_div_nat c q hc n hn]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hsq hn'.le

/-- The threshold set is bounded for every real T. -/
theorem PowerCounting.bddAbove_criticalIndex_set {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) (T : ℝ) :
    BddAbove {n : ℕ | 1 ≤ n ∧ a n ^ 2 ≤ T * (n : ℝ)} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h.tendsto_sq_div_nat_atTop (T + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : 1 ≤ n := hn.1
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_contra hnN
  have hupper : a n ^ 2 / (n : ℝ) ≤ T := (div_le_iff₀ hpos).2 hn.2
  linarith [hN n (le_of_lt (not_le.mp hnN))]

/-- The maximum in (7.7) exists for all sufficiently large T. -/
theorem PowerCounting.eventually_isGreatest_criticalIndex {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∀ᶠ T : ℝ in atTop,
      IsGreatest {n : ℕ | 1 ≤ n ∧ a n ^ 2 ≤ T * (n : ℝ)} (criticalIndex a T) := by
  filter_upwards [eventually_ge_atTop (a 1 ^ 2)] with T hT
  have hne : {n : ℕ | 1 ≤ n ∧ a n ^ 2 ≤ T * (n : ℝ)}.Nonempty :=
    ⟨1, le_rfl, by simpa using hT⟩
  have hbdd := h.bddAbove_criticalIndex_set T
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hn => le_csSup hbdd hn⟩

theorem PowerCounting.criticalIndex_tendsto_atTop {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (criticalIndex a) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  let m := max n 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  filter_upwards [h.eventually_isGreatest_criticalIndex, eventually_ge_atTop (a m ^ 2 / (m : ℝ))]
    with T hT hTm
  exact (le_max_left n 1).trans (hT.2 ⟨hm, (div_le_iff₀ hm').1 hTm⟩)

/-- The exact scale and root-label inequalities (7.10). -/
theorem PowerCounting.eventually_relaxationLength_bounds {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∀ᶠ T : ℝ in atTop,
      0 < T ∧ 1 ≤ criticalIndex a T ∧
      a (criticalIndex a T) ≤ relaxationLength a T ∧
      relaxationLength a T < a (criticalIndex a T + 1) ∧
      relaxationLength a T ^ 2 = T * (criticalIndex a T : ℝ) := by
  filter_upwards [h.eventually_isGreatest_criticalIndex, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
  let n := criticalIndex a T
  have hn : 1 ≤ n := hT.1.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnp : 1 ≤ n + 1 := by omega
  have hSq : relaxationLength a T ^ 2 = T * (n : ℝ) :=
    Real.sq_sqrt (mul_pos hTpos hn').le
  have hL : 0 ≤ relaxationLength a T := Real.sqrt_nonneg _
  have hL1 : a n ≤ relaxationLength a T :=
    (sq_le_sq₀ (h.1.1 n hn).le hL).mp (hSq ▸ hT.1.2)
  have hL2 : relaxationLength a T < a (n + 1) := by
    apply (sq_lt_sq₀ hL (h.1.1 (n + 1) hnp).le).mp
    have hnot : ¬ a (n + 1) ^ 2 ≤ T * ((n + 1 : ℕ) : ℝ) := fun hh =>
      Nat.not_succ_le_self n (hT.2 ⟨hnp, hh⟩)
    rw [hSq]
    exact (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self n) hTpos).trans (lt_of_not_ge hnot)
  exact ⟨hTpos, hn, hL1, hL2, hSq⟩

theorem PowerCounting.eventually_relaxationLength_count {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∀ᶠ T : ℝ in atTop,
      {n : ℕ | 1 ≤ n ∧ a n ≤ relaxationLength a T} = Icc 1 (criticalIndex a T) := by
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  obtain ⟨_, hn, hlo, hhi, _⟩ := hT
  ext i
  constructor
  · intro hi
    refine ⟨hi.1, ?_⟩
    by_contra hni
    have hle : criticalIndex a T + 1 ≤ i := by omega
    have hge := h.1.2.1.monotoneOn (show criticalIndex a T + 1 ∈ Ici 1 from Nat.succ_pos _)
      hi.1 hle
    exact (not_le_of_gt (hhi.trans_le hge)) hi.2
  · intro hi
    exact ⟨hi.1, (h.1.2.1.monotoneOn hi.1 hn hi.2).trans hlo⟩

/-- The identities relating the time, spatial and local-density scales in (7.7). -/
theorem relaxationLength_sigma_identity (a : ℕ → ℝ) (T : ℝ) (hT : 0 < T)
    (hn : 0 < criticalIndex a T) :
    sigma a T = relaxationLength a T / (criticalIndex a T : ℝ) ∧
    sigma a T = T / relaxationLength a T ∧
    sigma a T ^ 2 = T / (criticalIndex a T : ℝ) := by
  let n := (criticalIndex a T : ℝ)
  have hn' : 0 < n := by
    dsimp [n]
    exact_mod_cast hn
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (mul_pos hT hn')
  have hσ : 0 < sigma a T := Real.sqrt_pos.mpr (div_pos hT hn')
  have hS : sigma a T ^ 2 = T / n := Real.sq_sqrt (div_pos hT hn').le
  have hQ : relaxationLength a T ^ 2 = T * n := Real.sq_sqrt (mul_pos hT hn').le
  refine ⟨?_, ?_, hS⟩
  · apply (sq_eq_sq₀ hσ.le (div_nonneg hL.le hn'.le)).mp
    rw [hS, div_pow, hQ]
    field_simp [hn'.ne']
  · apply (sq_eq_sq₀ hσ.le (div_nonneg hT.le hL.le)).mp
    rw [hS, div_pow, hQ]
    field_simp [hT.ne', hn'.ne']

/-- Consecutive model roots in (7.3) have asymptotically equal scale. -/
theorem modelRoot_succ_ratio {q c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((↑(n + 1) : ℝ) / c) ^ (1 / q : ℝ) /
      ((n : ℝ) / c) ^ (1 / q : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hconst.add hinv
  have hpow : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) ^ (1 / q : ℝ)) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (p := 1 / q) (.inl one_ne_zero)
  apply hpow.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.div_rpow (div_nonneg (Nat.cast_nonneg _) hc.le) (div_nonneg hn'.le hc.le)]
  congr 1
  push_cast
  field_simp [hc.ne', hn'.ne']

/-- The squeeze in Lemma 7.2 compares the spatial scale to the model root. -/
theorem PowerCounting.tendsto_relaxationLength_div_modelRoot {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun T : ℝ => relaxationLength a T /
      ((criticalIndex a T : ℝ) / c) ^ (1 / q : ℝ)) atTop (𝓝 1) := by
  let g (n : ℕ) := ((n : ℝ) / c) ^ (1 / q : ℝ)
  have ha : Tendsto (fun n => a n / g n) atTop (𝓝 1) := h.2.2.2.2
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hupper : Tendsto (fun n => a (n + 1) / g n) atTop (𝓝 1) := by
    have hprod := (ha.comp hsucc).mul (modelRoot_succ_ratio (q := q) h.2.2.2.1)
    rw [one_mul] at hprod
    apply hprod.congr'
    refine Eventually.of_forall fun n => ?_
    change (a (n + 1) / g (n + 1)) * (g (n + 1) / g n) = _
    have hpos : 0 < g (n + 1) :=
      Real.rpow_pos_of_pos (div_pos (by exact_mod_cast Nat.succ_pos n) h.2.2.2.1) _
    field_simp [hpos.ne']
  apply (ha.comp h.criticalIndex_tendsto_atTop).squeeze'
    (hupper.comp h.criticalIndex_tendsto_atTop)
  · filter_upwards [h.eventually_relaxationLength_bounds] with T hT
    exact div_le_div_of_nonneg_right hT.2.2.1 (Real.rpow_nonneg (div_nonneg
      (Nat.cast_nonneg _) h.2.2.2.1.le) _)
  · filter_upwards [h.eventually_relaxationLength_bounds] with T hT
    exact div_le_div_of_nonneg_right hT.2.2.2.1.le (Real.rpow_nonneg (div_nonneg
      (Nat.cast_nonneg _) h.2.2.2.1.le) _)

/-- Raising the squeeze to power q and using the exact square identity gives
the natural scale relation `L_T^(2-q)/(c*T) → 1`. -/
theorem PowerCounting.tendsto_relaxationLength_rpow_div_time {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun T : ℝ => relaxationLength a T ^ (2 - q : ℝ) / (c * T)) atTop (𝓝 1) := by
  have hq : 0 < q := h.2.1
  have hc : 0 < c := h.2.2.2.1
  have hp := h.tendsto_relaxationLength_div_modelRoot.rpow_const (p := q) (.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  have hi := hp.inv₀ one_ne_zero
  rw [inv_one] at hi
  apply hi.congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  obtain ⟨hpT, hn, _, _, hs⟩ := hT
  let n := (criticalIndex a T : ℝ)
  let L := relaxationLength a T
  have hn' : 0 < n := by
    dsimp [n]
    exact_mod_cast (show 0 < criticalIndex a T by omega)
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos hpT hn')
  have hs' : L ^ 2 = T * n := hs
  change ((L / (n / c) ^ (1 / q : ℝ)) ^ q)⁻¹ = L ^ (2 - q : ℝ) / (c * T)
  rw [Real.div_rpow hL.le (Real.rpow_nonneg (div_pos hn' hc).le _),
    ← Real.rpow_mul (div_pos hn' hc).le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one,
    inv_div, Real.rpow_sub hL, Real.rpow_two, hs']
  field_simp [hc.ne', hpT.ne', hn'.ne', (Real.rpow_pos_of_pos hL q).ne']

/-- The first normalized limit in (7.11). -/
theorem PowerCounting.tendsto_relaxationLength_ratio {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun T : ℝ => relaxationLength a T / (c * T) ^ (1 / (2 - q) : ℝ))
      atTop (𝓝 1) := by
  have hd : 2 - q ≠ 0 := sub_ne_zero.mpr h.2.2.1.ne'
  have hp := h.tendsto_relaxationLength_rpow_div_time.rpow_const
    (p := 1 / (2 - q)) (.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  apply hp.congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  have hn : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (mul_pos hT.1 hn)
  rw [Real.div_rpow (Real.rpow_nonneg hL.le _) (mul_nonneg h.2.2.2.1.le hT.1.le),
    ← Real.rpow_mul hL.le, one_div, mul_inv_cancel₀ hd, Real.rpow_one]

/-- The second normalized limit in (7.11). -/
theorem PowerCounting.tendsto_criticalIndex_ratio {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun T : ℝ => (criticalIndex a T : ℝ) /
      (c ^ (2 / (2 - q) : ℝ) * T ^ (q / (2 - q) : ℝ))) atTop (𝓝 1) := by
  have hd : 2 - q ≠ 0 := sub_ne_zero.mpr h.2.2.1.ne'
  have hc := h.2.2.2.1
  have hp := h.tendsto_relaxationLength_ratio.pow 2
  rw [one_pow] at hp
  apply hp.congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  obtain ⟨hpT, _, _, _, hs⟩ := hT
  rw [div_pow, hs, ← Real.rpow_two ((c * T) ^ (1 / (2 - q) : ℝ)),
    ← Real.rpow_mul (mul_pos hc hpT).le]
  have hexp : (1 / (2 - q)) * 2 = 2 / (2 - q) := by ring
  have hsplit : (2 / (2 - q) : ℝ) = 1 + q / (2 - q) := by
    field_simp [hd]
    ring
  rw [hexp, Real.mul_rpow hc.le hpT.le, hsplit, Real.rpow_add hpT, Real.rpow_one, ← hsplit]
  field_simp [hpT.ne', (Real.rpow_pos_of_pos hc _).ne',
    (Real.rpow_pos_of_pos hpT _).ne']

/-- The third normalized limit in (7.11). -/
theorem PowerCounting.tendsto_sigma_ratio {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun T : ℝ => sigma a T /
      (c ^ (-1 / (2 - q) : ℝ) * T ^ ((1 - q) / (2 - q) : ℝ))) atTop (𝓝 1) := by
  have hd : 2 - q ≠ 0 := sub_ne_zero.mpr h.2.2.1.ne'
  have hc := h.2.2.2.1
  have hp := h.tendsto_relaxationLength_ratio.inv₀ one_ne_zero
  rw [inv_one] at hp
  apply hp.congr'
  filter_upwards [h.eventually_relaxationLength_bounds] with T hT
  obtain ⟨hpT, hn, _, _, _⟩ := hT
  have hn' : 0 < (criticalIndex a T : ℝ) := by exact_mod_cast (show 0 < criticalIndex a T from hn)
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (mul_pos hpT hn')
  have hexp : ((1 - q) / (2 - q) : ℝ) = 1 - 1 / (2 - q) := by
    field_simp [hd]
    ring
  change (relaxationLength a T / (c * T) ^ (1 / (2 - q) : ℝ))⁻¹ = _
  rw [inv_div, Real.mul_rpow hc.le hpT.le, (relaxationLength_sigma_identity a T hpT hn).2.1,
    hexp, Real.rpow_sub hpT, Real.rpow_one, neg_div, Real.rpow_neg hc.le]
  field_simp [hL.ne', hpT.ne', (Real.rpow_pos_of_pos hc _).ne',
    (Real.rpow_pos_of_pos hpT _).ne']

theorem PowerCounting.relaxationLength_tendsto_atTop {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : Tendsto (relaxationLength a) atTop atTop := by
  have hn : ∀ᶠ T : ℝ in atTop, (1 : ℝ) ≤ criticalIndex a T := by
    filter_upwards [h.eventually_relaxationLength_bounds] with T hT
    exact_mod_cast hT.2.1
  apply tendsto_atTop_mono' atTop _ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (0 : ℝ), hn] with T hT hcount
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hT hcount)

end
end InfiniteDyson
