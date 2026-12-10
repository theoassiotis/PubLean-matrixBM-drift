module

public import InfiniteDyson.RelaxationScales
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Tactic.Positivity

/-! The positive root counting estimates of Assiotis–Li, arXiv:2609.26386v1,
Lemma 7.4, (7.14), (7.15) and (7.18). -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- The model root in the counting hypothesis (7.3). -/
def modelPositiveRoot (q c : ℝ) (j : ℕ) : ℝ := ((j : ℝ) / c) ^ (1 / q : ℝ)

private theorem modelPositiveRoot_pos {q c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 1 ≤ j) :
    0 < modelPositiveRoot q c j := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  exact Real.rpow_pos_of_pos (div_pos hj' hc) _

theorem PowerCounting.exists_positiveRoot_comparison {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      C⁻¹ * modelPositiveRoot q c j ≤ a j ∧ a j ≤ C * modelPositiveRoot q c j := by
  have ht : Tendsto (fun j => a j / modelPositiveRoot q c j) atTop (𝓝 1) := h.2.2.2.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  let P (j : ℕ) := a j / modelPositiveRoot q c j + modelPositiveRoot q c j / a j
  let C := 2 + ∑ j ∈ Finset.Icc 1 N, P j
  have hP (j : ℕ) (hj : 1 ≤ j) : 0 ≤ P j := by
    have ha := h.1.1 j hj
    have hg := modelPositiveRoot_pos (q := q) h.2.2.2.1 hj
    exact add_nonneg (div_nonneg ha.le hg.le) (div_nonneg hg.le ha.le)
  have hC : 2 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
    hP j (Finset.mem_Icc.mp hj).1)
  refine ⟨C, by linarith, fun j hj => ?_⟩
  have ha := h.1.1 j hj
  have hg := modelPositiveRoot_pos (q := q) h.2.2.2.1 hj
  have hab : a j / modelPositiveRoot q c j ≤ C ∧ modelPositiveRoot q c j / a j ≤ C := by
    by_cases hlarge : N ≤ j
    · have hsmall := hN j hlarge
      refine ⟨hsmall.2.le.trans hC, ?_⟩
      refine (div_le_iff₀ ha).2 ?_
      have hl := (lt_div_iff₀ hg).1 hsmall.1
      linarith [mul_le_mul_of_nonneg_right hC ha.le]
    · have hjmem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj, (lt_of_not_ge hlarge).le⟩
      have hsum : P j ≤ ∑ i ∈ Finset.Icc 1 N, P i :=
        Finset.single_le_sum (fun i hi => hP i (Finset.mem_Icc.mp hi).1) hjmem
      have hPC : P j ≤ C := hsum.trans (le_add_of_nonneg_left (by norm_num))
      exact ⟨(le_add_of_nonneg_right (div_nonneg hg.le ha.le)).trans hPC,
        (le_add_of_nonneg_left (div_nonneg ha.le hg.le)).trans hPC⟩
  refine ⟨?_, (div_le_iff₀ hg).1 hab.1⟩
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (by linarith)).2
  exact ((div_le_iff₀ ha).1 hab.2).trans_eq (mul_comm _ _)

private theorem modelPositiveRoot_div {q c : ℝ} (hc : 0 < c) {j n : ℕ} :
    modelPositiveRoot q c j / modelPositiveRoot q c n =
      ((j : ℝ) / (n : ℝ)) ^ (1 / q : ℝ) := by
  rw [modelPositiveRoot, modelPositiveRoot,
    ← Real.div_rpow (div_nonneg (Nat.cast_nonneg _) hc.le) (div_nonneg (Nat.cast_nonneg _) hc.le)]
  congr 1
  rw [div_div_div_cancel_right₀ hc.ne']

/-- A single comparison constant works for every positive root, uniformly at large T. -/
theorem PowerCounting.eventually_rescaledRoot_comparison {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ j : ℕ, 1 ≤ j →
      C⁻¹ * ((j : ℝ) / (criticalIndex a T : ℝ)) ^ (1 / q : ℝ) ≤
        a j / relaxationLength a T ∧
      a j / relaxationLength a T ≤ C * ((j : ℝ) / (criticalIndex a T : ℝ)) ^ (1 / q : ℝ) := by
  obtain ⟨C, hC, hcompare⟩ := h.exists_positiveRoot_comparison
  refine ⟨2 * C, by linarith, ?_⟩
  have ht : Tendsto (fun T => relaxationLength a T / modelPositiveRoot q c (criticalIndex a T))
      atTop (𝓝 1) := h.tendsto_relaxationLength_div_modelRoot
  filter_upwards [h.eventually_relaxationLength_bounds, ht.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
    with T hT hroot
  intro j hj
  let n := criticalIndex a T
  let g := modelPositiveRoot q c n
  let gj := modelPositiveRoot q c j
  let L := relaxationLength a T
  have hg : 0 < g := modelPositiveRoot_pos h.2.2.2.1 hT.2.1
  have hgj : 0 < gj := modelPositiveRoot_pos h.2.2.2.1 hj
  have hL : 0 < L := (h.1.1 n hT.2.1).trans_le hT.2.2.1
  have hlo : (1 / 2 : ℝ) * g ≤ L := (lt_div_iff₀ hg).1 hroot.1 |>.le
  have hhi : L ≤ 2 * g := (div_lt_iff₀ hg).1 hroot.2 |>.le
  rw [← modelPositiveRoot_div (q := q) h.2.2.2.1]
  change (2 * C)⁻¹ * (gj / g) ≤ a j / L ∧ a j / L ≤ (2 * C) * (gj / g)
  have hCL : 0 ≤ C⁻¹ * gj := mul_nonneg (inv_nonneg.mpr (by linarith)) hgj.le
  refine ⟨?_, ?_⟩
  · calc
      _ = (C⁻¹ * gj) / (2 * g) := by ring
      _ ≤ (C⁻¹ * gj) / L := div_le_div_of_nonneg_left hCL hL hhi
      _ ≤ _ := div_le_div_of_nonneg_right (hcompare j hj).1 hL.le
  · calc
      _ ≤ (C * gj) / L := div_le_div_of_nonneg_right (hcompare j hj).2 hL.le
      _ ≤ (C * gj) / ((1 / 2 : ℝ) * g) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hgj.le) (by positivity) hlo
      _ = _ := by ring

/-- The positive half of the empirical root-count measure at x, without normalization. -/
def positiveRootCount (a : ℕ → ℝ) (x : ℝ) : ℕ :=
  ({j : ℕ | 1 ≤ j ∧ a j ≤ x} : Set ℕ).ncard

private theorem PositiveRootSequence.bddAbove_positiveRootLabels {a : ℕ → ℝ}
    (h : PositiveRootSequence a) (x : ℝ) : BddAbove {j : ℕ | 1 ≤ j ∧ a j ≤ x} := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 h.2.2 (x + 1))
  refine ⟨n, fun j hj => ?_⟩
  by_contra hnot
  have hj' : a j ≤ x := hj.2
  linarith [hn j (not_le.mp hnot).le]

theorem PositiveRootSequence.finite_positiveRootLabels {a : ℕ → ℝ}
    (h : PositiveRootSequence a) (x : ℝ) : {j : ℕ | 1 ≤ j ∧ a j ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := h.bddAbove_positiveRootLabels x
  exact (finite_Iic n).subset hn

theorem PositiveRootSequence.eventually_positiveRootLabels_eq_Icc {a : ℕ → ℝ}
    (h : PositiveRootSequence a) : ∀ᶠ x : ℝ in atTop,
      {j : ℕ | 1 ≤ j ∧ a j ≤ x} = Icc 1 (positiveRootCount a x) ∧
      1 ≤ positiveRootCount a x ∧ a (positiveRootCount a x) ≤ x ∧
      x < a (positiveRootCount a x + 1) := by
  filter_upwards [eventually_ge_atTop (a 1)] with x hx
  let S : Set ℕ := {j | 1 ≤ j ∧ a j ≤ x}
  let n := sSup S
  have hne : S.Nonempty := ⟨1, le_rfl, hx⟩
  have hb := h.bddAbove_positiveRootLabels x
  have hn : n ∈ S := Nat.sSup_mem hne hb
  have hg : IsGreatest S n := ⟨hn, fun j hj => le_csSup hb hj⟩
  have hS : S = Icc 1 n := by
    ext j
    exact ⟨fun hj => ⟨hj.1, hg.2 hj⟩, fun hj => ⟨hj.1,
      (h.2.1.monotoneOn hj.1 hn.1 hj.2).trans hn.2⟩⟩
  have hc : positiveRootCount a x = n := by
    change S.ncard = n
    rw [hS, ncard_Icc_nat]
    omega
  rw [hc]
  have h1 : 1 ≤ n := hn.1
  refine ⟨hS, h1, hn.2, ?_⟩
  by_contra! hnext
  exact Nat.not_succ_le_self n (hg.2 ⟨by omega, hnext⟩)

theorem PositiveRootSequence.positiveRootCount_tendsto_atTop {a : ℕ → ℝ}
    (h : PositiveRootSequence a) : Tendsto (positiveRootCount a) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  let n := max j 1
  filter_upwards [h.eventually_positiveRootLabels_eq_Icc, eventually_ge_atTop (a n)] with x hx hxa
  have hn : n ∈ ({j : ℕ | 1 ≤ j ∧ a j ≤ x} : Set ℕ) := ⟨le_max_right _ _, hxa⟩
  rw [hx.1] at hn
  exact (le_max_left j 1).trans hn.2

theorem PowerCounting.eventually_positiveRootCount_relaxationLength {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∀ᶠ T : ℝ in atTop,
      positiveRootCount a (relaxationLength a T) = criticalIndex a T := by
  filter_upwards [h.eventually_relaxationLength_count] with T hT
  unfold positiveRootCount
  rw [hT, ncard_Icc_nat]
  omega

/-- The counting bound in (7.15), before dividing by `n_T`. -/
theorem PowerCounting.eventually_positiveRootCount_rescaled_le {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r > 0, (positiveRootCount a (r * relaxationLength a T) : ℝ) ≤
        D * (criticalIndex a T : ℝ) * r ^ q := by
  obtain ⟨C, hC, hcompare⟩ := h.eventually_rescaledRoot_comparison
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C ^ q, Real.rpow_pos_of_pos hCp _, ?_⟩
  filter_upwards [hcompare, h.eventually_relaxationLength_bounds] with T hcmp hT
  intro r hr
  have hL : 0 < relaxationLength a T :=
    (h.1.1 (criticalIndex a T) hT.2.1).trans_le hT.2.2.1
  have hn : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  let y := (C * r) ^ q * (criticalIndex a T : ℝ)
  have hy : 0 ≤ y := mul_nonneg (Real.rpow_nonneg (mul_pos hCp hr).le _) hn.le
  let S : Set ℕ := {j | 1 ≤ j ∧ a j ≤ r * relaxationLength a T}
  have hsub : S ⊆ Icc 1 ⌊y⌋₊ := by
    intro j hj
    have hj1 : 1 ≤ j := hj.1
    have hjr : a j / relaxationLength a T ≤ r := (div_le_iff₀ hL).2 hj.2
    have hp := (hcmp j hj1).1.trans hjr
    rw [← div_eq_inv_mul, div_le_iff₀ hCp] at hp
    have hpq := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) _) hp h.2.1.le
    rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) hn.le), one_div,
      inv_mul_cancel₀ h.2.1.ne', Real.rpow_one] at hpq
    exact ⟨hj1, Nat.le_floor (by simpa [y, mul_comm C r] using (div_le_iff₀ hn).1 hpq)⟩
  have hle : S.ncard ≤ ⌊y⌋₊ := by
    have hle := Set.ncard_le_ncard hsub (finite_Icc _ _)
    simpa using hle
  have hy' : (S.ncard : ℝ) ≤ y :=
    (show (S.ncard : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hle).trans (Nat.floor_le hy)
  change (S.ncard : ℝ) ≤ _
  exact hy'.trans_eq (by dsimp [y]; rw [Real.mul_rpow hCp.le hr.le]; ring)

/-- The asymptotic counting function `N₊(x) ∼ c x^q` follows by inversion of (7.3). -/
theorem PowerCounting.tendsto_positiveRootCount_ratio {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) :
    Tendsto (fun x : ℝ => (positiveRootCount a x : ℝ) / (c * x ^ q)) atTop (𝓝 1) := by
  have hc := h.2.2.2.1
  have hq := h.2.1
  let g := modelPositiveRoot q c
  have ha : Tendsto (fun n => a n / g n) atTop (𝓝 1) := h.2.2.2.2
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hupper : Tendsto (fun n => a (n + 1) / g n) atTop (𝓝 1) := by
    have hp := (ha.comp hs).mul (modelRoot_succ_ratio (q := q) hc)
    rw [one_mul] at hp
    apply hp.congr
    intro n
    change a (n + 1) / g (n + 1) * (g (n + 1) / g n) = _
    have hsuc : g (n + 1) ≠ 0 := (modelPositiveRoot_pos hc (Nat.succ_pos n)).ne'
    by_cases hzero : g n = 0
    · simp [hzero]
    · field_simp [hsuc, hzero]
  have hn := h.1.positiveRootCount_tendsto_atTop
  have hbound := h.1.eventually_positiveRootLabels_eq_Icc
  have hratio : Tendsto (fun x => x / g (positiveRootCount a x)) atTop (𝓝 1) := by
    apply (ha.comp hn).squeeze' (hupper.comp hn)
    · filter_upwards [hbound] with x hx
      exact div_le_div_of_nonneg_right hx.2.2.1 (modelPositiveRoot_pos hc hx.2.1).le
    · filter_upwards [hbound] with x hx
      exact div_le_div_of_nonneg_right hx.2.2.2.le (modelPositiveRoot_pos hc hx.2.1).le
  have hp := hratio.rpow_const (p := q) (.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  have hi := hp.inv₀ one_ne_zero
  rw [inv_one] at hi
  apply hi.congr'
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  let n := positiveRootCount a x
  have hnn : 0 ≤ (n : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  change ((x / ((n : ℝ) / c) ^ (1 / q : ℝ)) ^ q)⁻¹ = _
  rw [Real.div_rpow hxpos.le (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, one_div,
    inv_mul_cancel₀ hq.ne', Real.rpow_one, inv_div, div_div]

/-- The limiting empirical distribution function (7.18). -/
theorem PowerCounting.tendsto_rescaled_positiveRootCount {a : ℕ → ℝ} {q c : ℝ}
    (h : PowerCounting a q c) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T : ℝ => (positiveRootCount a (r * relaxationLength a T) : ℝ) /
      (criticalIndex a T : ℝ)) atTop (𝓝 (r ^ q)) := by
  have hx : Tendsto (fun T : ℝ => r * relaxationLength a T) atTop atTop :=
    h.relaxationLength_tendsto_atTop.const_mul_atTop hr
  have hL := h.tendsto_positiveRootCount_ratio.comp h.relaxationLength_tendsto_atTop
  have hR := h.tendsto_positiveRootCount_ratio.comp hx
  have hdiv := hR.div hL one_ne_zero
  rw [div_one] at hdiv
  have hprod := hdiv.mul_const (r ^ q)
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [h.eventually_positiveRootCount_relaxationLength,
    h.eventually_relaxationLength_bounds] with T hn hT
  let L := relaxationLength a T
  have hposL : 0 < L := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hnonzero : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  change (((positiveRootCount a (r * L) : ℝ) / (c * (r * L) ^ q)) /
    ((positiveRootCount a L : ℝ) / (c * L ^ q))) * r ^ q = _
  have hn' : positiveRootCount a L = criticalIndex a T := hn
  rw [hn', Real.mul_rpow hr.le hposL.le]
  field_simp [h.2.2.2.1.ne', hnonzero.ne', (Real.rpow_pos_of_pos hr _).ne',
    (Real.rpow_pos_of_pos hposL _).ne']
  rfl

end
end InfiniteDyson
