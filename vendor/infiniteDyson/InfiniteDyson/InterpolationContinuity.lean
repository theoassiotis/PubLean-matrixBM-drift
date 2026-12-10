module

public import InfiniteDyson.InterpolationDenominators

/-! Fixed labelled deletion and normalized interpolation convergence toward
Proposition 4.4, equation (4.4), Assiotis–Li arXiv:2609.26386v1.
The deletion below preserves the order of all remaining coordinates. -/

@[expose] public section

open Filter Finset Set MeasureTheory
open scoped BigOperators Topology ENNReal

namespace InfiniteDyson

noncomputable section

/-- Exact square-mass deletion with the same fixed-index carrier as the source
root deletion, valid also for terminating tails. -/
theorem sum_sq_erase_add {a : ℕ → ℝ} (ha : Summable (fun i => a i ^ 2)) (k : ℕ) :
    (∑' i, a (eraseNatIndex k i) ^ 2) + a k ^ 2 = ∑' i, a i ^ 2 := by
  have he : Summable (fun i => a (eraseNatIndex k i) ^ 2) :=
    ha.comp_injective (strictMono_eraseNatIndex k).injective
  have hp := ha.sum_add_tsum_nat_add (k + 1)
  have hn := he.sum_add_tsum_nat_add k
  have hhead : (∑ i ∈ range k, a (eraseNatIndex k i) ^ 2) = ∑ i ∈ range k, a i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [eraseNatIndex, ite_eq_left (Finset.mem_range.mp hi)]
  have htail : (fun i => a (eraseNatIndex k (i + k)) ^ 2) = (fun i => a (i + (k + 1)) ^ 2) := by
    funext i
    congr 2
    rw [eraseNatIndex, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left k i))]
    omega
  rw [Finset.sum_range_succ] at hp
  rw [hhead, htail] at hn
  linarith

theorem ExtendedInitial.erasePosTail_delta {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (k : ℕ) :
    (w.erasePosTail k).delta = w.delta - w.posTail.value k ^ 2 := by
  have he := sum_sq_erase_add w.posTail.squareSummable k
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares at hzero
  change (∑' j, w.posTail.value (eraseNatIndex k j) ^ 2) + (∑' j, w.negTail.value j ^ 2) = _
  linarith

theorem ExtendedInitial.eraseNegTail_delta {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (k : ℕ) :
    (w.eraseNegTail k).delta = w.delta - w.negTail.value k ^ 2 := by
  have he := sum_sq_erase_add w.negTail.squareSummable k
  unfold ExtendedInitial.gamma2 ExtendedInitial.tailSquares at hzero
  change (∑' j, w.posTail.value j ^ 2) + (∑' j, w.negTail.value (eraseNatIndex k j) ^ 2) = _
  linarith

/-- Deleting a fixed positive-tail label commutes with parameter convergence.
There is no reordering step: every remaining label is `eraseNatIndex k j`. -/
theorem ExtendedInitial.Converges.erasePosTail {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) :
    ExtendedInitial.Converges (fun n => (u n).erasePosTail k) (v.erasePosTail k) := by
  rcases h with ⟨hp, hn, hip, hin, hdeg, hg, hd⟩
  refine ⟨fun j => hp (eraseNatIndex k j), hn, hip, hin, hdeg, hg, ?_⟩
  convert hd.sub ((hp k).pow 2) using 1
  · funext n
    exact (u n).erasePosTail_delta (hzero n) k
  · exact congrArg (fun z : ℝ => 𝓝 z) (v.erasePosTail_delta hvzero k)

/-- Fixed negative-tail deletion commutes with parameter convergence. -/
theorem ExtendedInitial.Converges.eraseNegTail {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) :
    ExtendedInitial.Converges (fun n => (u n).eraseNegTail k) (v.eraseNegTail k) := by
  rcases h with ⟨hp, hn, hip, hin, hdeg, hg, hd⟩
  refine ⟨hp, fun j => hn (eraseNatIndex k j), hip, hin, hdeg, hg, ?_⟩
  convert hd.sub ((hn k).pow 2) using 1
  · funext n
    exact (u n).eraseNegTail_delta (hzero n) k
  · exact congrArg (fun z : ℝ => 𝓝 z) (v.eraseNegTail_delta hvzero k)

/-- Normalized canonical functions converge locally uniformly when their data
and normalization points converge and the limiting normalizer is nonzero. -/
theorem normalized_canonical_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) {xN : ℕ → ℂ} {x : ℂ}
    (hx : Tendsto xN atTop (𝓝 x)) (hnonzero : v.canonical x ≠ 0) :
    TendstoLocallyUniformly (fun n z => (u n).canonical z / (u n).canonical (xN n))
      (fun z => v.canonical z / v.canonical x) atTop := by
  have hc := canonical_continuity hb h
  have hden := hc.tendsto_comp v.canonical_entire.continuous.continuousAt hx
  exact hc.fun_div₀ hden.tendstoUniformly_const.tendstoLocallyUniformly
    v.canonical_entire.continuous continuous_const (fun _ => hnonzero)

/-- Every labelled simple-root deletion has no atom at its deleted point. -/
theorem RootDeletion.no_atom_at_point {b : ℝ} (d : RootDeletion) (w : ExtendedInitial b)
    (hd : d.Valid w) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1) :
    (d.data w).rootMeasure {d.point w} = 0 := by
  have he := congrArg (fun μ : Measure ℝ => μ {d.point w}) (d.rootMeasure_add w hd)
  have hle : (d.data w).rootMeasure {d.point w} + 1 ≤ (0 : ℝ≥0∞) + 1 := by
    calc
      _ = w.rootMeasure {d.point w} := by simpa using he
      _ ≤ 1 := hsimple _
      _ = _ := by simp
  exact le_antisymm ((ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hle) bot_le

/-- Normalized locally uniform convergence (4.4) for each positive outer root,
using the exact fixed-label deletion and its checked source mass bridge. -/
theorem normalized_erasePosTail_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.posTail.value k)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => ((u n).erasePosTail k).canonical z /
        ((u n).erasePosTail k).canonical (((u n).posTail.value k)⁻¹ : ℝ))
      (fun z => (v.erasePosTail k).canonical z /
        (v.erasePosTail k).canonical ((v.posTail.value k)⁻¹ : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (h.erasePosTail hzero hvzero k)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ((h.1 k).inv₀ hk.ne'))
  exact (v.erasePosTail k).canonical_ne_zero_of_no_atom _
    ((RootDeletion.posTail k).no_atom_at_point v hk hsimple)

/-- Normalized locally uniform convergence (4.4) for each negative outer root. -/
theorem normalized_eraseNegTail_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.negTail.value k)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => ((u n).eraseNegTail k).canonical z /
        ((u n).eraseNegTail k).canonical (-((u n).negTail.value k)⁻¹ : ℝ))
      (fun z => (v.eraseNegTail k).canonical z /
        (v.eraseNegTail k).canonical (-(v.negTail.value k)⁻¹ : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (h.eraseNegTail hzero hvzero k)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (((h.2.1 k).inv₀ hk.ne').neg))
  exact (v.eraseNegTail k).canonical_ne_zero_of_no_atom _
    ((RootDeletion.negTail k).no_atom_at_point v hk hsimple)

/-- Fixed nonzero inner-label deletion lowers the padded degree by one. -/
theorem InnerRoots.erase_degree_add_one {b : ℝ} (a : InnerRoots b) (k : ℕ)
    (hk : 0 < a.value k) : (a.erase k).degree + 1 = a.degree := by
  have hkcard := (a.positive_iff_lt_card k).mp hk
  have hi : (a.erase k).indices = range (a.indices.card - 1) := by
    ext j
    have hm : j ∈ (a.erase k).indices ↔ 0 < a.value (eraseNatIndex k j) := by
      simp [InnerRoots.indices]
    rw [hm, a.positive_iff_lt_card, Finset.mem_range]
    unfold eraseNatIndex
    split_ifs <;> omega
  unfold InnerRoots.degree
  rw [hi, card_range]
  change a.indices.card - 1 + a.zeroCount + 1 = a.indices.card + a.zeroCount
  omega

theorem ExtendedInitial.erasePosInner_delta {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (k : ℕ) : (w.erasePosInner k).delta = w.delta := by
  change w.tailSquares = w.delta
  unfold ExtendedInitial.gamma2 at hzero
  linarith

theorem ExtendedInitial.eraseNegInner_delta {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (k : ℕ) : (w.eraseNegInner k).delta = w.delta := by
  change w.tailSquares = w.delta
  unfold ExtendedInitial.gamma2 at hzero
  linarith

/-- A fixed nonzero positive inner label can be deleted throughout the
convergent family without rearranging any remaining coordinate. -/
theorem ExtendedInitial.Converges.erasePosInner {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.posInner.value k) :
    ExtendedInitial.Converges (fun n => (u n).erasePosInner k) (v.erasePosInner k) := by
  have hkN := (h.2.2.1 k).eventually_const_lt hk
  rcases h with ⟨hp, hn, hip, hin, hdeg, hg, hd⟩
  refine ⟨hp, hn, fun j => hip (eraseNatIndex k j), hin, ?_, hg, ?_⟩
  · filter_upwards [hdeg, hkN] with n hn hkpos
    constructor
    · have hu := (u n).posInner.erase_degree_add_one k hkpos
      have hv := v.posInner.erase_degree_add_one k hk
      change ((u n).posInner.erase k).degree = (v.posInner.erase k).degree
      omega
    · exact hn.2
  · convert hd using 1
    · funext n
      exact (u n).erasePosInner_delta (hzero n) k
    · exact congrArg (fun z : ℝ => 𝓝 z) (v.erasePosInner_delta hvzero k)

/-- The corresponding fixed negative inner-label deletion bridge. -/
theorem ExtendedInitial.Converges.eraseNegInner {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.negInner.value k) :
    ExtendedInitial.Converges (fun n => (u n).eraseNegInner k) (v.eraseNegInner k) := by
  have hkN := (h.2.2.2.1 k).eventually_const_lt hk
  rcases h with ⟨hp, hn, hip, hin, hdeg, hg, hd⟩
  refine ⟨hp, hn, hip, fun j => hin (eraseNatIndex k j), ?_, hg, ?_⟩
  · filter_upwards [hdeg, hkN] with n hn hkpos
    constructor
    · exact hn.1
    · have hu := (u n).negInner.erase_degree_add_one k hkpos
      have hv := v.negInner.erase_degree_add_one k hk
      change ((u n).negInner.erase k).degree = (v.negInner.erase k).degree
      omega
  · convert hd using 1
    · funext n
      exact (u n).eraseNegInner_delta (hzero n) k
    · exact congrArg (fun z : ℝ => 𝓝 z) (v.eraseNegInner_delta hvzero k)

/-- Equation (4.4) for each nonzero positive inner root, with its exact labelled
source deletion. -/
theorem normalized_erasePosInner_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.posInner.value k)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => ((u n).erasePosInner k).canonical z /
        ((u n).erasePosInner k).canonical ((u n).posInner.value k : ℝ))
      (fun z => (v.erasePosInner k).canonical z /
        (v.erasePosInner k).canonical (v.posInner.value k : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (h.erasePosInner hzero hvzero k hk)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.2.2.1 k))
  exact (v.erasePosInner k).canonical_ne_zero_of_no_atom _
    ((RootDeletion.posInner k).no_atom_at_point v hk hsimple)

/-- Equation (4.4) for each nonzero negative inner root. -/
theorem normalized_eraseNegInner_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : 0 < v.negInner.value k)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => ((u n).eraseNegInner k).canonical z /
        ((u n).eraseNegInner k).canonical (-(u n).negInner.value k : ℝ))
      (fun z => (v.eraseNegInner k).canonical z /
        (v.eraseNegInner k).canonical (-v.negInner.value k : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (h.eraseNegInner hzero hvzero k hk)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ((h.2.2.2.1 k).neg))
  exact (v.eraseNegInner k).canonical_ne_zero_of_no_atom _
    ((RootDeletion.negInner k).no_atom_at_point v hk hsimple)

/-- Delete a padded positive-inner label. A label whose coordinate is zero
removes one zero atom; otherwise it removes the fixed positive coordinate. -/
def InnerRoots.erasePadded {b : ℝ} (a : InnerRoots b) (k : ℕ) : InnerRoots b :=
  if 0 < a.value k then a.erase k else a.eraseZero

/-- Every remaining coordinate retains its original order, including when the
deleted padded label becomes the zero root. -/
theorem InnerRoots.erasePadded_value {b : ℝ} (a : InnerRoots b) (k j : ℕ) :
    (a.erasePadded k).value j = a.value (eraseNatIndex k j) := by
  unfold InnerRoots.erasePadded
  split_ifs with hk
  · rfl
  · have hz : a.value k = 0 := le_antisymm (le_of_not_gt hk) (a.nonneg k)
    change a.value j = a.value (eraseNatIndex k j)
    unfold eraseNatIndex
    split_ifs with hj
    · rfl
    · have hkj : k ≤ j := Nat.le_of_not_gt hj
      have hjzero : a.value j = 0 := le_antisymm ((a.ordered hkj).trans_eq hz) (a.nonneg j)
      have hjzero' : a.value (j + 1) = 0 := le_antisymm
        ((a.ordered (hkj.trans (Nat.le_succ j))).trans_eq hz) (a.nonneg (j + 1))
      rw [hjzero, hjzero']

theorem InnerRoots.erasePadded_degree_add_one {b : ℝ} (a : InnerRoots b) (k : ℕ)
    (hk : k < a.degree) : (a.erasePadded k).degree + 1 = a.degree := by
  unfold InnerRoots.erasePadded
  split_ifs with hp
  · exact a.erase_degree_add_one k hp
  · have hcard : a.indices.card ≤ k := Nat.le_of_not_gt (by
      simpa only [← a.positive_iff_lt_card] using hp)
    have hz : 0 < a.zeroCount := by unfold InnerRoots.degree at hk; omega
    change a.indices.card + (a.zeroCount - 1) + 1 = a.indices.card + a.zeroCount
    omega

/-- The padded deletion handles a limit atom at zero without relabelling the
finite positive-inner block. -/
def ExtendedInitial.erasePaddedPosInner {b : ℝ} (w : ExtendedInitial b) (k : ℕ) : ExtendedInitial b where
  posTail := w.posTail
  negTail := w.negTail
  posInner := w.posInner.erasePadded k
  negInner := w.negInner
  zeroConvention := w.zeroConvention
  gamma1 := w.gamma1
  delta := w.tailSquares
  squareBound := le_rfl

theorem ExtendedInitial.erasePaddedPosInner_delta {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) (k : ℕ) : (w.erasePaddedPosInner k).delta = w.delta := by
  change w.tailSquares = w.delta
  unfold ExtendedInitial.gamma2 at hzero
  linarith

@[simp] theorem ExtendedInitial.erasePaddedPosInner_gamma2 {b : ℝ} (w : ExtendedInitial b) (k : ℕ) :
    (w.erasePaddedPosInner k).gamma2 = 0 := by
  change w.tailSquares - w.tailSquares = 0
  exact sub_self _

/-- Exact source mass bridge for deleting a padded label. -/
theorem ExtendedInitial.rootMeasure_erasePaddedPosInner {b : ℝ} (w : ExtendedInitial b)
    (k : ℕ) (hk : k < w.posInner.degree) :
    (w.erasePaddedPosInner k).rootMeasure + Measure.dirac (w.posInner.value k) = w.rootMeasure := by
  by_cases hp : 0 < w.posInner.value k
  · have he : w.erasePaddedPosInner k = w.erasePosInner k := by
      unfold ExtendedInitial.erasePaddedPosInner InnerRoots.erasePadded
      rw [ite_eq_left hp]
      rfl
    rw [he]
    exact w.rootMeasure_erasePosInner hp
  · have hcard : w.posInner.indices.card ≤ k := Nat.le_of_not_gt (by
      simpa only [← w.posInner.positive_iff_lt_card] using hp)
    have hz : 0 < w.posInner.zeroCount := by unfold InnerRoots.degree at hk; omega
    have hvalue : w.posInner.value k = 0 := le_antisymm (le_of_not_gt hp) (w.posInner.nonneg k)
    have he : w.erasePaddedPosInner k = w.eraseZero := by
      unfold ExtendedInitial.erasePaddedPosInner InnerRoots.erasePadded
      rw [ite_eq_right hp]
      rfl
    rw [he, hvalue]
    exact w.rootMeasure_eraseZero hz

theorem ExtendedInitial.erasePaddedPosInner_isEmbedding {b : ℝ} (w : ExtendedInitial b)
    (k : ℕ) (hk : k < w.posInner.degree) :
    (w.erasePaddedPosInner k).IsEmbedding
      (w.rootMeasure - Measure.dirac (w.posInner.value k)) w.gamma1 := by
  refine ⟨?_, rfl, w.erasePaddedPosInner_gamma2 k⟩
  rw [← w.rootMeasure_erasePaddedPosInner k hk, Measure.add_sub_cancel]

/-- Fixed padded positive-inner deletion commutes with parameter convergence,
including a positive root that converges to the zero atom. -/
theorem ExtendedInitial.Converges.erasePaddedPosInner {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : k < v.posInner.degree) :
    ExtendedInitial.Converges (fun n => (u n).erasePaddedPosInner k) (v.erasePaddedPosInner k) := by
  rcases h with ⟨hp, hn, hip, hin, hdeg, hg, hd⟩
  refine ⟨hp, hn, ?_, hin, ?_, hg, ?_⟩
  · intro j
    simpa only [ExtendedInitial.erasePaddedPosInner, InnerRoots.erasePadded_value] using hip (eraseNatIndex k j)
  · filter_upwards [hdeg] with n hn
    constructor
    · have hkn : k < (u n).posInner.degree := by rwa [hn.1]
      have hu := (u n).posInner.erasePadded_degree_add_one k hkn
      have hv := v.posInner.erasePadded_degree_add_one k hk
      change ((u n).posInner.erasePadded k).degree = (v.posInner.erasePadded k).degree
      omega
    · exact hn.2
  · convert hd using 1
    · funext n
      exact (u n).erasePaddedPosInner_delta (hzero n) k
    · exact congrArg (fun z : ℝ => 𝓝 z) (v.erasePaddedPosInner_delta hvzero k)

/-- Normalized convergence (4.4) for a fixed padded positive-inner label,
covering the source zero-root case. -/
theorem normalized_erasePaddedPosInner_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (k : ℕ) (hk : k < v.posInner.degree)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => ((u n).erasePaddedPosInner k).canonical z /
        ((u n).erasePaddedPosInner k).canonical ((u n).posInner.value k : ℝ))
      (fun z => (v.erasePaddedPosInner k).canonical z /
        (v.erasePaddedPosInner k).canonical (v.posInner.value k : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (h.erasePaddedPosInner hzero hvzero k hk)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.2.2.1 k))
  apply (v.erasePaddedPosInner k).canonical_ne_zero_of_no_atom
  have he := congrArg (fun μ : Measure ℝ => μ {v.posInner.value k})
    (v.rootMeasure_erasePaddedPosInner k hk)
  have hle : (v.erasePaddedPosInner k).rootMeasure {v.posInner.value k} + 1 ≤ (0 : ℝ≥0∞) + 1 := by
    calc
      _ = v.rootMeasure {v.posInner.value k} := by simpa using he
      _ ≤ 1 := hsimple _
      _ = _ := by simp
  exact le_antisymm ((ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hle) bot_le

/-- Follow a limit root by its fixed label. At zero we follow the first padded
zero label in the positive inner block, allowing that root to approach zero. -/
def RootDeletion.followPoint {b : ℝ} (d : RootDeletion) (v w : ExtendedInitial b) : ℝ :=
  match d with
  | .zero => w.posInner.value v.posInner.indices.card
  | _ => d.point w

def RootDeletion.followData {b : ℝ} (d : RootDeletion) (v w : ExtendedInitial b) : ExtendedInitial b :=
  match d with
  | .zero => w.erasePaddedPosInner v.posInner.indices.card
  | _ => d.data w

theorem InnerRoots.value_card_eq_zero {b : ℝ} (a : InnerRoots b) :
    a.value a.indices.card = 0 := by
  apply le_antisymm _ (a.nonneg _)
  exact le_of_not_gt (by rw [a.positive_iff_lt_card]; exact Nat.lt_irrefl _)

theorem RootDeletion.followPoint_self {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) :
    d.followPoint v v = d.point v := by
  cases d <;> try rfl
  exact v.posInner.value_card_eq_zero

theorem RootDeletion.followData_self {b : ℝ} (d : RootDeletion) (v : ExtendedInitial b) :
    d.followData v v = d.data v := by
  cases d <;> try rfl
  change v.erasePaddedPosInner v.posInner.indices.card = v.eraseZero
  unfold ExtendedInitial.erasePaddedPosInner InnerRoots.erasePadded
  rw [ite_eq_right (by rw [v.posInner.value_card_eq_zero]; exact lt_irrefl _)]
  rfl

/-- Fixed-label matching is continuous, including the padded zero-root label. -/
theorem RootDeletion.followPoint_tendsto {b : ℝ} {u : ℕ → ExtendedInitial b}
    {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v) (d : RootDeletion) (hd : d.Valid v) :
    Tendsto (fun n => d.followPoint v (u n)) atTop (𝓝 (d.point v)) := by
  cases d with
  | zero =>
    simpa only [RootDeletion.followPoint, RootDeletion.point, v.posInner.value_card_eq_zero]
      using h.2.2.1 v.posInner.indices.card
  | posInner k => exact h.2.2.1 k
  | negInner k => exact (h.2.2.2.1 k).neg
  | posTail k => exact (h.1 k).inv₀ (ne_of_gt hd)
  | negTail k => exact ((h.2.1 k).inv₀ (ne_of_gt hd)).neg

/-- Exact parameter convergence for the matched deleted configurations. -/
theorem RootDeletion.followData_converges {b : ℝ} {u : ℕ → ExtendedInitial b}
    {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v)
    (hzero : ∀ n, (u n).gamma2 = 0) (hvzero : v.gamma2 = 0)
    (d : RootDeletion) (hd : d.Valid v) :
    ExtendedInitial.Converges (fun n => d.followData v (u n)) (d.data v) := by
  rw [← d.followData_self v]
  cases d with
  | zero =>
    apply h.erasePaddedPosInner hzero hvzero
    change v.posInner.indices.card < v.posInner.indices.card + v.posInner.zeroCount
    change 0 < v.posInner.zeroCount at hd
    omega
  | posInner k => exact h.erasePosInner hzero hvzero k hd
  | negInner k => exact h.eraseNegInner hzero hvzero k hd
  | posTail k => exact h.erasePosTail hzero hvzero k
  | negTail k => exact h.eraseNegTail hzero hvzero k

/-- Eventually each matched deletion removes exactly its matched atom. -/
theorem RootDeletion.eventually_followData_rootMeasure_add {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (d : RootDeletion) (hd : d.Valid v) :
    ∀ᶠ n in atTop, (d.followData v (u n)).rootMeasure +
      Measure.dirac (d.followPoint v (u n)) = (u n).rootMeasure := by
  cases d with
  | zero =>
    filter_upwards [h.2.2.2.2.1] with n hn
    apply (u n).rootMeasure_erasePaddedPosInner
    rw [hn.1]
    change v.posInner.indices.card < v.posInner.indices.card + v.posInner.zeroCount
    change 0 < v.posInner.zeroCount at hd
    omega
  | posInner k =>
    filter_upwards [(h.2.2.1 k).eventually_const_lt hd] with n hn
    exact (u n).rootMeasure_erasePosInner hn
  | negInner k =>
    filter_upwards [(h.2.2.2.1 k).eventually_const_lt hd] with n hn
    exact (u n).rootMeasure_eraseNegInner hn
  | posTail k =>
    filter_upwards [(h.1 k).eventually_const_lt hd] with n hn
    exact (u n).rootMeasure_erasePosTail hn
  | negTail k =>
    filter_upwards [(h.2.1 k).eventually_const_lt hd] with n hn
    exact (u n).rootMeasure_eraseNegTail hn

@[simp] theorem RootDeletion.followData_gamma1 {b : ℝ} (d : RootDeletion) (v w : ExtendedInitial b) :
    (d.followData v w).gamma1 = w.gamma1 := by cases d <;> rfl

@[simp] theorem RootDeletion.followData_gamma2 {b : ℝ} (d : RootDeletion) (v w : ExtendedInitial b) :
    (d.followData v w).gamma2 = 0 := by
  cases d with
  | zero => exact w.erasePaddedPosInner_gamma2 _
  | posInner k => exact (w.erasePosInner_minorant k).gamma2_zero
  | negInner k => exact (w.eraseNegInner_minorant k).gamma2_zero
  | posTail k => exact (w.erasePosTail_minorant k).gamma2_zero
  | negTail k => exact (w.eraseNegTail_minorant k).gamma2_zero

/-- Exact source embedding and actual atom membership for the matched family. -/
theorem RootDeletion.eventually_followData_isEmbedding {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (d : RootDeletion) (hd : d.Valid v) :
    ∀ᶠ n in atTop,
      (d.followData v (u n)).IsEmbedding
        ((u n).rootMeasure - Measure.dirac (d.followPoint v (u n))) (u n).gamma1 ∧
      0 < (u n).rootMeasure {d.followPoint v (u n)} := by
  filter_upwards [d.eventually_followData_rootMeasure_add h hd] with n hn
  have hdirac : Measure.dirac (d.followPoint v (u n)) ≤ (u n).rootMeasure := by
    rw [← hn]
    exact le_add_of_nonneg_left bot_le
  refine ⟨⟨?_, d.followData_gamma1 _ _, d.followData_gamma2 _ _⟩, ?_⟩
  · rw [← hn, Measure.add_sub_cancel]
  · exact lt_of_lt_of_le (by simp) (hdirac {d.followPoint v (u n)})

/-- Source normalized convergence (4.4) along the fixed labelled deletion
matching an arbitrary simple limit root. -/
theorem RootDeletion.normalized_followData_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (d : RootDeletion) (hd : d.Valid v)
    (hsimple : ∀ y, v.rootMeasure {y} ≤ 1) :
    TendstoLocallyUniformly
      (fun n z => (d.followData v (u n)).canonical z /
        (d.followData v (u n)).canonical (d.followPoint v (u n) : ℝ))
      (fun z => (d.data v).canonical z / (d.data v).canonical (d.point v : ℝ)) atTop := by
  apply normalized_canonical_continuity hb (d.followData_converges h hzero hvzero hd)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (d.followPoint_tendsto h hd))
  exact (d.data v).canonical_ne_zero_of_no_atom _ (d.no_atom_at_point v hd hsimple)

/-- Every simple limit atom admits matched actual approximating atoms and exact
root-deletion embeddings whose normalized entire functions converge locally
uniformly. No label reordering or additional analytic input is assumed. -/
theorem exists_matched_root_deletion_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hsimple : ∀ y, v.rootMeasure {y} ≤ 1)
    (x : ℝ) (hx : 0 < v.rootMeasure {x}) :
    ∃ (xN : ℕ → ℝ) (wN : ℕ → ExtendedInitial b),
      Tendsto xN atTop (𝓝 x) ∧
      ExtendedInitial.Converges wN (rootDeletedData v x hx) ∧
      (∀ᶠ n in atTop, (wN n).IsEmbedding ((u n).rootMeasure - Measure.dirac (xN n)) (u n).gamma1 ∧
        0 < (u n).rootMeasure {xN n}) ∧
      TendstoLocallyUniformly (fun n z => (wN n).canonical z / (wN n).canonical (xN n : ℝ))
        (rootInterpolation v x hx) atTop := by
  let d := Classical.choose (exists_validRootDeletion_of_atom v x hx)
  have hd := Classical.choose_spec (exists_validRootDeletion_of_atom v x hx)
  have hdp : d.point v = x := hd.2
  refine ⟨(fun n => d.followPoint v (u n)), (fun n => d.followData v (u n)), ?_, ?_, ?_, ?_⟩
  · simpa only [hdp] using d.followPoint_tendsto h hd.1
  · exact d.followData_converges h hzero hvzero hd.1
  · exact d.eventually_followData_isEmbedding h hd.1
  · change TendstoLocallyUniformly _ (fun z => (d.data v).canonical z / (d.data v).canonical (x : ℝ)) _
    simpa only [hdp] using d.normalized_followData_continuity hb h hzero hvzero hd.1 hsimple

/-- Removing either occurrence of an equal value in a sorted list leaves the
same list, with no sorting or reordering operation. -/
theorem antitone_eraseNatIndex_eq_of_eq {a : ℕ → ℝ} (ha : Antitone a)
    (i j : ℕ) (hij : a i = a j) :
    (fun k => a (eraseNatIndex i k)) = (fun k => a (eraseNatIndex j k)) := by
  suffices h : ∀ i j, i ≤ j → a i = a j →
      (fun k => a (eraseNatIndex i k)) = (fun k => a (eraseNatIndex j k)) by
    rcases le_total i j with hij' | hji'
    · exact h i j hij' hij
    · exact (h j i hji' hij.symm).symm
  intro i j hij hvalues
  funext k
  unfold eraseNatIndex
  split_ifs with hki hkj hkj
  · rfl
  · omega
  · have hik : i ≤ k := Nat.le_of_not_gt hki
    have hkj' : k + 1 ≤ j := by omega
    exact le_antisymm (ha (Nat.le_succ k))
      ((ha hik).trans_eq hvalues |>.trans (ha hkj'))
  · rfl

theorem ReciprocalTail.erase_eq_of_value_eq {b : ℝ} (a : ReciprocalTail b)
    (i j : ℕ) (hij : a.value i = a.value j) : a.erase i = a.erase j := by
  have he := antitone_eraseNatIndex_eq_of_eq a.ordered i j hij
  unfold ReciprocalTail.erase
  congr 1

theorem InnerRoots.erase_eq_of_value_eq {b : ℝ} (a : InnerRoots b)
    (i j : ℕ) (hij : a.value i = a.value j) : a.erase i = a.erase j := by
  have he := antitone_eraseNatIndex_eq_of_eq a.ordered i j hij
  unfold InnerRoots.erase
  congr 1

theorem ExtendedInitial.erasePosInner_eq_of_value_eq {b : ℝ} (w : ExtendedInitial b)
    (i j : ℕ) (hij : w.posInner.value i = w.posInner.value j) : w.erasePosInner i = w.erasePosInner j := by
  unfold ExtendedInitial.erasePosInner
  simp only [w.posInner.erase_eq_of_value_eq i j hij]

theorem ExtendedInitial.eraseNegInner_eq_of_value_eq {b : ℝ} (w : ExtendedInitial b)
    (i j : ℕ) (hij : w.negInner.value i = w.negInner.value j) : w.eraseNegInner i = w.eraseNegInner j := by
  unfold ExtendedInitial.eraseNegInner
  simp only [w.negInner.erase_eq_of_value_eq i j hij]

theorem ExtendedInitial.erasePosTail_eq_of_value_eq {b : ℝ} (w : ExtendedInitial b)
    (i j : ℕ) (hij : w.posTail.value i = w.posTail.value j) : w.erasePosTail i = w.erasePosTail j := by
  unfold ExtendedInitial.erasePosTail
  simp only [w.posTail.erase_eq_of_value_eq i j hij]

theorem ExtendedInitial.eraseNegTail_eq_of_value_eq {b : ℝ} (w : ExtendedInitial b)
    (i j : ℕ) (hij : w.negTail.value i = w.negTail.value j) : w.eraseNegTail i = w.eraseNegTail j := by
  unfold ExtendedInitial.eraseNegTail
  simp only [w.negTail.erase_eq_of_value_eq i j hij]

private def deletionRegion (d : RootDeletion) (b x : ℝ) : Prop :=
  match d with
  | .zero => x = 0
  | .posInner _ => 0 < x ∧ x < b
  | .negInner _ => -b < x ∧ x < 0
  | .posTail _ => b < x
  | .negTail _ => x < -b

private theorem RootDeletion.point_region {b : ℝ} (hb : 0 < b) (d : RootDeletion)
    (w : ExtendedInitial b) (hd : d.Valid w) : deletionRegion d b (d.point w) := by
  cases d with
  | zero => rfl
  | posInner k =>
    exact ⟨hd, (w.posInner.ordered (Nat.zero_le k)).trans_lt w.posInner.belowCutoff⟩
  | negInner k =>
    have hh := (w.negInner.ordered (Nat.zero_le k)).trans_lt w.negInner.belowCutoff
    change -b < -w.negInner.value k ∧ -w.negInner.value k < 0
    change 0 < w.negInner.value k at hd
    constructor <;> linarith
  | posTail k => exact w.posTail.cutoff_lt_inv hb hd
  | negTail k =>
    have hh := w.negTail.cutoff_lt_inv hb hd
    change -(w.negTail.value k)⁻¹ < -b
    linarith

/-- The deleted datum depends only on the root point, even if an equal
coordinate has more than one label. The sorted erasure identity proves this
without choosing a reordering of roots. -/
theorem RootDeletion.data_eq_of_point_eq {b : ℝ} (hb : 0 < b)
    (d e : RootDeletion) (w : ExtendedInitial b) (hd : d.Valid w) (he : e.Valid w)
    (hpoint : d.point w = e.point w) : d.data w = e.data w := by
  have hdloc := d.point_region hb w hd
  have heloc := e.point_region hb w he
  cases d <;> cases e
  all_goals dsimp only [deletionRegion, RootDeletion.point, RootDeletion.data] at hdloc heloc hpoint ⊢
  all_goals first
    | exact w.erasePosInner_eq_of_value_eq _ _ hpoint
    | exact w.eraseNegInner_eq_of_value_eq _ _ (neg_injective hpoint)
    | exact w.erasePosTail_eq_of_value_eq _ _ (inv_injective hpoint)
    | exact w.eraseNegTail_eq_of_value_eq _ _ (inv_injective (neg_injective hpoint))
    | exfalso
      try rcases hdloc with ⟨hd1, hd2⟩
      try rcases heloc with ⟨he1, he2⟩
      linarith

/-- The selected deletion agrees with every valid fixed-label deletion at the
same root. Equal sorted coordinates may be erased at either label. -/
theorem RootDeletion.data_eq_rootDeletedData {b : ℝ} (hb : 0 < b) (d : RootDeletion)
    (w : ExtendedInitial b) (hd : d.Valid w) (hx : 0 < w.rootMeasure {d.point w}) :
    d.data w = rootDeletedData w (d.point w) hx := by
  let e := Classical.choose (exists_validRootDeletion_of_atom w (d.point w) hx)
  have he := Classical.choose_spec (exists_validRootDeletion_of_atom w (d.point w) hx)
  exact d.data_eq_of_point_eq hb e w hd he.1 he.2.symm

/-- Each matched deleted tuple is eventually an actual labelled deletion in
its approximating array, including a padded label tending to zero. -/
theorem RootDeletion.eventually_followData_label {b : ℝ}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (d : RootDeletion) (hd : d.Valid v) :
    ∀ᶠ n in atTop, ∃ e : RootDeletion, e.Valid (u n) ∧
      e.point (u n) = d.followPoint v (u n) ∧ e.data (u n) = d.followData v (u n) := by
  cases d with
  | zero =>
    filter_upwards [h.2.2.2.2.1] with n hn
    let k := v.posInner.indices.card
    have hk : k < (u n).posInner.degree := by
      rw [hn.1]
      change v.posInner.indices.card < v.posInner.indices.card + v.posInner.zeroCount
      change 0 < v.posInner.zeroCount at hd
      omega
    by_cases hp : 0 < (u n).posInner.value k
    · refine ⟨.posInner k, hp, rfl, ?_⟩
      change (u n).erasePosInner k = (u n).erasePaddedPosInner k
      unfold ExtendedInitial.erasePaddedPosInner InnerRoots.erasePadded
      rw [ite_eq_left hp]
      rfl
    · have hvalue : (u n).posInner.value k = 0 :=
        le_antisymm (le_of_not_gt hp) ((u n).posInner.nonneg k)
      have hcard : (u n).posInner.indices.card ≤ k := Nat.le_of_not_gt (by
        simpa only [← (u n).posInner.positive_iff_lt_card] using hp)
      have hz : 0 < (u n).posInner.zeroCount := by unfold InnerRoots.degree at hk; omega
      refine ⟨.zero, hz, ?_, ?_⟩
      · exact hvalue.symm
      · change (u n).eraseZero = (u n).erasePaddedPosInner k
        unfold ExtendedInitial.erasePaddedPosInner InnerRoots.erasePadded
        rw [ite_eq_right hp]
        rfl
  | posInner k =>
    filter_upwards [(h.2.2.1 k).eventually_const_lt hd] with n hn
    exact ⟨.posInner k, hn, rfl, rfl⟩
  | negInner k =>
    filter_upwards [(h.2.2.2.1 k).eventually_const_lt hd] with n hn
    exact ⟨.negInner k, hn, rfl, rfl⟩
  | posTail k =>
    filter_upwards [(h.1 k).eventually_const_lt hd] with n hn
    exact ⟨.posTail k, hn, rfl, rfl⟩
  | negTail k =>
    filter_upwards [(h.2.1 k).eventually_const_lt hd] with n hn
    exact ⟨.negTail k, hn, rfl, rfl⟩

/-- The exact no-reordering bridge to the selected source deletion API. -/
theorem RootDeletion.eventually_followData_eq_rootDeletedData {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (d : RootDeletion) (hd : d.Valid v) :
    ∀ᶠ n in atTop, ∀ hx : 0 < (u n).rootMeasure {d.followPoint v (u n)},
      d.followData v (u n) = rootDeletedData (u n) (d.followPoint v (u n)) hx := by
  filter_upwards [d.eventually_followData_label h hd] with n hn hx
  obtain ⟨e, he, hep, hed⟩ := hn
  have hxe : 0 < (u n).rootMeasure {e.point (u n)} := by rwa [hep]
  have hh := e.data_eq_rootDeletedData hb (u n) he hxe
  simpa only [hep, hed] using hh

/-- Total extension in the reference point. At every actual atom this is
exactly the normalized source interpolation function; the extension only
avoids assumptions about finitely many initial approximating arrays. -/
def rootInterpolationAt {b : ℝ} (w : ExtendedInitial b) (x : ℝ) (z : ℂ) : ℂ :=
  if hx : 0 < w.rootMeasure {x} then rootInterpolation w x hx z else 0

theorem rootInterpolationAt_of_atom {b : ℝ} (w : ExtendedInitial b) (x : ℝ)
    (hx : 0 < w.rootMeasure {x}) (z : ℂ) :
    rootInterpolationAt w x z = rootInterpolation w x hx z := by
  simp only [rootInterpolationAt, dite_eq_left hx]

/-- Full normalized convergence (4.4) at an arbitrary simple limit atom, for
matched actual approximating atoms and the selected root-deletion API. -/
theorem exists_matched_rootInterpolation_continuity {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hsimple : ∀ y, v.rootMeasure {y} ≤ 1)
    (x : ℝ) (hx : 0 < v.rootMeasure {x}) :
    ∃ xN : ℕ → ℝ, Tendsto xN atTop (𝓝 x) ∧
      (∀ᶠ n in atTop, 0 < (u n).rootMeasure {xN n}) ∧
      TendstoLocallyUniformly (fun n => rootInterpolationAt (u n) (xN n))
        (rootInterpolation v x hx) atTop := by
  let d := Classical.choose (exists_validRootDeletion_of_atom v x hx)
  have hd := Classical.choose_spec (exists_validRootDeletion_of_atom v x hx)
  have hdp : d.point v = x := hd.2
  have hemb := d.eventually_followData_isEmbedding h hd.1
  refine ⟨(fun n => d.followPoint v (u n)), ?_, hemb.mono (fun _ hn => hn.2), ?_⟩
  · simpa only [hdp] using d.followPoint_tendsto h hd.1
  · have hl : TendstoLocallyUniformly
        (fun n z => (d.followData v (u n)).canonical z /
          (d.followData v (u n)).canonical (d.followPoint v (u n) : ℝ))
        (rootInterpolation v x hx) atTop := by
      change TendstoLocallyUniformly _ (fun z => (d.data v).canonical z / (d.data v).canonical (x : ℝ)) _
      simpa only [hdp] using d.normalized_followData_continuity hb h hzero hvzero hd.1 hsimple
    apply hl.congr_inseparable
    filter_upwards [hemb, d.eventually_followData_eq_rootDeletedData hb h hd.1] with n hn he z
    apply Inseparable.of_eq
    rw [rootInterpolationAt_of_atom _ _ hn.2, rootInterpolation, ← he hn.2]

/-- Original-source packaging of normalized interpolation convergence (4.4).
Lemma 4.2 discharges the limiting zero-defect premise. -/
theorem exists_matched_rootInterpolation_continuity_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ξ.Simple) (hsep : UniformSquareSeparation ξN)
    (x : ℝ) (hx : ξ.HasAtom x) :
    ∃ xN : ℕ → ℝ, Tendsto xN atTop (𝓝 x) ∧
      (∀ᶠ n in atTop, (ξN n).HasAtom (xN n)) ∧
      TendstoLocallyUniformly (fun n => rootInterpolationAt (u n) (xN n))
        (rootInterpolationAt v x) atTop := by
  have hxv : 0 < v.rootMeasure {x} := by rw [hroot]; exact hx
  obtain ⟨xN, hxN, hAtom, hllu⟩ := exists_matched_rootInterpolation_continuity hb h
    (fun n => (hemb n).2.2) (gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep)
    (by rw [hroot]; exact hsimple) x hxv
  refine ⟨xN, hxN, ?_, ?_⟩
  · filter_upwards [hAtom] with n hn
    change 0 < (ξN n).mass {xN n}
    rwa [← (hemb n).1]
  · exact hllu.congr_right (fun z => (rootInterpolationAt_of_atom v x hxv z).symm)

/-- Source square separation and the checked negative-root bound give uniform
local root uniqueness: two actual roots converging to the same point must
have the same label eventually. -/
theorem eventually_eq_of_matched_atoms {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsep : UniformSquareSeparation ξN) {xN yN : ℕ → ℝ} {x : ℝ}
    (hxN : Tendsto xN atTop (𝓝 x)) (hyN : Tendsto yN atTop (𝓝 x))
    (hxAtom : ∀ᶠ n in atTop, (ξN n).HasAtom (xN n))
    (hyAtom : ∀ᶠ n in atTop, (ξN n).HasAtom (yN n)) :
    ∀ᶠ n in atTop, xN n = yN n := by
  obtain ⟨e, he, hnonneg, hlimit, hseparation⟩ := hsep
  obtain ⟨B, hB, hnegative⟩ := uniform_inverse_negative_atom_of_converges hb h
  let R := |x| + 1
  let M := max 1 (max B ((2 * R + 1) * e 0))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M + 1 := by linarith
  have hxb := hxN.abs.eventually_lt_const (lt_add_one |x|)
  have hyb := hyN.abs.eventually_lt_const (lt_add_one |x|)
  have hdiff : Tendsto (fun n => |xN n - yN n|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hxN.sub hyN).abs
  filter_upwards [hxb, hyb, hdiff.eventually_lt_const (inv_pos.mpr hMpos), hxAtom, hyAtom]
    with n hxn hyn hsmall hxa hya
  by_contra hneq
  have hyu : 0 < (u n).rootMeasure {yN n} := by rw [hroot]; exact hya
  obtain ⟨d, hd, hdp⟩ := exists_validRootDeletion_of_atom (u n) (yN n) hyu
  have hdirac : Measure.dirac (yN n) ≤ (ξN n).mass := by
    rw [← hdp, ← hroot n]
    exact d.dirac_point_le (u n) hd
  have hinv : |xN n - yN n|⁻¹ ≤ M := by
    apply inverse_distance_to_inner_atom_le hR (ξN n) (xN n) (yN n) (e 0) B
      (hnonneg 0 le_rfl) hB hxa hdirac (Ne.symm hneq) (by dsimp only [R] at *; linarith) hyn
    · exact (hseparation n (xN n) hxa).trans
        (ENNReal.ofReal_le_ofReal (he (by simp) (abs_nonneg _) (abs_nonneg _)))
    · intro z hz hneg
      exact hnegative n z (by change 0 < (ξN n).mass {z} at hz; rwa [hroot n]) hneg
  have hpos : 0 < |xN n - yN n| := abs_pos.mpr (sub_ne_zero.mpr hneq)
  have hlarge : M + 1 < |xN n - yN n|⁻¹ := (lt_inv_comm₀ hMpos hpos).mpr hsmall
  linarith

/-- Normalized source convergence (4.4) for every actual root sequence
converging to a simple limit atom, rather than only the chosen matching. -/
theorem rootInterpolation_continuity_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimple : ξ.Simple) (hsep : UniformSquareSeparation ξN)
    {xN : ℕ → ℝ} {x : ℝ} (hxN : Tendsto xN atTop (𝓝 x))
    (hAtom : ∀ᶠ n in atTop, (ξN n).HasAtom (xN n)) (hx : ξ.HasAtom x) :
    TendstoLocallyUniformly (fun n => rootInterpolationAt (u n) (xN n))
      (rootInterpolationAt v x) atTop := by
  obtain ⟨yN, hyN, hyAtom, hllu⟩ := exists_matched_rootInterpolation_continuity_of_squareSeparation
    hb hemb h hroot hInfinite hsimple hsep x hx
  have heq := eventually_eq_of_matched_atoms hb h (fun n => (hemb n).1) hsep hxN hyN hAtom hyAtom
  apply hllu.congr_inseparable
  filter_upwards [heq] with n hn z
  exact Inseparable.of_eq (by rw [hn])

/-- The common interpolation estimate also holds for the limit family, by
normalized convergence and the same approximant constant. -/
theorem uniform_rootInterpolation_bound_with_limit_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n z x (hx : 0 < (u n).rootMeasure {x}),
        ‖rootInterpolation (u n) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      (∀ n L z x (hx : 0 < ((u n).spatialTruncate L).rootMeasure {x}),
        ‖rootInterpolation ((u n).spatialTruncate L) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      ∀ z x (hx : 0 < v.rootMeasure {x}),
        ‖rootInterpolation v x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_rootInterpolation_bound_of_squareSeparation hb hemb h hroot hInfinite hsimpleN hsep hη
  refine ⟨C, hC, (fun n z x hx => (hbound n z).1 x hx), (fun n L z x hx => (hbound n z).2 L x hx), ?_⟩
  intro z x hx
  have hxsrc : ξ.HasAtom x := by change 0 < ξ.mass {x}; rwa [← hroot]
  obtain ⟨xN, hxN, hAtom, hllu⟩ := exists_matched_rootInterpolation_continuity_of_squareSeparation
    hb hemb h hroot hInfinite hsimple hsep x hxsrc
  have hleft := (hllu.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)).norm
  have hright := (((hxN.pow 2).const_add (‖z‖ ^ 2)).const_mul η).rexp.const_mul C
  have hineq : ∀ᶠ n in atTop,
      ‖rootInterpolationAt (u n) (xN n) z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + xN n ^ 2)) := by
    filter_upwards [hAtom] with n hn
    have hxu : 0 < (u n).rootMeasure {xN n} := by rw [(hemb n).1]; exact hn
    rw [rootInterpolationAt_of_atom _ _ hxu]
    exact (hbound n z).1 (xN n) hxu
  have hh := le_of_tendsto_of_tendsto hleft hright hineq
  simpa only [rootInterpolationAt_of_atom v x hx z] using hh

/-- Fixed-index outer truncation, used to approximate a limiting spatial
truncation without moving or reordering its retained labels. -/
def ReciprocalTail.keepFirst {b : ℝ} (a : ReciprocalTail b) (m : ℕ) : ReciprocalTail b where
  value j := if j < m then a.value j else 0
  nonneg j := by split_ifs; exact a.nonneg j; exact le_rfl
  ordered := by
    intro i j hij
    dsimp only
    split_ifs with hj hi hi
    · exact a.ordered hij
    · omega
    · exact a.nonneg i
    · exact le_rfl
  belowCutoff := by
    split_ifs
    · exact a.belowCutoff
    · exact (a.nonneg 0).trans_lt a.belowCutoff
  squareSummable := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ a.squareSummable
    intro j
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (a.value j)

theorem ReciprocalTail.keepFirst_sq_tsum {b : ℝ} (a : ReciprocalTail b) (m : ℕ) :
    (∑' j, (a.keepFirst m).value j ^ 2) = ∑ j ∈ range m, a.value j ^ 2 := by
  rw [tsum_eq_sum (s := range m) (fun j hj => by
    simp only [ReciprocalTail.keepFirst, Finset.mem_range, not_lt] at hj ⊢
    rw [ite_eq_right (Nat.not_lt.mpr hj)]; norm_num)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ReciprocalTail.keepFirst, ite_eq_left (Finset.mem_range.mp hj)]

theorem ReciprocalTail.keepFirst_le {b : ℝ} (a : ReciprocalTail b) (m j : ℕ) :
    (a.keepFirst m).value j ≤ a.value j := by
  change (if j < m then a.value j else 0) ≤ a.value j
  split_ifs
  · exact le_rfl
  · exact a.nonneg j

theorem ReciprocalTail.countingMeasure_keepFirst_le {b : ℝ} (a : ReciprocalTail b)
    (m : ℕ) (sign : ℝ) : (a.keepFirst m).countingMeasure sign ≤ a.countingMeasure sign := by
  apply Measure.le_iff.mpr
  intro S hS
  simp only [ReciprocalTail.countingMeasure, Measure.sum_apply _ hS]
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : j < m
  · simp only [ReciprocalTail.keepFirst, ite_eq_left hj, le_refl]
  · simp only [ReciprocalTail.keepFirst, ite_eq_right hj, lt_self_iff_false, ite_false]
    exact bot_le

def ExtendedInitial.keepTails {b : ℝ} (w : ExtendedInitial b) (mp mn : ℕ) : ExtendedInitial b where
  posTail := w.posTail.keepFirst mp
  negTail := w.negTail.keepFirst mn
  posInner := w.posInner
  negInner := w.negInner
  zeroConvention := w.zeroConvention
  gamma1 := w.gamma1
  delta := (∑' j, (w.posTail.keepFirst mp).value j ^ 2) + (∑' j, (w.negTail.keepFirst mn).value j ^ 2)
  squareBound := le_rfl

theorem ExtendedInitial.keepTails_minorant {b : ℝ} (w : ExtendedInitial b) (mp mn : ℕ) :
    CanonicalCoordinateMinorant (w.keepTails mp mn) w := by
  refine ⟨?_, rfl, le_rfl, w.posTail.keepFirst_le mp, w.negTail.keepFirst_le mn⟩
  exact sub_self _

theorem ExtendedInitial.rootMeasure_keepTails_le {b : ℝ} (w : ExtendedInitial b) (mp mn : ℕ) :
    (w.keepTails mp mn).rootMeasure ≤ w.rootMeasure := by
  rw [rootMeasure_eq_inner_add_tail, rootMeasure_eq_inner_add_tail]
  change innerRootMeasure w + (w.posTail.keepFirst mp).countingMeasure 1 +
    (w.negTail.keepFirst mn).countingMeasure (-1) ≤ _
  exact add_le_add (add_le_add le_rfl (w.posTail.countingMeasure_keepFirst_le mp 1))
    (w.negTail.countingMeasure_keepFirst_le mn (-1))

 
theorem ExtendedInitial.Converges.keepTails {b : ℝ} {u : ℕ → ExtendedInitial b}
    {v : ExtendedInitial b} (h : ExtendedInitial.Converges u v) (mp mn : ℕ) :
    ExtendedInitial.Converges (fun n => (u n).keepTails mp mn) (v.keepTails mp mn) := by
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  · intro j
    by_cases hj : j < mp
    · simpa only [ExtendedInitial.keepTails, ReciprocalTail.keepFirst, ite_eq_left hj] using h.1 j
    · simpa only [ExtendedInitial.keepTails, ReciprocalTail.keepFirst, ite_eq_right hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro j
    by_cases hj : j < mn
    · simpa only [ExtendedInitial.keepTails, ReciprocalTail.keepFirst, ite_eq_left hj] using h.2.1 j
    · simpa only [ExtendedInitial.keepTails, ReciprocalTail.keepFirst, ite_eq_right hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · change Tendsto (fun n => (∑' j, ((u n).posTail.keepFirst mp).value j ^ 2) +
        (∑' j, ((u n).negTail.keepFirst mn).value j ^ 2)) _ _
    simp only [ReciprocalTail.keepFirst_sq_tsum]
    simpa only [ExtendedInitial.keepTails, ReciprocalTail.keepFirst_sq_tsum] using
      (tendsto_finsetSum (range mp) (fun j _ => (h.1 j).pow 2)).add
        (tendsto_finsetSum (range mn) (fun j _ => (h.2.1 j).pow 2))

/-- Every positive spatial cutoff is a fixed finite prefix of each sorted
reciprocal tail. Atom-free boundary assumptions are unnecessary for this bridge. -/
theorem ReciprocalTail.spatialTruncate_eq_keepFirst {b : ℝ} (a : ReciprocalTail b)
    {L : ℝ} (hL : 0 < L) : ∃ m, a.spatialTruncate L = a.keepFirst m := by
  have ht : Tendsto a.value atTop (𝓝 0) := by
    have hh := tendsto_abs_of_summable_sq a.squareSummable
    simpa only [abs_of_nonneg (a.nonneg _)] using hh
  have hex : ∃ j, a.value j ≤ L⁻¹ := (ht.eventually_le_const (inv_pos.mpr hL)).exists
  let m := Nat.find hex
  have hm : a.value m ≤ L⁻¹ := Nat.find_spec hex
  have he : (a.spatialTruncate L).value = (a.keepFirst m).value := by
    funext j
    by_cases hj : j < m
    · have hjlt : L⁻¹ < a.value j := lt_of_not_ge (Nat.find_min hex hj)
      simp only [ReciprocalTail.spatialTruncate_value, ReciprocalTail.keepFirst, ite_eq_left hjlt, ite_eq_left hj]
    · have hjle : a.value j ≤ L⁻¹ := (a.ordered (Nat.le_of_not_gt hj)).trans hm
      simp only [ReciprocalTail.spatialTruncate_value, ReciprocalTail.keepFirst,
        ite_eq_right (not_lt.mpr hjle), ite_eq_right hj]
  refine ⟨m, ?_⟩
  unfold ReciprocalTail.spatialTruncate ReciprocalTail.keepFirst at he ⊢
  congr 1

theorem ExtendedInitial.spatialTruncate_eq_keepTails {b : ℝ} (w : ExtendedInitial b)
    {L : ℝ} (hL : 0 < L) : ∃ mp mn, w.spatialTruncate L = w.keepTails mp mn := by
  obtain ⟨mp, hp⟩ := w.posTail.spatialTruncate_eq_keepFirst hL
  obtain ⟨mn, hn⟩ := w.negTail.spatialTruncate_eq_keepFirst hL
  refine ⟨mp, mn, ?_⟩
  unfold ExtendedInitial.spatialTruncate ExtendedInitial.keepTails
  simp only [hp, hn]

/-- The common normalized estimate is stable under exact coordinate subdata
whose mass is dominated by the original approximating configuration. -/
theorem uniform_rootInterpolation_subdata_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    (h : ExtendedInitial.Converges u v) (hzero : ∀ n, (u n).gamma2 = 0)
    (hvzero : v.gamma2 = 0) (hroot : ∀ n, (u n).rootMeasure = (ξN n).mass)
    (hsimple : ∀ n, (ξN n).Simple) (hsep : UniformSquareSeparation ξN)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n w, CanonicalCoordinateMinorant w (u n) →
      w.rootMeasure ≤ (ξN n).mass → ∀ x (hx : 0 < w.rootMeasure {x}) z,
      ‖rootInterpolation w x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  obtain ⟨Cn, hCn, hn⟩ := uniform_norm_canonical_minorant_le_exp hb h hzero hvzero hη
  obtain ⟨Cd, hCd, hd⟩ := uniform_deleted_denominator_bound_of_subdata hb h hzero hvzero hroot hsimple hsep hη
  refine ⟨Cn * Cd, mul_pos hCn hCd, ?_⟩
  intro n w hw hmeasure x hx z
  have hnum := hn n (rootDeletedData w x hx) ((rootDeletedData_minorant w x hx).trans hw) z
  have hden := hd n w hw hmeasure x hx
  rw [rootInterpolation, norm_div, div_eq_mul_inv]
  apply (mul_le_mul hnum hden (by positivity) (by positivity)).trans_eq
  rw [mul_add, Real.exp_add]
  ring

/-- The normalized estimate (4.3) for all positive-cutoff truncations of the
limit configuration, with one constant independent of the cutoff and root.
Fixed-prefix approximation avoids an atom-free boundary hypothesis. -/
theorem uniform_limit_truncated_rootInterpolation_bound {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ L, 0 < L → ∀ z x (hx : 0 < (v.spatialTruncate L).rootMeasure {x}),
      ‖rootInterpolation (v.spatialTruncate L) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  have hzero : ∀ n, (u n).gamma2 = 0 := fun n => (hemb n).2.2
  have hvzero := gamma2_eq_zero_of_uniformSquareSeparation hemb h hroot hInfinite hsep
  obtain ⟨C, hC, hbound⟩ := uniform_rootInterpolation_subdata_bound hb h hzero hvzero
    (fun n => (hemb n).1) hsimpleN hsep hη
  refine ⟨C, hC, ?_⟩
  intro L hL z x hx
  obtain ⟨mp, mn, heq⟩ := v.spatialTruncate_eq_keepTails hL
  have hc : ExtendedInitial.Converges (fun n => (u n).keepTails mp mn) (v.spatialTruncate L) := by
    rw [heq]
    exact h.keepTails mp mn
  have hs : ∀ y, (v.spatialTruncate L).rootMeasure {y} ≤ 1 := by
    intro y
    apply ((v.rootMeasure_spatialTruncate_le L) {y}).trans
    rw [hroot]
    exact hsimple y
  obtain ⟨xN, hxN, hAtom, hllu⟩ := exists_matched_rootInterpolation_continuity hb hc
    (fun n => ((u n).keepTails_minorant mp mn).gamma2_zero) (v.spatialTruncate_gamma2 L) hs x hx
  have hleft := (hllu.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)).norm
  have hright := (((hxN.pow 2).const_add (‖z‖ ^ 2)).const_mul η).rexp.const_mul C
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hAtom] with n hn
  rw [rootInterpolationAt_of_atom _ _ hn]
  exact hbound n _ ((u n).keepTails_minorant mp mn)
    (((u n).rootMeasure_keepTails_le mp mn).trans_eq (hemb n).1) (xN n) hn z

/-- The complete four-family normalized interpolation estimate (4.3):
approximants, their truncations, the limit, and its positive-cutoff truncations. -/
theorem uniform_rootInterpolation_four_families_bound_of_squareSeparation {b : ℝ} (hb : 0 < b)
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b} {ξN : ℕ → Configuration}
    {ξ : Configuration} {r : ℕ → ℝ}
    (hemb : ∀ n, (u n).IsEmbedding (ξN n).mass (r n))
    (h : ExtendedInitial.Converges u v) (hroot : v.rootMeasure = ξ.mass)
    (hInfinite : ξ.Infinite) (hsimpleN : ∀ n, (ξN n).Simple) (hsimple : ξ.Simple)
    (hsep : UniformSquareSeparation ξN) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ExtendedInitial b, (w = v ∨ ∃ n, w = u n) → ∀ z,
      (∀ x (hx : 0 < w.rootMeasure {x}),
        ‖rootInterpolation w x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2))) ∧
      ∀ L, 0 < L → ∀ x (hx : 0 < (w.spatialTruncate L).rootMeasure {x}),
        ‖rootInterpolation (w.spatialTruncate L) x hx z‖ ≤ C * Real.exp (η * (‖z‖ ^ 2 + x ^ 2)) := by
  obtain ⟨C₀, hC₀, hu, hut, hv⟩ := uniform_rootInterpolation_bound_with_limit_of_squareSeparation
    hb hemb h hroot hInfinite hsimpleN hsimple hsep hη
  obtain ⟨C₁, hC₁, hvt⟩ := uniform_limit_truncated_rootInterpolation_bound
    hb hemb h hroot hInfinite hsimpleN hsimple hsep hη
  have hraise₀ : ∀ a : ℝ, C₀ * Real.exp a ≤ max C₀ C₁ * Real.exp a :=
    fun a => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos a).le
  have hraise₁ : ∀ a : ℝ, C₁ * Real.exp a ≤ max C₀ C₁ * Real.exp a :=
    fun a => mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos a).le
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro w hw z
  rcases hw with rfl | ⟨n, rfl⟩
  · exact ⟨fun x hx => (hv z x hx).trans (hraise₀ _),
      fun L hL x hx => (hvt L hL z x hx).trans (hraise₁ _)⟩
  · exact ⟨fun x hx => (hu n z x hx).trans (hraise₀ _),
      fun L _hL x hx => (hut n L z x hx).trans (hraise₀ _)⟩

/-- Every fixed reciprocal coordinate is eventually retained by expanding
spatial cutoffs. -/
theorem ReciprocalTail.eventually_spatialTruncate_value_eq {b : ℝ} (a : ReciprocalTail b)
    {LN : ℕ → ℝ} (hL : Tendsto LN atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, (a.spatialTruncate (LN n)).value j = a.value j := by
  by_cases hj : 0 < a.value j
  · filter_upwards [hL.eventually_gt_atTop (max 0 (a.value j)⁻¹)] with n hn
    have hLn : 0 < LN n := (le_max_left _ _).trans_lt hn
    have hkeep : (LN n)⁻¹ < a.value j :=
      (inv_lt_comm₀ hLn hj).mpr ((le_max_right _ _).trans_lt hn)
    exact ite_eq_left hkeep
  · have hz : a.value j = 0 := le_antisymm (le_of_not_gt hj) (a.nonneg j)
    exact Eventually.of_forall (fun n => by simp only [ReciprocalTail.spatialTruncate_value, hz, ite_self])



theorem ExtendedInitial.spatialTruncate_converges {b : ℝ} (w : ExtendedInitial b)
    (hzero : w.gamma2 = 0) {LN : ℕ → ℝ} (hL : Tendsto LN atTop atTop) :
    ExtendedInitial.Converges (fun n => w.spatialTruncate (LN n)) w := by
  have hcoord (a : ReciprocalTail b) (j : ℕ) :
      Tendsto (fun n => (a.spatialTruncate (LN n)).value j) atTop (𝓝 (a.value j)) :=
    tendsto_const_nhds.congr' ((a.eventually_spatialTruncate_value_eq hL j).mono (fun _ hn => hn.symm))
  have hsum (a : ReciprocalTail b) :
      Tendsto (fun n => ∑' j, (a.spatialTruncate (LN n)).value j ^ 2) atTop
        (𝓝 (∑' j, a.value j ^ 2)) := by
    apply tendsto_tsum_of_dominated_convergence a.squareSummable (fun j => (hcoord a j).pow 2)
    exact Eventually.of_forall (fun n j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ ((a.spatialTruncate (LN n)).nonneg j) (a.spatialTruncate_le (LN n) j) 2)
  refine ⟨hcoord w.posTail, hcoord w.negTail, fun _ => tendsto_const_nhds,
    fun _ => tendsto_const_nhds, Eventually.of_forall (fun _ => ⟨rfl, rfl⟩), tendsto_const_nhds, ?_⟩
  have hd : w.tailSquares = w.delta := by unfold ExtendedInitial.gamma2 at hzero; linarith
  simpa only [ExtendedInitial.spatialTruncate, ← hd, ExtendedInitial.tailSquares] using
    (hsum w.posTail).add (hsum w.negTail)

theorem RootDeletion.eventually_followPoint_spatialTruncate_eq {b : ℝ}
    (d : RootDeletion) (w : ExtendedInitial b) {LN : ℕ → ℝ}
    (hL : Tendsto LN atTop atTop) :
    ∀ᶠ n in atTop, d.followPoint w (w.spatialTruncate (LN n)) = d.point w := by
  cases d with
  | zero => exact Eventually.of_forall (fun _ => w.posInner.value_card_eq_zero)
  | posInner k => exact Eventually.of_forall (fun _ => rfl)
  | negInner k => exact Eventually.of_forall (fun _ => rfl)
  | posTail k =>
    filter_upwards [w.posTail.eventually_spatialTruncate_value_eq hL k] with n hn
    exact congrArg (fun r : ℝ => r⁻¹) hn
  | negTail k =>
    filter_upwards [w.negTail.eventually_spatialTruncate_value_eq hL k] with n hn
    exact congrArg (fun r : ℝ => -r⁻¹) hn

/-- The spatial-truncation analogue of (4.4), along every sequence of expanding
cutoffs, at each simple root. Exact source cutoffs are covered without an
extra atom-free boundary assumption in the parameter argument. -/
theorem rootInterpolation_spatialTruncate_continuity {b : ℝ} (hb : 0 < b)
    (w : ExtendedInitial b) (hzero : w.gamma2 = 0) (hsimple : ∀ y, w.rootMeasure {y} ≤ 1)
    {LN : ℕ → ℝ} (hL : Tendsto LN atTop atTop) (x : ℝ) (hx : 0 < w.rootMeasure {x}) :
    TendstoLocallyUniformly (fun n => rootInterpolationAt (w.spatialTruncate (LN n)) x)
      (rootInterpolation w x hx) atTop := by
  let d := Classical.choose (exists_validRootDeletion_of_atom w x hx)
  have hd := Classical.choose_spec (exists_validRootDeletion_of_atom w x hx)
  have hdp : d.point w = x := hd.2
  have hc := w.spatialTruncate_converges hzero hL
  have hemb := d.eventually_followData_isEmbedding hc hd.1
  have hl : TendstoLocallyUniformly
      (fun n z => (d.followData w (w.spatialTruncate (LN n))).canonical z /
        (d.followData w (w.spatialTruncate (LN n))).canonical
          (d.followPoint w (w.spatialTruncate (LN n)) : ℝ)) (rootInterpolation w x hx) atTop := by
    change TendstoLocallyUniformly _ (fun z => (d.data w).canonical z / (d.data w).canonical (x : ℝ)) _
    simpa only [hdp] using d.normalized_followData_continuity hb hc
      (fun n => w.spatialTruncate_gamma2 (LN n)) hzero hd.1 hsimple
  apply hl.congr_inseparable
  filter_upwards [hemb, d.eventually_followData_eq_rootDeletedData hb hc hd.1,
    d.eventually_followPoint_spatialTruncate_eq w hL] with n hn he hp z
  apply Inseparable.of_eq
  have hxN : 0 < (w.spatialTruncate (LN n)).rootMeasure {x} := by
    have hh := hn.2
    rwa [hp, hdp] at hh
  rw [rootInterpolationAt_of_atom _ _ hxN, rootInterpolation]
  have hpn : d.followPoint w (w.spatialTruncate (LN n)) = x := hp.trans hdp
  have hdata := he hn.2
  simpa only [hpn] using congrArg
    (fun a : ExtendedInitial b => a.canonical z / a.canonical (x : ℝ)) hdata

end
end InfiniteDyson
