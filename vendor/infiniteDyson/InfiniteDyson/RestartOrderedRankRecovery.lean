module

public import InfiniteDyson.RestartParameterRecovery
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Ordered rank recovery with multiplicity, for the root-coordinate step
in Assiotis–Li v1 Lemma 6.16. -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace InfiniteDyson
noncomputable section

/-- Count labels strictly above a threshold, retaining every multiplicity. -/
def orderedThresholdCount (a : ℕ → ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∑' j, if c < a j then 1 else 0

private theorem rank_count_lower {a : ℕ → ℝ} (ha : Antitone a) {c : ℝ} {j : ℕ}
    (hc : c < a j) : (j+1 : ℕ) ≤ orderedThresholdCount a c := by
  have hsum := ENNReal.sum_le_tsum (f := fun k => if c < a k then (1:ℝ≥0∞) else 0)
    (Finset.range (j+1))
  have he : (∑ k ∈ Finset.range (j+1), if c < a k then (1:ℝ≥0∞) else 0) = (j+1:ℕ) := by
    have hk : ∀ k ∈ Finset.range (j+1), c < a k := fun k hk => hc.trans_le
      (ha (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    calc
      _ = ∑ k ∈ Finset.range (j+1), (1:ℝ≥0∞) := Finset.sum_congr rfl (fun k hk' => ite_eq_left (hk k hk'))
      _ = _ := by simp
  exact he ▸ hsum

private theorem rank_count_upper {a : ℕ → ℝ} (ha : Antitone a) {c : ℝ} {j : ℕ}
    (hc : a j ≤ c) : orderedThresholdCount a c ≤ (j : ℝ≥0∞) := by
  unfold orderedThresholdCount
  rw [tsum_eq_sum (s := Finset.range j) (fun k hk => ?_)]
  · calc
      _ ≤ ∑ k ∈ Finset.range j, (1:ℝ≥0∞) := Finset.sum_le_sum (fun k hk => by split_ifs <;> norm_num)
      _ = _ := by simp
  · have hjk : j ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    exact ite_eq_right (not_lt_of_ge ((ha hjk).trans hc))

/-- Dense threshold counts recover each ordered nonnegative coordinate.
Strict counts retain multiplicity and permit repeated limiting values. -/
theorem tendsto_ordered_coordinates_of_threshold_counts
    (a : ℕ → ℝ) (an : ℕ → ℕ → ℝ) (ha : Antitone a) (han : ∀ n, Antitone (an n))
    (hpos : ∀ j, 0 ≤ a j) (hnpos : ∀ n j, 0 ≤ an n j)
    {D : Set ℝ} (hD : Dense D)
    (hcount : ∀ c ∈ D, 0 < c → ∀ᶠ n in atTop,
      orderedThresholdCount (an n) c = orderedThresholdCount a c) (j : ℕ) :
    Tendsto (fun n => an n j) atTop (𝓝 (a j)) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l < 0
    · exact Eventually.of_forall fun n => hl0.trans_le (hnpos n j)
    · obtain ⟨c, hcD, hlc, hc⟩ := hD.exists_between hl
      have hc0 : 0 < c := (le_of_not_gt hl0).trans_lt hlc
      filter_upwards [hcount c hcD hc0] with n hn
      have hcj : c < an n j := by
        by_contra hh
        have h₁ := rank_count_lower ha hc
        have h₂ := rank_count_upper (han n) (le_of_not_gt hh)
        rw [hn] at h₂
        have hb := h₁.trans h₂
        have hbad : j+1 ≤ j := by exact_mod_cast hb
        omega
      exact hlc.trans hcj
  · intro r hr
    obtain ⟨c, hcD, hc, hcr⟩ := hD.exists_between hr
    have hc0 : 0 < c := (hpos j).trans_lt hc
    filter_upwards [hcount c hcD hc0] with n hn
    have hcj : an n j ≤ c := by
      by_contra hh
      have h₁ := rank_count_lower (han n) (lt_of_not_ge hh)
      have h₂ := rank_count_upper ha hc.le
      rw [hn] at h₁
      have hb := h₁.trans h₂
      have hbad : j+1 ≤ j := by exact_mod_cast hb
      omega
    exact hcj.trans_lt hcr


/-- Exact bridge from labelled positive-tail ranks to actual spatial
interval counts; repeated roots are counted once per label. -/
theorem ExtendedInitial.positiveTail_thresholdCount_eq_mass
    {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    orderedThresholdCount v.posTail.value c = v.rootMeasure (Ioo b c⁻¹) := by
  have hpi : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ioo b c⁻¹) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : v.posInner.value j ∉ Ioo b c⁻¹ := by
      intro hx
      have hh := (v.posInner.ordered (Nat.zero_le j)).trans_lt v.posInner.belowCutoff
      linarith [hx.1]
    simp [hm]
  have hni : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ioo b c⁻¹) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : -v.negInner.value j ∉ Ioo b c⁻¹ := by
      intro hx
      linarith [v.negInner.nonneg j, hx.1]
    simp [hm]
  have hpt : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) (Ioo b c⁻¹) =
      orderedThresholdCount v.posTail.value c := by
    rw [Measure.sum_apply_of_countable]
    apply tsum_congr
    intro j
    by_cases hj : 0 < v.posTail.value j
    · have he : (v.posTail.value j)⁻¹ ∈ Ioo b c⁻¹ ↔ c < v.posTail.value j := by
        constructor
        · exact fun hx => (inv_lt_inv₀ hj hc).mp hx.2
        · exact fun hx => ⟨v.posTail.cutoff_lt_inv hb hj, (inv_lt_inv₀ hj hc).mpr hx⟩
      simp only [ite_eq_left hj, Measure.dirac_apply, indicator_apply, Pi.one_apply, he]
    · have hn : ¬c < v.posTail.value j := fun hh => hj (hc.trans hh)
      simp [hj, hn]
  have hnt : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) (Ioo b c⁻¹) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.negTail.value j
    · have hm : -(v.negTail.value j)⁻¹ ∉ Ioo b c⁻¹ := by
        intro hx
        have := inv_pos.mpr hj
        linarith [hx.1]
      simp [hj, hm]
    · simp [hj]
  have hz : (Measure.dirac (0:ℝ)) (Ioo b c⁻¹) = 0 := by simp [not_lt_of_ge hb.le]
  unfold ExtendedInitial.rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hpi, hni, hpt, hnt, Measure.smul_apply, hz]
  simp



/-- Inner positive ranks are actual interval counts as well. -/
theorem ExtendedInitial.positiveInner_thresholdCount_eq_mass
    {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    orderedThresholdCount v.posInner.value c = v.rootMeasure (Ioo c b) := by
  have hpi : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ioo c b) =
      orderedThresholdCount v.posInner.value c := by
    rw [Measure.finsetSum_apply, orderedThresholdCount,
      tsum_eq_sum (s := v.posInner.indices) (fun k hk => ?_)]
    · apply Finset.sum_congr rfl
      intro j hj
      have he : v.posInner.value j ∈ Ioo c b ↔ c < v.posInner.value j :=
        ⟨fun hx => hx.1, fun hx => ⟨hx,
          (v.posInner.ordered (Nat.zero_le j)).trans_lt v.posInner.belowCutoff⟩⟩
      simp only [Measure.dirac_apply, indicator_apply, Pi.one_apply, he]
    · have hk0 : ¬0 < v.posInner.value k := by
        simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, mem_ofPred_eq] using hk
      exact ite_eq_right (fun hh => hk0 (hc.trans hh))
  have hni : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ioo c b) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : -v.negInner.value j ∉ Ioo c b := by intro hx; linarith [v.negInner.nonneg j, hx.1]
    simp [hm]
  have hpt : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) (Ioo c b) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.posTail.value j
    · have hm : (v.posTail.value j)⁻¹ ∉ Ioo c b := by
        intro hx
        exact not_lt_of_ge (v.posTail.cutoff_lt_inv hb hj).le hx.2
      simp [hj, hm]
    · simp [hj]
  have hnt : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) (Ioo c b) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.negTail.value j
    · have hm : -(v.negTail.value j)⁻¹ ∉ Ioo c b := by
        intro hx
        have := inv_pos.mpr hj
        linarith [hx.1]
      simp [hj, hm]
    · simp [hj]
  have hz : (Measure.dirac (0:ℝ)) (Ioo c b) = 0 := by simp [not_lt_of_ge hc.le]
  unfold ExtendedInitial.rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hpi, hni, hpt, hnt, Measure.smul_apply, hz]
  simp


/-- Negative tail ranks as literal negative spatial interval counts. -/
theorem ExtendedInitial.negativeTail_thresholdCount_eq_mass
    {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    orderedThresholdCount v.negTail.value c = v.rootMeasure (Ioo (-c⁻¹) (-b)) := by
  have hpi : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ioo (-c⁻¹) (-b)) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : v.posInner.value j ∉ Ioo (-c⁻¹) (-b) := by
      intro hx; linarith [v.posInner.nonneg j, hx.2]
    simp [hm]
  have hni : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ioo (-c⁻¹) (-b)) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : -v.negInner.value j ∉ Ioo (-c⁻¹) (-b) := by
      intro hx
      have := (v.negInner.ordered (Nat.zero_le j)).trans_lt v.negInner.belowCutoff
      linarith [hx.2]
    simp [hm]
  have hpt : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) (Ioo (-c⁻¹) (-b)) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.posTail.value j
    · have hm : (v.posTail.value j)⁻¹ ∉ Ioo (-c⁻¹) (-b) := by
        intro hx; have := inv_pos.mpr hj; linarith [hx.2]
      simp [hj, hm]
    · simp [hj]
  have hnt : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) (Ioo (-c⁻¹) (-b)) =
      orderedThresholdCount v.negTail.value c := by
    rw [Measure.sum_apply_of_countable]
    apply tsum_congr
    intro j
    by_cases hj : 0 < v.negTail.value j
    · have he : -(v.negTail.value j)⁻¹ ∈ Ioo (-c⁻¹) (-b) ↔ c < v.negTail.value j := by
        constructor
        · intro hx
          exact (inv_lt_inv₀ hj hc).mp (by linarith [hx.1])
        · intro hx
          have hh := (inv_lt_inv₀ hj hc).mpr hx
          have hh' := v.negTail.cutoff_lt_inv hb hj
          constructor <;> linarith
      simp only [ite_eq_left hj, Measure.dirac_apply, indicator_apply, Pi.one_apply, he]
    · have hn : ¬c < v.negTail.value j := fun hh => hj (hc.trans hh)
      simp [hj, hn]
  have hz : (Measure.dirac (0:ℝ)) (Ioo (-c⁻¹) (-b)) = 0 := by simp [not_lt_of_ge hb.le]
  unfold ExtendedInitial.rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hpi, hni, hpt, hnt, Measure.smul_apply, hz]
  simp

/-- Negative inner ranks as literal negative spatial interval counts. -/
theorem ExtendedInitial.negativeInner_thresholdCount_eq_mass
    {b : ℝ} (v : ExtendedInitial b) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    orderedThresholdCount v.negInner.value c = v.rootMeasure (Ioo (-b) (-c)) := by
  have hpi : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) (Ioo (-b) (-c)) = 0 := by
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hm : v.posInner.value j ∉ Ioo (-b) (-c) := by intro hx; linarith [v.posInner.nonneg j, hx.2]
    simp [hm]
  have hni : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) (Ioo (-b) (-c)) =
      orderedThresholdCount v.negInner.value c := by
    rw [Measure.finsetSum_apply, orderedThresholdCount,
      tsum_eq_sum (s := v.negInner.indices) (fun k hk => ?_)]
    · apply Finset.sum_congr rfl
      intro j hj
      have he : -v.negInner.value j ∈ Ioo (-b) (-c) ↔ c < v.negInner.value j := by
        constructor
        · intro hx; linarith [hx.2]
        · intro hx
          have := (v.negInner.ordered (Nat.zero_le j)).trans_lt v.negInner.belowCutoff
          constructor <;> linarith
      simp only [Measure.dirac_apply, indicator_apply, Pi.one_apply, he]
    · have hk0 : ¬0 < v.negInner.value k := by
        simpa only [InnerRoots.indices, Set.Finite.mem_toFinset, mem_ofPred_eq] using hk
      exact ite_eq_right (fun hh => hk0 (hc.trans hh))
  have hpt : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) (Ioo (-b) (-c)) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.posTail.value j
    · have hm : (v.posTail.value j)⁻¹ ∉ Ioo (-b) (-c) := by
        intro hx; have := inv_pos.mpr hj; linarith [hx.2]
      simp [hj, hm]
    · simp [hj]
  have hnt : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) (Ioo (-b) (-c)) = 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    by_cases hj : 0 < v.negTail.value j
    · have hm : -(v.negTail.value j)⁻¹ ∉ Ioo (-b) (-c) := by
        intro hx; have := v.negTail.cutoff_lt_inv hb hj; linarith [hx.1]
      simp [hj, hm]
    · simp [hj]
  have hz : (Measure.dirac (0:ℝ)) (Ioo (-b) (-c)) = 0 := by simp [not_lt_of_ge hc.le]
  unfold ExtendedInitial.rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply,
    hpi, hni, hpt, hnt, Measure.smul_apply, hz]
  simp

private theorem rootMeasure_singleton_zero_of_no_label
    {b : ℝ} (v : ExtendedInitial b) {x : ℝ} (hx : x ≠ 0)
    (hpi : ∀ j, v.posInner.value j ≠ x) (hni : ∀ j, -v.negInner.value j ≠ x)
    (hpt : ∀ j, (v.posTail.value j)⁻¹ ≠ x) (hnt : ∀ j, -(v.negTail.value j)⁻¹ ≠ x) :
    v.rootMeasure {x} = 0 := by
  have hp : (∑ j ∈ v.posInner.indices, Measure.dirac (v.posInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero (fun j hj => by simp [hpi j])
  have hn : (∑ j ∈ v.negInner.indices, Measure.dirac (-v.negInner.value j)) {x} = 0 := by
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero (fun j hj => by simp [hni j])
  have hP : (Measure.sum (fun j => if 0 < v.posTail.value j then
      Measure.dirac (v.posTail.value j)⁻¹ else 0)) {x} = 0 := by
    rw [Measure.sum_apply_of_countable]
    exact ENNReal.tsum_eq_zero.mpr (fun j => by split_ifs <;> simp [hpt j])
  have hN : (Measure.sum (fun j => if 0 < v.negTail.value j then
      Measure.dirac (-(v.negTail.value j)⁻¹) else 0)) {x} = 0 := by
    rw [Measure.sum_apply_of_countable]
    exact ENNReal.tsum_eq_zero.mpr (fun j => by split_ifs <;> simp [hnt j])
  unfold ExtendedInitial.rootMeasure
  rw [Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply, hp, hn, hP, hN,
    Measure.smul_apply]
  simp [hx.symm]

/-- The positive reciprocal-tail coordinate recovery in Lemma 6.16.
Only vague convergence and the exact root-measure correspondences are
needed; roots may repeat and no scalar-statistic convergence is assumed. -/
theorem positiveTail_coordinates_tendsto_of_vague
    {b : ℝ} (hb : 0 < b) {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, (u n).rootMeasure = (ξn n).mass) (hv : v.rootMeasure = ξ.mass)
    (h : Tendsto ξn atTop (𝓝 ξ)) (j : ℕ) :
    Tendsto (fun n => (u n).posTail.value j) atTop (𝓝 (v.posTail.value j)) := by
  let bad : Set ℝ := range v.posTail.value ∪ range (fun k => (v.posInner.value k)⁻¹)
  have hdense : Dense badᶜ := ((countable_range v.posTail.value).union
    (countable_range (fun k => (v.posInner.value k)⁻¹))).dense_compl ℝ
  apply tendsto_ordered_coordinates_of_threshold_counts v.posTail.value
    (fun n => (u n).posTail.value) v.posTail.ordered (fun n => (u n).posTail.ordered)
    v.posTail.nonneg (fun n => (u n).posTail.nonneg) hdense _ j
  intro c hc hcpos
  have hcT : ∀ k, v.posTail.value k ≠ c := fun k he => hc (Or.inl ⟨k, he⟩)
  have hcI : ∀ k, (v.posInner.value k)⁻¹ ≠ c := fun k he => hc (Or.inr ⟨k, he⟩)
  have hcx : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hno : ξ.mass {c⁻¹} = 0 := by
    rw [← hv]
    apply rootMeasure_singleton_zero_of_no_label v hcx.ne'
    · intro k he
      apply hcI k
      rw [he, inv_inv]
    · intro k he
      have := v.negInner.nonneg k
      linarith
    · intro k he
      apply hcT k
      exact inv_injective he
    · intro k he
      have := inv_nonneg.mpr (v.negTail.nonneg k)
      linarith
  have hcut : ξ.mass {b} = 0 := by
    rw [← hv]
    exact v.rootMeasure_singleton_eq_zero_at_cutoff hb (abs_of_pos hb)
  have hcounts := eventually_interval_mass_eq_of_vague h hcut hno
    (S := Ioo b c⁻¹) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  filter_upwards [hcounts] with n hn'
  rw [(u n).positiveTail_thresholdCount_eq_mass hb hcpos,
    v.positiveTail_thresholdCount_eq_mass hb hcpos, hn n, hv]
  exact hn'




theorem positiveInner_coordinates_tendsto_of_vague
    {b : ℝ} (hb : 0 < b) {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, (u n).rootMeasure = (ξn n).mass) (hv : v.rootMeasure = ξ.mass)
    (h : Tendsto ξn atTop (𝓝 ξ)) (j : ℕ) :
    Tendsto (fun n => (u n).posInner.value j) atTop (𝓝 (v.posInner.value j)) := by
  let bad : Set ℝ := range v.posInner.value ∪ range (fun k => (v.posTail.value k)⁻¹)
  have hdense : Dense badᶜ := ((countable_range v.posInner.value).union
    (countable_range (fun k => (v.posTail.value k)⁻¹))).dense_compl ℝ
  apply tendsto_ordered_coordinates_of_threshold_counts v.posInner.value
    (fun n => (u n).posInner.value) v.posInner.ordered (fun n => (u n).posInner.ordered)
    v.posInner.nonneg (fun n => (u n).posInner.nonneg) hdense _ j
  intro c hc hcpos
  have hcI : ∀ k, v.posInner.value k ≠ c := fun k he => hc (Or.inl ⟨k, he⟩)
  have hcT : ∀ k, (v.posTail.value k)⁻¹ ≠ c := fun k he => hc (Or.inr ⟨k, he⟩)
  have hno : ξ.mass {c} = 0 := by
    rw [← hv]
    apply rootMeasure_singleton_zero_of_no_label v hcpos.ne' hcI
    · intro k he
      have := v.negInner.nonneg k
      linarith
    · exact hcT
    · intro k he
      have := inv_nonneg.mpr (v.negTail.nonneg k)
      linarith
  have hcut : ξ.mass {b} = 0 := by
    rw [← hv]
    exact v.rootMeasure_singleton_eq_zero_at_cutoff hb (abs_of_pos hb)
  have hcounts := eventually_interval_mass_eq_of_vague h hno hcut
    (S := Ioo c b) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  filter_upwards [hcounts] with n hn'
  rw [(u n).positiveInner_thresholdCount_eq_mass hb hcpos,
    v.positiveInner_thresholdCount_eq_mass hb hcpos, hn n, hv]
  exact hn'


/-- Negative reciprocal-tail coordinate recovery, including multiplicity. -/
theorem negativeTail_coordinates_tendsto_of_vague
    {b : ℝ} (hb : 0 < b) {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, (u n).rootMeasure = (ξn n).mass) (hv : v.rootMeasure = ξ.mass)
    (h : Tendsto ξn atTop (𝓝 ξ)) (j : ℕ) :
    Tendsto (fun n => (u n).negTail.value j) atTop (𝓝 (v.negTail.value j)) := by
  let bad : Set ℝ := range v.negTail.value ∪ range (fun k => (v.negInner.value k)⁻¹)
  have hdense : Dense badᶜ := ((countable_range v.negTail.value).union
    (countable_range (fun k => (v.negInner.value k)⁻¹))).dense_compl ℝ
  apply tendsto_ordered_coordinates_of_threshold_counts v.negTail.value
    (fun n => (u n).negTail.value) v.negTail.ordered (fun n => (u n).negTail.ordered)
    v.negTail.nonneg (fun n => (u n).negTail.nonneg) hdense _ j
  intro c hc hcpos
  have hcT : ∀ k, v.negTail.value k ≠ c := fun k he => hc (Or.inl ⟨k, he⟩)
  have hcI : ∀ k, (v.negInner.value k)⁻¹ ≠ c := fun k he => hc (Or.inr ⟨k, he⟩)
  have hcx : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hno : ξ.mass {-c⁻¹} = 0 := by
    rw [← hv]
    apply rootMeasure_singleton_zero_of_no_label v (neg_ne_zero.mpr hcx.ne')
    · intro k he; have := v.posInner.nonneg k; linarith
    · intro k he
      apply hcI k
      have he' : v.negInner.value k = c⁻¹ := neg_injective he
      rw [he', inv_inv]
    · intro k he; have := inv_nonneg.mpr (v.posTail.nonneg k); linarith
    · intro k he
      exact hcT k (inv_injective (neg_injective he))
  have hcut : ξ.mass {-b} = 0 := by
    rw [← hv]
    exact v.rootMeasure_singleton_eq_zero_at_cutoff hb (by rw [abs_neg, abs_of_pos hb])
  have hcounts := eventually_interval_mass_eq_of_vague h hno hcut
    (S := Ioo (-c⁻¹) (-b)) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  filter_upwards [hcounts] with n hn'
  rw [(u n).negativeTail_thresholdCount_eq_mass hb hcpos,
    v.negativeTail_thresholdCount_eq_mass hb hcpos, hn n, hv]
  exact hn'

/-- Negative inner coordinate recovery, including zero padding. -/
theorem negativeInner_coordinates_tendsto_of_vague
    {b : ℝ} (hb : 0 < b) {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, (u n).rootMeasure = (ξn n).mass) (hv : v.rootMeasure = ξ.mass)
    (h : Tendsto ξn atTop (𝓝 ξ)) (j : ℕ) :
    Tendsto (fun n => (u n).negInner.value j) atTop (𝓝 (v.negInner.value j)) := by
  let bad : Set ℝ := range v.negInner.value ∪ range (fun k => (v.negTail.value k)⁻¹)
  have hdense : Dense badᶜ := ((countable_range v.negInner.value).union
    (countable_range (fun k => (v.negTail.value k)⁻¹))).dense_compl ℝ
  apply tendsto_ordered_coordinates_of_threshold_counts v.negInner.value
    (fun n => (u n).negInner.value) v.negInner.ordered (fun n => (u n).negInner.ordered)
    v.negInner.nonneg (fun n => (u n).negInner.nonneg) hdense _ j
  intro c hc hcpos
  have hcI : ∀ k, v.negInner.value k ≠ c := fun k he => hc (Or.inl ⟨k, he⟩)
  have hcT : ∀ k, (v.negTail.value k)⁻¹ ≠ c := fun k he => hc (Or.inr ⟨k, he⟩)
  have hno : ξ.mass {-c} = 0 := by
    rw [← hv]
    apply rootMeasure_singleton_zero_of_no_label v (neg_ne_zero.mpr hcpos.ne')
    · intro k he; have := v.posInner.nonneg k; linarith
    · intro k he; exact hcI k (neg_injective he)
    · intro k he; have := inv_nonneg.mpr (v.posTail.nonneg k); linarith
    · intro k he; exact hcT k (neg_injective he)
  have hcut : ξ.mass {-b} = 0 := by
    rw [← hv]
    exact v.rootMeasure_singleton_eq_zero_at_cutoff hb (by rw [abs_neg, abs_of_pos hb])
  have hcounts := eventually_interval_mass_eq_of_vague h hcut hno
    (S := Ioo (-b) (-c)) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  filter_upwards [hcounts] with n hn'
  rw [(u n).negativeInner_thresholdCount_eq_mass hb hcpos,
    v.negativeInner_thresholdCount_eq_mass hb hcpos, hn n, hv]
  exact hn'




theorem NaturalData.converges_of_vague_and_statistics
    {b : ℝ} {ξn : ℕ → Configuration} {ξ : Configuration}
    {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    (hn : ∀ n, NaturalData (ξn n) (u n)) (hv : NaturalData ξ v)
    (h : Tendsto ξn atTop (𝓝 ξ)) (hzero : ξ.mass {0} = 0)
    (hp : Tendsto (fun n => restartPrincipalValue (ξn n) b) atTop
      (𝓝 (restartPrincipalValue ξ b)))
    (hs : Tendsto (fun n => (squareTail (ξn n) b).toReal) atTop
      (𝓝 (squareTail ξ b).toReal)) : ExtendedInitial.Converges u v := by
  apply NaturalData.converges_of_root_coordinates_and_statistics hn hv h hzero hp hs
  · exact positiveTail_coordinates_tendsto_of_vague hv.1.1 (fun n => (hn n).2.2.1.1) hv.2.2.1.1 h
  · exact negativeTail_coordinates_tendsto_of_vague hv.1.1 (fun n => (hn n).2.2.1.1) hv.2.2.1.1 h
  · exact positiveInner_coordinates_tendsto_of_vague hv.1.1 (fun n => (hn n).2.2.1.1) hv.2.2.1.1 h
  · exact negativeInner_coordinates_tendsto_of_vague hv.1.1 (fun n => (hn n).2.2.1.1) hv.2.2.1.1 h

end
end InfiniteDyson
