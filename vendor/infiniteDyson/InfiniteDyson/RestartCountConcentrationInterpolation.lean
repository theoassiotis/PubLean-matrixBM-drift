module

public import InfiniteDyson.RestartCountConcentrationEvents

/-! Deterministic interpolation from integer to real radii in the proof
of Assiotis–Li, arXiv:2609.26386v1, Lemma 6.14. The original first-density
bound, rather than an assumed discrepancy bound, controls each unit strip. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem restartOneSidedMean_monotone {density : ℝ → ℝ}
    (hpos : ∀ x, 0 ≤ density x)
    (hi : ∀ a b : ℝ, IntervalIntegrable density volume a b) (s : Bool) :
    Monotone (restartOneSidedMean density s) := by
  intro r R hrR
  cases s
  · have he := intervalIntegral.integral_add_adjacent_intervals (hi (-R) (-r)) (hi (-r) 0)
    have hp : 0 ≤ ∫ x in (-R)..(-r), density x :=
      intervalIntegral.integral_nonneg (neg_le_neg hrR) (fun x _ => hpos x)
    change (∫ x in (-r)..(0:ℝ), density x) ≤ ∫ x in (-R)..(0:ℝ), density x
    linarith
  · have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r R)
    have hp : 0 ≤ ∫ x in r..R, density x :=
      intervalIntegral.integral_nonneg hrR (fun x _ => hpos x)
    change (∫ x in (0:ℝ)..r, density x) ≤ ∫ x in (0:ℝ)..R, density x
    linarith

/-- The unit-strip density contribution is at most the displayed multiple
of r^δ, uniformly in the chosen integer bracket and in either sign. -/
theorem restartOneSidedMean_unit_increment_le {density : ℝ → ℝ} {α δ C K r : ℝ}
    (hi : ∀ a b : ℝ, IntervalIntegrable density volume a b)
    (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C)
    (hden : ∀ x, density x ≤ C*(1+|x|^α))
    (hr : 1 ≤ r) (hK : 0 ≤ K) (hKr : K ≤ r) (s : Bool) :
    restartOneSidedMean density s (K+1)-restartOneSidedMean density s K ≤
      (C*(1+(2:ℝ)^α))*r^δ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp (x : ℝ) (hx : |x| ≤ K+1) : density x ≤ (C*(1+(2:ℝ)^α))*r^δ := by
    have hx2 : |x| ≤ 2*r := hx.trans (by linarith)
    have hpα := Real.rpow_le_rpow (abs_nonneg x) hx2 hα
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le] at hpα
    have hαδ' := Real.rpow_le_rpow_of_exponent_le hr hαδ
    have hone := Real.one_le_rpow hr (hα.trans hαδ)
    have h2 : 0 ≤ (2:ℝ)^α := by positivity
    have hb : 1+|x|^α ≤ (1+(2:ℝ)^α)*r^δ := by nlinarith
    exact (hden x).trans (by nlinarith)
  cases s
  · have he := intervalIntegral.integral_add_adjacent_intervals (hi (-(K+1)) (-K)) (hi (-K) 0)
    have hb : (∫ x in (-(K+1))..(-K), density x) ≤ (C*(1+(2:ℝ)^α))*r^δ := by
      calc
        _ ≤ ∫ _x in (-(K+1))..(-K), (C*(1+(2:ℝ)^α))*r^δ :=
          intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
            (fun x hx => hp x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        _ = _ := by simp
    change (∫ x in (-(K+1))..(0:ℝ), density x) - (∫ x in (-K)..(0:ℝ), density x) ≤ _
    linarith
  · have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 K) (hi K (K+1))
    have hb : (∫ x in K..(K+1), density x) ≤ (C*(1+(2:ℝ)^α))*r^δ := by
      calc
        _ ≤ ∫ _x in K..(K+1), (C*(1+(2:ℝ)^α))*r^δ :=
          intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
            (fun x hx => hp x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
        _ = _ := by simp
    change (∫ x in (0:ℝ)..(K+1), density x) - (∫ x in (0:ℝ)..K, density x) ≤ _
    linarith

/-- The measurable integer event implies the simultaneous all-real-radius
discrepancy event used by the checked reciprocal-tail passage. -/
theorem restartIntegerCountGood_implies_discrepancies
    {density : ℝ → ℝ} {α δ C : ℝ}
    (hi : ∀ a b : ℝ, IntervalIntegrable density volume a b)
    (hpos : ∀ x, 0 ≤ density x) (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C)
    (hden : ∀ x, density x ≤ C*(1+|x|^α))
    (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ξ : Configuration)
    (hgood : ξ ∈ restartIntegerCountGood density δ K₀) :
    RestartCountDiscrepancies ξ density δ ((2:ℝ)^δ+C*(1+(2:ℝ)^α)) K₀ := by
  have hb (s : Bool) (r : ℝ) (hr : (K₀ : ℝ) ≤ r) :
      |restartCountDiscrepancy ξ density s r| ≤ ((2:ℝ)^δ+C*(1+(2:ℝ)^α))*r^δ := by
    have hr1 : 1 ≤ r := (by exact_mod_cast hK₀ : (1:ℝ) ≤ K₀).trans hr
    have hr0 := zero_lt_one.trans_le hr1
    let K := ⌊r⌋₊
    have hK : (K : ℝ) ≤ r := Nat.floor_le hr0.le
    have hrK : r ≤ (K : ℝ)+1 := (Nat.lt_floor_add_one r).le
    have hK₀K : K₀ ≤ K := Nat.le_floor hr
    have hg (n : ℕ) (hn : K₀ ≤ n) :
        |restartCountDiscrepancy ξ density s n| ≤ (n : ℝ)^δ := by
      simpa only [Nat.sub_add_cancel hn] using hgood (n-K₀) s
    have hδ : 0 ≤ δ := hα.trans hαδ
    have hpow (a : ℝ) (ha : 0 ≤ a) (har : a ≤ (K : ℝ)+1) :
        a^δ ≤ (2:ℝ)^δ*r^δ := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le]
      exact Real.rpow_le_rpow ha (har.trans (by linarith)) hδ
    have hm : max |restartCountDiscrepancy ξ density s K|
        |restartCountDiscrepancy ξ density s (K+1 : ℕ)| ≤ (2:ℝ)^δ*r^δ := by
      exact max_le ((hg K hK₀K).trans (hpow K (Nat.cast_nonneg _) (by linarith)))
        ((hg (K+1) (by omega)).trans (hpow (K+1 : ℕ) (Nat.cast_nonneg _) (by push_cast; rfl)))
    have hh := abs_discrepancy_le_integer_bracket (restartOneSidedCount_monotone ξ s)
      (restartOneSidedMean_monotone hpos hi s) hK hrK
    have hu := restartOneSidedMean_unit_increment_le hi hα hαδ hC hden hr1
      (Nat.cast_nonneg K) hK s
    change |restartOneSidedCount ξ s r-restartOneSidedMean density s r| ≤ _
    have hm' : max |restartOneSidedCount ξ s K-restartOneSidedMean density s K|
        |restartOneSidedCount ξ s ((K:ℝ)+1)-restartOneSidedMean density s ((K:ℝ)+1)| ≤
        (2:ℝ)^δ*r^δ := by simpa only [restartCountDiscrepancy, Nat.cast_add, Nat.cast_one] using hm
    nlinarith
  exact ⟨hb true, hb false⟩

/-- All-real discrepancy events from summable integer concentration tails
under exactly the original polynomial density estimate. -/
theorem count_discrepancy_events_of_density_and_integer_tails
    {ι : Type*} (P : ι → ConfigurationLaw) (t : ℝ) (density : ι → ℝ → ℝ)
    {α δ C : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ C*(1+|x|^α))
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hprob : ∀ j (n : ℕ) (s : Bool),
      P j {x | (n : ℝ)^δ < |restartCountDiscrepancy (x t) (density j) s n|} ≤ ENNReal.ofReal (b n)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set (ℝ → Configuration), MeasurableSet E ∧
        (∀ x ∈ E, RestartCountDiscrepancies (x t) (density j) δ A L) ∧
        (P j).real Eᶜ ≤ η := by
  apply count_discrepancy_events_of_summable_integer_tails P t density
    (A := (2:ℝ)^δ+C*(1+(2:ℝ)^α)) (by positivity) hb hs hprob
  intro j K hK ξ hξ
  exact restartIntegerCountGood_implies_discrepancies (hi j) (hpos j) hα hαδ hC (hden j) K hK ξ hξ

/-- One-time configuration-cylinder version of the preceding theorem.
These events can be transported through any coupling of a finite time grid,
without assuming measurability of the uncountable discrepancy predicate. -/
theorem count_discrepancy_configuration_events_of_density_and_integer_tails
    {ι : Type*} (P : ι → ConfigurationLaw) (t : ℝ) (density : ι → ℝ → ℝ)
    {α δ C : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hC : 0 ≤ C)
    (hi : ∀ j a b, IntervalIntegrable (density j) volume a b)
    (hpos : ∀ j x, 0 ≤ density j x) (hden : ∀ j x, density j x ≤ C*(1+|x|^α))
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hprob : ∀ j (n : ℕ) (s : Bool),
      P j {x | (n : ℝ)^δ < |restartCountDiscrepancy (x t) (density j) s n|} ≤ ENNReal.ofReal (b n)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η := by
  intro η hη
  have ht : Tendsto (fun K => 2 * ∑' n, b (n+K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sum_nat_add b).const_mul 2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hη))
  let K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have htail : 2 * ∑' n, b (n+K) ≤ η := (hK₀ K (le_max_left _ _)).le
  refine ⟨(2:ℝ)^δ+C*(1+(2:ℝ)^α), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K : ℝ)] with L hL
  intro j
  refine ⟨restartIntegerCountGood (density j) δ K,
    measurableSet_restartIntegerCountGood _ _ _, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨hp, hn⟩ := restartIntegerCountGood_implies_discrepancies
      (hi j) (hpos j) hα hαδ hC (hden j) K hK1 ξ hξ
    exact ⟨fun r hr => hp r (hL.trans hr), fun r hr => hn r (hL.trans hr)⟩
  · have hp (n : ℕ) (s : Bool) :
        (P j).map (fun x => x t) {ξ | (n:ℝ)^δ < |restartCountDiscrepancy ξ (density j) s n|} ≤
          ENNReal.ofReal (b n) := by
      have hm : MeasurableSet {ξ : Configuration | (n:ℝ)^δ < |restartCountDiscrepancy ξ (density j) s n|} := by
        apply measurableSet_lt measurable_const
        simpa only [Function.comp_def] using!
          continuous_abs.measurable.comp (measurable_restartCountDiscrepancy (density j) s n)
      rw [Measure.map_apply (measurable_pi_apply t) hm]
      exact hprob j n s
    have hm := measure_integerCountGood_compl_le ((P j).map (fun x => x t)) K hb hs hp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hm.trans (ENNReal.ofReal_le_ofReal htail))).trans_eq (ENNReal.toReal_ofReal hη.le)

end
end InfiniteDyson
