module

public import InfiniteDyson.RestartCoupledReciprocalConvergence
public import Mathlib.Analysis.PSeries

/-! Countable discrepancy events in Assiotis–Li, arXiv:2609.26386v1,
Lemma 6.14. Integer tail probabilities are summed before deterministic
interpolation to all real radii. No count concentration is asserted here
without its explicit tail premise. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- `true` is the positive half-line, `false` the negative half-line. -/
def restartOneSidedCount (ξ : Configuration) (s : Bool) (r : ℝ) : ℝ :=
  if s then (ξ.mass (Ioc 0 r)).toReal else (ξ.mass (Ico (-r) 0)).toReal

def restartOneSidedMean (density : ℝ → ℝ) (s : Bool) (r : ℝ) : ℝ :=
  if s then ∫ x in (0:ℝ)..r, density x else ∫ x in (-r)..(0:ℝ), density x

def restartCountDiscrepancy (ξ : Configuration) (density : ℝ → ℝ) (s : Bool) (r : ℝ) : ℝ :=
  restartOneSidedCount ξ s r-restartOneSidedMean density s r

theorem measurable_restartCountDiscrepancy (density : ℝ → ℝ) (s : Bool) (r : ℝ) :
    Measurable (fun ξ : Configuration => restartCountDiscrepancy ξ density s r) := by
  cases s <;> simp only [restartCountDiscrepancy, restartOneSidedCount,
    Bool.false_eq_true, ↓reduceIte]
  · exact ((measurable_configuration_mass_apply measurableSet_Ico).ennreal_toReal).sub_const _
  · exact ((measurable_configuration_mass_apply measurableSet_Ioc).ennreal_toReal).sub_const _

theorem restartOneSidedCount_monotone (ξ : Configuration) (s : Bool) :
    Monotone (restartOneSidedCount ξ s) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  intro r R hrR
  cases s
  · exact ENNReal.toReal_mono measure_Ico_lt_top.ne
      (measure_mono (Ico_subset_Ico_left (neg_le_neg hrR)))
  · exact ENNReal.toReal_mono measure_Ioc_lt_top.ne
      (measure_mono (Ioc_subset_Ioc_right hrR))

/-- The elementary interpolation used in Lemma 6.14, before inserting the
polynomial density bound. It applies to both half-line conventions. -/
theorem abs_discrepancy_le_integer_bracket
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {K r : ℝ} (hKr : K ≤ r) (hrK : r ≤ K+1) :
    |f r-g r| ≤ max |f K-g K| |f (K+1)-g (K+1)| + (g (K+1)-g K) := by
  have hf₀ := hf hKr
  have hf₁ := hf hrK
  have hg₀ := hg hKr
  have hg₁ := hg hrK
  have hm₀ := (abs_le.mp (le_max_left |f K-g K| |f (K+1)-g (K+1)|)).1
  have hm₁ := (abs_le.mp (le_max_right |f K-g K| |f (K+1)-g (K+1)|)).2
  apply abs_le.mpr
  constructor <;> linarith

/-- The actual measurable joint good event at all integer radii beyond K. -/
def restartIntegerCountGood (density : ℝ → ℝ) (δ : ℝ) (K : ℕ) : Set Configuration :=
  {ξ | ∀ n : ℕ, ∀ s : Bool, |restartCountDiscrepancy ξ density s (n+K : ℕ)| ≤ (n+K : ℕ)^δ}

theorem measurableSet_restartIntegerCountGood (density : ℝ → ℝ) (δ : ℝ) (K : ℕ) :
    MeasurableSet (restartIntegerCountGood density δ K) := by
  simp only [restartIntegerCountGood, ofPred_forall]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun s =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_restartCountDiscrepancy density s ((n+K : ℕ) : ℝ))) measurable_const))

/-- A countable union bound for actual measurable integer-count events.
The two signs are retained explicitly in the sum. -/
theorem measure_integerCountGood_compl_le
    (μ : Measure Configuration) {density : ℝ → ℝ} {δ : ℝ} (K : ℕ) {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hprob : ∀ (n : ℕ) (s : Bool), μ {ξ | (n : ℝ)^δ < |restartCountDiscrepancy ξ density s n|} ≤
      ENNReal.ofReal (b n)) :
    μ (restartIntegerCountGood density δ K)ᶜ ≤ ENNReal.ofReal (2 * ∑' n, b (n+K)) := by
  have hsK : Summable (fun n => b (n+K)) := (summable_nat_add_iff K).mpr hs
  have he : (restartIntegerCountGood density δ K)ᶜ =
      ⋃ n : ℕ, ⋃ s : Bool,
        {ξ | (n+K : ℕ)^δ < |restartCountDiscrepancy ξ density s ((n+K : ℕ) : ℝ)|} := by
    ext ξ
    simp only [restartIntegerCountGood, mem_compl_iff, mem_ofPred_eq, not_forall, not_le,
      mem_iUnion, Nat.cast_add]
  rw [he]
  calc
    _ ≤ ∑' n, μ (⋃ s : Bool,
        {ξ | (n+K : ℕ)^δ < |restartCountDiscrepancy ξ density s ((n+K : ℕ) : ℝ)|}) := measure_iUnion_le _
    _ ≤ ∑' n, ∑' s : Bool, ENNReal.ofReal (b (n+K)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun s => hprob (n+K) s))
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => hb (n+K)) hsK,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Summable integer tails yield uniform high-probability measurable events
on the original configuration-path laws, in precisely the format consumed
by `coupled_count_control_of_hasLaw`. Deterministic interpolation is supplied
separately here, so this theorem cannot hide a concentration assumption. -/
theorem count_discrepancy_events_of_summable_integer_tails
    {ι : Type*} (P : ι → ConfigurationLaw) (t : ℝ) (density : ι → ℝ → ℝ)
    {δ A : ℝ} (hA : 0 ≤ A) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hprob : ∀ j (n : ℕ) (s : Bool),
      P j {x | (n : ℝ)^δ < |restartCountDiscrepancy (x t) (density j) s n|} ≤ ENNReal.ofReal (b n))
    (hinterp : ∀ j K, 1 ≤ K → ∀ ξ ∈ restartIntegerCountGood (density j) δ K,
      RestartCountDiscrepancies ξ (density j) δ A K) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set (ℝ → Configuration), MeasurableSet E ∧
        (∀ x ∈ E, RestartCountDiscrepancies (x t) (density j) δ A L) ∧
        (P j).real Eᶜ ≤ η := by
  intro η hη
  have ht : Tendsto (fun K => 2 * ∑' n, b (n+K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_sum_nat_add b).const_mul 2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hη))
  let K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have htail : 2 * ∑' n, b (n+K) ≤ η := (hK₀ K (le_max_left _ _)).le
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop (K : ℝ)] with L hL
  intro j
  let E := (fun x : ℝ → Configuration => x t) ⁻¹' restartIntegerCountGood (density j) δ K
  refine ⟨E, (measurableSet_restartIntegerCountGood _ _ _).preimage (measurable_pi_apply t), ?_, ?_⟩
  · intro x hx
    obtain ⟨hp, hn⟩ := hinterp j K hK1 (x t) hx
    exact ⟨fun r hr => hp r (hL.trans hr), fun r hr => hn r (hL.trans hr)⟩
  · have hm : P j Eᶜ ≤ ENNReal.ofReal (2 * ∑' n, b (n+K)) := by
      have he : Eᶜ = ⋃ n : ℕ, ⋃ s : Bool,
          {x | (n+K : ℕ)^δ < |restartCountDiscrepancy (x t) (density j) s ((n+K : ℕ) : ℝ)|} := by
        ext x
        simp only [E, mem_compl_iff, mem_preimage, restartIntegerCountGood, mem_ofPred_eq,
          not_forall, not_le, mem_iUnion, Nat.cast_add]
      rw [he]
      calc
        _ ≤ ∑' n, ∑' s : Bool, P j
            {x | (n+K : ℕ)^δ < |restartCountDiscrepancy (x t) (density j) s ((n+K : ℕ) : ℝ)|} :=
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun _ => measure_iUnion_le _))
        _ ≤ ∑' n, ∑' s : Bool, ENNReal.ofReal (b (n+K)) :=
          ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun s => hprob j (n+K) s))
        _ = _ := by
          have hsK : Summable (fun n => b (n+K)) := (summable_nat_add_iff K).mpr hs
          simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_ofNat]
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => hb (n+K)) hsK,
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans (ENNReal.ofReal_le_ofReal htail))).trans_eq
      (ENNReal.toReal_ofReal hη.le)

end
end InfiniteDyson
