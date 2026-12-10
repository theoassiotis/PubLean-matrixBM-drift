module

public import InfiniteDyson.ConfigurationPathCompactness
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! The countable union-bound step from compact containment and ordinary
scalar modulus probabilities to tightness of the actual configuration paths. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators CompactlySupported
namespace InfiniteDyson

/-- Local scalar modulus envelopes imply ordinary equicontinuity on the
whole nonnegative time axis. Only the countable tolerance sequence is needed. -/
theorem equicontinuous_of_countable_prefix_moduli {ι : Type*} (Y : ι → Time → ℝ)
    (hmod : ∀ N k : ℕ, ∃ δ > 0, ∀ i (s t : Time),
      s ≤ (N : Time) → t ≤ (N : Time) → dist s t < δ →
        dist (Y i s) (Y i t) ≤ 1 / ((k : ℝ) + 1)) : Equicontinuous Y := by
  intro t₀
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := exists_nat_gt ((t₀ : ℝ) + 1)
  obtain ⟨δ, hδ, hd⟩ := hmod N k
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs i => ?_⟩
  have hts : dist t₀ s < δ := by rw [dist_comm]; exact (lt_min_iff.mp hs).1
  have ht₀ : t₀ ≤ (N : Time) := by change (t₀ : ℝ) ≤ N; linarith
  have hsN : s ≤ (N : Time) := by
    have hdist : |(s : ℝ) - (t₀ : ℝ)| < 1 := by
      simpa only [NNReal.dist_eq] using (lt_min_iff.mp hs).2
    change (s : ℝ) ≤ N
    linarith [(abs_lt.mp hdist).2]
  exact (hd i t₀ s ht₀ hsN hts).trans_lt hk

/-- A local count bound fails when some point of the prefix contains too
many particles in the specified exhausting window. Outer measure is enough. -/
def configurationPathCountBad (N n M : ℕ) : Set ConfigurationPath :=
  {x | ∃ t : Time, t ≤ (N : Time) ∧
    (M : ℝ≥0∞) < (x t).mass (Configuration.countWindow n)}




theorem isTight_configurationPathLaws_of_count_and_modulus_probability {ι : Type*}
    (P : ι → ConfigurationPathLaw)
    (hcount : ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ M : ℕ,
      ∀ i, P i (configurationPathCountBad N n M) ≤ ENNReal.ofReal η)
    (hmod : ∀ j : CountTestIndex, ∀ N : ℕ, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ > 0, ∀ i, P i (pathModulusBad
        (fun t (x : ConfigurationPath) => countCoordinates (x t) j) (N : Time) δ ε) ≤ ENNReal.ofReal η) :
    IsTightMeasureSet (range P) := by
  apply isTight_configurationPathLaws_of_evaluation_envelopes P
  intro ε hε
  let Cnt := ℕ × ℕ
  let Mod := CountTestIndex × ℕ × ℕ
  let Idx := Cnt ⊕ Mod
  obtain ⟨η, hη, hηsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne'
    (fun _ : Idx => (1 : ℝ≥0∞)) (fun _ => ENNReal.one_ne_top)
  choose M hM using fun a : Cnt => hcount a.1 a.2 (η (Sum.inl a) : ℝ) (hη _)
  choose δ hδ hδP using fun a : Mod => hmod a.1 a.2.1 (1 / ((a.2.2 : ℝ) + 1))
    (η (Sum.inr a) : ℝ) (by positivity) (hη _)
  let Bad : Idx → Set ConfigurationPath := Sum.elim
    (fun a : Cnt => configurationPathCountBad a.1 a.2 (M a))
    (fun a : Mod => pathModulusBad
      (fun t (x : ConfigurationPath) => countCoordinates (x t) a.1)
        (a.2.1 : Time) (δ a) (1 / ((a.2.2 : ℝ) + 1)))
  let A := (⋃ a : Idx, Bad a)ᶜ
  have hnot (x : ConfigurationPath) (hx : x ∈ A) (a : Idx) : x ∉ Bad a :=
    fun h => hx (mem_iUnion.mpr ⟨a, h⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    refine ⟨fun n => M (N, n), fun x hx n => le_of_not_gt ?_⟩
    intro hlarge
    exact hnot x hx (Sum.inl (N, n)) ⟨t, hN, hlarge⟩
  · intro j
    apply equicontinuous_of_countable_prefix_moduli
    intro N k
    refine ⟨δ (j, N, k), hδ _, fun x s t hs ht hst => le_of_not_gt ?_⟩
    intro hlarge
    exact hnot x.val x.property (Sum.inr (j, N, k)) ⟨s, hs, t, ht, hst, hlarge⟩
  · intro i
    have hb (a : Idx) : P i (Bad a) ≤ (η a : ℝ≥0∞) := by
      cases a with
      | inl a => simpa only [Bad, Sum.elim_inl, ENNReal.ofReal_coe_nnreal] using hM a i
      | inr a => simpa only [Bad, Sum.elim_inr, ENNReal.ofReal_coe_nnreal] using hδP a i
    change P i ((⋃ a : Idx, Bad a)ᶜ)ᶜ ≤ ε
    rw [compl_compl]
    apply ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hb)).trans
    simpa only [one_mul] using hηsum.le



theorem continuous_countCoordinates_eval (j : CountTestIndex) :
    Continuous (fun ξ : Configuration => countCoordinates ξ j) := by
  have hc : IsInducing countCoordinates := ⟨vagueTopology_eq_induced_countCoordinates⟩
  exact (continuous_apply j).comp hc.continuous

/-- The checked fourth-moment modulus theorem discharges the entire scalar
probability premise. Only uniform local-count compact containment remains. -/
theorem isTight_configurationPathLaws_of_count_and_fourthMoments {ι : Type*}
    (P : ι → ConfigurationPathLaw) [∀ i, IsFiniteMeasure (P i)]
    (hcount : ∀ N n : ℕ, ∀ η : ℝ, 0 < η → ∃ M : ℕ,
      ∀ i, P i (configurationPathCountBad N n M) ≤ ENNReal.ofReal η)
    (hmom : ∀ j : CountTestIndex, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time), Integrable (fun x : ConfigurationPath =>
        (countCoordinates (x t) j - countCoordinates (x s) j) ^ 4) (P i)) ∧
      (∀ i, ∀ s ≤ (N : Time), ∀ t ≤ (N : Time),
        (∫ x : ConfigurationPath, (countCoordinates (x t) j - countCoordinates (x s) j) ^ 4 ∂P i) ≤
          C * dist s t ^ 2)) : IsTightMeasureSet (range P) := by
  apply isTight_configurationPathLaws_of_count_and_modulus_probability P hcount
  intro j N ε η hε hη
  obtain ⟨C, hC, hi, hb⟩ := hmom j N
  have hc (i) : ∀ᵐ x : ConfigurationPath ∂P i, ContinuousOn
      (fun t : Time => countCoordinates (x t) j) (Icc 0 (N : Time)) :=
    Eventually.of_forall fun x => ((continuous_countCoordinates_eval j).comp x.continuous).continuousOn
  obtain ⟨δ, hδ, hd⟩ := uniform_path_modulus_in_probability_of_fourthMoment P
    (fun _ t x => countCoordinates (x t) j) (N : Time) C hC hc hi hb ε η hε hη
  exact ⟨δ, hδ, fun i => (hd i).le⟩

end InfiniteDyson
