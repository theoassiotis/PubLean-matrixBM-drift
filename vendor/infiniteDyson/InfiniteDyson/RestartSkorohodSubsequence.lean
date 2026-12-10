module

public import InfiniteDyson.RestartSkorohodFiniteMatching
public import InfiniteDyson.RestartSkorohodRealisation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A subsequence form of Skorohod representation, sufficient for the
finite-grid argument in Assiotis–Li v1 Lemma 6.17. The metric topology
is kept fixed throughout. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Weak convergence on a separable metrizable standard Borel space admits
a subsequence with an almost-sure representation on the limit law times
one uniform variable. The Borel coding is used only to sample conditional
laws, and never replaces the topology used in convergence. -/
theorem exists_subsequence_ae_tendsto_of_probabilityMeasure_tendsto
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E] [Nonempty E]
    {P : ProbabilityMeasure E} {PN : ℕ → ProbabilityMeasure E}
    (hP : Tendsto PN atTop (𝓝 P)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ Y : ℕ → E × unitInterval → E,
        (∀ n, Measurable (Y n)) ∧
        (∀ n, HasLaw (Y n) (PN (ns n)) ((P : Measure E).prod volume)) ∧
        HasLaw Prod.fst (P : Measure E) ((P : Measure E).prod (volume : Measure unitInterval)) ∧
        ∀ᵐ z ∂(P : Measure E).prod (volume : Measure unitInterval),
          Tendsto (fun n => Y n z) atTop (𝓝 z.1) := by
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlt (n : ℕ) : δ n < 1 := by
    exact pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega)
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hδsum : Summable δ := by
    simpa only [δ, pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
  have hp (n : ℕ) := exists_restartContinuityPartition (P : Measure E) (hδpos n)
  let p (n : ℕ) := Classical.choice (hp n)
  let a : ℕ → ℝ≥0∞ := fun n => 1 - ENNReal.ofReal (δ n)
  have hapos (n : ℕ) : 0 < a n := by
    apply tsub_pos_iff_lt.mpr
    simpa only [← ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hδlt n)
  have halt (n : ℕ) : a n < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr (hδpos n)).ne'
  obtain ⟨ns, hns, hmass⟩ :=
    exists_strictMono_restartContinuityPartition_mass_lower hP p a halt
  have hc (n : ℕ) := (p n).exists_coupling (P : Measure E) (PN (ns n))
    (hapos n) (le_of_lt (halt n)) (hmass n)
  choose ρ hρ hfst hsnd herr using hc
  letI (n : ℕ) : IsProbabilityMeasure (ρ n) := hρ n
  have herror (n : ℕ) : ρ n {z | 2 * δ n ≤ dist z.2 z.1} ≤ 2 * ENNReal.ofReal (δ n) := by
    apply (measure_mono ?_).trans ((herr n).trans ((p n).missing_mass_le (hδlt n).le))
    intro z hz
    exact lt_of_lt_of_le (show δ n < 2 * δ n by linarith [hδpos n]) hz
  have herrorsum : (∑' n, ρ n {z | 2 * δ n ≤ dist z.2 z.1}) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum herror)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) hδsum.tsum_ofReal_lt_top.ne
  obtain ⟨Y, hYm, hY, hX, hconv⟩ := exists_ae_tendsto_realisation_of_pair_couplings
    (P : Measure E) (fun n => (PN (ns n) : Measure E)) ρ hfst hsnd
    (fun n => 2 * δ n) (by simpa using hδzero.const_mul 2) herrorsum
  exact ⟨ns, hns, Y, hYm, hY, hX, hconv⟩

end
end InfiniteDyson
