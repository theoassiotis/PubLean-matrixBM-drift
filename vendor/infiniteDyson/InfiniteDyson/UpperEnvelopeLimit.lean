module

public import InfiniteDyson.UpperEnvelopeDynamics

/-! The measurable monotone upper gap limit in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15, (8.17). This module proves
pointwise convergence and finiteness; it does not assert the infinite ISDE,
continuity of the limit, or its identification with Tsai's solution. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The extended finite gap process is adapted on every label, since an
off-support coordinate is literally constant `⊤`. -/
theorem FiniteDysonSolution.finiteGapProcess_adapted
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {a : FiniteRow} {β : ℝ}
    (hX : FiniteDysonSolution P F B β a.labels a.positions X) (i : ℤ) :
    Adapted F (finiteGapProcess a X i) := by
  classical
  intro t
  change Measurable[F t] (fun ω => if a.HasGap i then ENNReal.ofReal (realGaps (fun j => X j t ω) i) else ⊤)
  by_cases hi : a.HasGap i
  · simpa only [ite_eq_left hi, realGaps, Function.comp_apply, Pi.sub_apply] using!
      ENNReal.measurable_ofReal.comp (((hX.1 (i+1) hi.2) t).sub ((hX.1 i hi.1) t))
  · simpa only [ite_eq_right hi] using
      (measurable_const : Measurable[F t] (fun _ : Ω => (⊤ : ℝ≥0∞)))

/-- The literal coordinatewise infimum of the decreasing finite upper
extended gap processes. Its definition is valid on all sample points. -/
def upperEnvelopeGapLimit {Ω : Type*} (a : ℕ → FiniteRow) (C : ℝ)
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (U : ℕ → Particles Ω) (i : ℤ) (t : Time) (ω : Ω) : ℝ≥0∞ :=
  ⨅ N, finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω

/-- Measurability in the original supplied filtration requires no
completion: it follows from the everywhere defined countable infimum. -/
theorem upperEnvelopeGapLimit_adapted
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N)) (i : ℤ) :
    Adapted F (upperEnvelopeGapLimit a C hcap U i) := by
  intro t
  exact Measurable.iInf (fun N => (hU N).finiteGapProcess_adapted i t)

/-- The upper limit is measurable in the precise augmented Brownian past
whenever the finite upper array is strong in that same sense. -/
theorem upperEnvelopeGapLimit_strong
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : Particles Ω}
    {a : ℕ → FiniteRow} {C : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hU : ∀ N, StrongFor P B (U N)) (i : ℤ) (t : Time) :
    @Measurable Ω ℝ≥0∞ (augmentedBrownianPast P B t) _ (upperEnvelopeGapLimit a C hcap U i t) := by
  classical
  change @Measurable Ω ℝ≥0∞ (augmentedBrownianPast P B t) _ (fun ω => ⨅ N, finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω)
  apply Measurable.iInf
  intro N
  change @Measurable Ω ℝ≥0∞ (augmentedBrownianPast P B t) _ (fun ω => if (upperEnvelopeRow a C hcap N).HasGap i then ENNReal.ofReal (realGaps (fun j => U N j t ω) i) else ⊤)
  by_cases hi : (upperEnvelopeRow a C hcap N).HasGap i
  · simpa only [ite_eq_left hi, realGaps, Function.comp_apply, Pi.sub_apply] using!
      ENNReal.measurable_ofReal.comp ((hU N (i+1) t).sub (hU N i t))
  · simpa only [ite_eq_right hi] using
      (measurable_const : @Measurable Ω ℝ≥0∞ (augmentedBrownianPast P B t) _ (fun _ => ⊤))

/-- On one event, the upper sequence converges at every coordinate and
every time. This is the monotone limit before the drift-identification step. -/
theorem ae_upperEnvelopeGapLimit_tendsto
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N)) :
    ∀ᵐ ω ∂P, ∀ i t, Tendsto
      (fun N => finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω)
      atTop (𝓝 (upperEnvelopeGapLimit a C hcap U i t ω)) := by
  filter_upwards [upper_envelope_extended_gaps_antitone hcap hβ hU] with ω hc
  intro i t
  exact tendsto_atTop_iInf (fun N M hNM => hc N M hNM i t)

/-- Every upper limit gap is finite at every time and every sample point,
since padded convergence eventually places its label in an upper support.
Finiteness uses only real-valued finite coordinates, not a probability event. -/
theorem upperEnvelopeGapLimit_ne_top
    {Ω : Type*} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (i : ℤ) (t : Time) (ω : Ω) : upperEnvelopeGapLimit a C hcap U i t ω ≠ ⊤ := by
  classical
  obtain ⟨N, hN⟩ := (eventually_mem_supGapSupport hlim i).exists
  have hle := iInf_le (fun N => finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω) N
  rw [finiteGapProcess, ite_eq_left ((upperEnvelopeRow_hasGap_iff hcap N i).mpr hN)] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Real-valued convergence follows once the literal extended limit is
known finite; no positivity or continuity of the limit is smuggled in. -/
theorem ae_upperEnvelopeGapLimit_toReal_tendsto
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    ∀ᵐ ω ∂P, ∀ i t, Tendsto
      (fun N => (finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω).toReal)
      atTop (𝓝 (upperEnvelopeGapLimit a C hcap U i t ω).toReal) := by
  filter_upwards [ae_upperEnvelopeGapLimit_tendsto hcap hβ hU] with ω hc
  intro i t
  exact (ENNReal.tendsto_toReal (upperEnvelopeGapLimit_ne_top hcap hlim i t ω)).comp (hc i t)

/-- The limiting initial row lies below every finite upper envelope on
its exact support. This follows from the actual tail supremum limit. -/
theorem initial_gap_le_upperEnvelopeRow
    {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) {N : ℕ} {i : ℤ} (hi : i ∈ supGapSupport a N) :
    realGaps x i ≤ realGaps (upperEnvelopeRow a C hcap N).positions i := by
  have hh := ENNReal.toReal_mono ((supGaps_ne_top_iff hcap N i).mpr hi)
    ((supGaps_antitone a i).le_of_tendsto (supGaps_tendsto hlim i) N)
  have hxgap : 0 ≤ realGaps x i := (sub_pos.mpr (hx (by omega : i < i+1))).le
  rw [ENNReal.toReal_ofReal hxgap] at hh
  simpa only [upperEnvelopeRow_realGaps] using hh

/-- Every supplied regular infinite solution from the limiting initial row
lies below the actual finite upper systems. This derives, rather than
assumes, the regular-to-upper part of source (8.17). -/
theorem ae_upperEnvelopeGapLimit_dominates_regular
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, ENNReal.ofReal (realGaps (fun j => Y j t ω) i) ≤
      upperEnvelopeGapLimit a C hcap U i t ω := by
  classical
  have hcmp (N : ℕ) := (hU N).gap_comparison_regular hβ hκ hκ1 hρ
    (fun i hi => initial_gap_le_upperEnvelopeRow hcap hlim hx
      ((upperEnvelopeRow_hasGap_iff hcap N i).mp ((FiniteRow.hasGap_iff_mem_Ico _ i).mpr hi))) hY
  filter_upwards [ae_all_iff.mpr hcmp] with ω hc
  intro i t
  apply le_iInf
  intro N
  by_cases hi : (upperEnvelopeRow a C hcap N).HasGap i
  · rw [finiteGapProcess, ite_eq_left hi]
    exact ENNReal.ofReal_le_ofReal (hc N t i ((FiniteRow.hasGap_iff_mem_Ico _ i).mp hi))
  · simp only [finiteGapProcess, ite_eq_right hi, le_top]

/-- A regular lower comparison gives strict positivity of the finite upper
limit at every time and label, on a single event. The supplied regular
solution remains an explicit premise. -/
theorem ae_upperEnvelopeGapLimit_pos
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, 0 < (upperEnvelopeGapLimit a C hcap U i t ω).toReal := by
  filter_upwards [ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
    hY.2] with ω hc hy
  intro i t
  exact ENNReal.toReal_pos
    (ne_of_gt ((ENNReal.ofReal_pos.mpr (hy.2.1.1 t i)).trans_le (hc i t)))
    (upperEnvelopeGapLimit_ne_top hcap hlim i t ω)

/-- The actual continuous finite upper process at one fixed support index
bounds all subsequent upper gaps and their limit on each compact interval.
This constructs the finite pathwise majorant used just before (8.18), with
no infinite regular existence assumption. -/
theorem ae_upperEnvelopeGapLimit_compact_cap
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C) (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    ∀ᵐ ω ∂P, ∀ i, ∃ N₀ : ℕ, i ∈ supGapSupport a N₀ ∧
      ∀ T : Time, ∃ A : ℝ, 0 ≤ A ∧
        (∀ N ≥ N₀, ∀ t ≤ T, realGaps (fun j => U N j t ω) i ≤ A) ∧
        ∀ t ≤ T, (upperEnvelopeGapLimit a C hcap U i t ω).toReal ≤ A := by
  classical
  filter_upwards [upper_envelope_solution_gaps_antitone hcap hβ hU,
    ae_all_iff.mpr (fun N => (hU N).2)] with ω hc hu
  intro i
  obtain ⟨N₀, hi⟩ := (eventually_mem_supGapSupport hlim i).exists
  have hi' := (upperEnvelopeRow_hasGap_iff hcap N₀ i).mpr hi
  have hcont : Continuous (fun t => realGaps (fun j => U N₀ j t ω) i) :=
    (hu N₀).1 (i+1) hi'.2 |>.sub ((hu N₀).1 i hi'.1)
  refine ⟨N₀, hi, ?_⟩
  intro T
  let A := compactPrefixAbs (fun t => realGaps (fun j => U N₀ j t ω) i) T
  refine ⟨A, compactPrefixAbs_nonneg hcont T, ?_, ?_⟩
  · intro N hN t ht
    exact (hc N₀ N hN ⟨i, hi⟩ t i hi).trans
      ((le_abs_self _).trans (le_compactPrefixAbs hcont ht))
  · intro t ht
    have hle := iInf_le (fun N => finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω) N₀
    rw [finiteGapProcess, ite_eq_left hi'] at hle
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hp : 0 ≤ realGaps (fun j => U N₀ j t ω) i :=
      (sub_pos.mpr ((hu N₀).2.1 t i (i+1) hi'.1 hi'.2 (by omega))).le
    rw [ENNReal.toReal_ofReal hp] at hh
    exact hh.trans ((le_abs_self _).trans (le_compactPrefixAbs hcont ht))

/-- The finite equation and the actual Brownian zero start identify every
extended gap at zero with the specified finite-row gap. -/
theorem FiniteDysonSolution.ae_finiteGapProcess_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B X : Particles Ω} {a : FiniteRow} {β : ℝ}
    (hX : FiniteDysonSolution P F B β a.labels a.positions X)
    (hB : BrownianFamily P F B) :
    ∀ᵐ ω ∂P, ∀ i, finiteGapProcess a X i 0 ω = a.gap i := by
  classical
  filter_upwards [hX.2, ae_all_iff.mpr (fun i => (hB.1 i).1.eval_zero_ae_eq_zero)]
    with ω hx hb
  have hzero (j : ℤ) (hj : j ∈ a.labels) : X j 0 ω = a.positions j := by
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero, hb j] using
      (hx.2.2 j hj 0).2
  intro i
  by_cases hi : a.HasGap i
  · simp only [finiteGapProcess, FiniteRow.gap, ite_eq_left hi, realGaps,
      hzero i hi.1, hzero (i+1) hi.2]
  · simp only [finiteGapProcess, FiniteRow.gap, ite_eq_right hi]

/-- The upper limit starts from the exact limiting gap vector. This uses
actual finite initial values and the tail-supremum limit, not an assigned
value at time zero. -/
theorem ae_upperEnvelopeGapLimit_initial
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hB : BrownianFamily P F B)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) :
    ∀ᵐ ω ∂P, ∀ i, upperEnvelopeGapLimit a C hcap U i 0 ω = ENNReal.ofReal (realGaps x i) := by
  filter_upwards [ae_all_iff.mpr (fun N => (hU N).ae_finiteGapProcess_initial hB)] with ω hc
  intro i
  change (⨅ N, finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i 0 ω) = _
  simp_rw [hc, upperEnvelopeRow_gap_eq_supGaps hcap]
  exact iInf_eq_of_tendsto (supGaps_antitone a i) (supGaps_tendsto hlim i)

end
end InfiniteDyson
