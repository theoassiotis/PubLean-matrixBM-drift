module

public import InfiniteDyson.GapTailEnvelopes

/-! Actual finite upper-envelope dynamics for Assiotis–Li,
arXiv:2609.26386v1, (8.17) and the upper comparison in Corollary 8.16.
Finite strong existence and finite external-compression comparison are
applied to the exact upper rows; no infinite solution is assumed here. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The original fixed finite support is retained at every time. -/
def finiteGapProcess {Ω : Type*} (a : FiniteRow) (X : Particles Ω)
    (i : ℤ) (t : Time) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if a.HasGap i then ENNReal.ofReal (realGaps (fun j => X j t ω) i) else ⊤

/-- Checked finite strong existence constructs the entire upper-envelope
array in the original supplied Brownian filtration. -/
theorem exists_upper_envelope_strong_solutions
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {a : ℕ → FiniteRow} {C : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (β : ℝ) (hβ : 1 ≤ β) :
    ∃ U : ℕ → Particles Ω,
      (∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
        (upperEnvelopeRow a C hcap N).positions (U N)) ∧
      ∀ N, StrongFor P B (U N) := by
  have hex (N : ℕ) := exists_finite_strong_dyson hB (upperEnvelopeRow a C hcap N).labels β hβ
    (upperEnvelopeRow a C hcap N).positions
    (by simpa only [FiniteRow.labels, Finset.coe_Icc] using (upperEnvelopeRow a C hcap N).ordered)
  choose U hU hStrong using hex
  exact ⟨U, hU, hStrong⟩

/-- Upper-envelope solutions decrease in the index on their common finite
gap labels. The only support qualification is the exact nonempty-support
case required for the finite particle interval inclusion. -/
theorem upper_envelope_solution_gaps_antitone
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N)) :
    ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → (supGapSupport a N).Nonempty → ∀ t i,
      i ∈ supGapSupport a N → realGaps (fun j => U M j t ω) i ≤ realGaps (fun j => U N j t ω) i := by
  apply ae_all_iff.mpr
  intro N
  apply ae_all_iff.mpr
  intro M
  by_cases hNM : N ≤ M
  · by_cases hne : (supGapSupport a N).Nonempty
    · have hstart (i : ℤ) (hi : i ∈ Finset.Ico (upperEnvelopeRow a C hcap N).left (upperEnvelopeRow a C hcap N).right) :
          realGaps (upperEnvelopeRow a C hcap M).positions i ≤ realGaps (upperEnvelopeRow a C hcap N).positions i := by
        apply upperEnvelopeRow_gap_mono hcap hNM
        exact (upperEnvelopeRow_hasGap_iff hcap N i).mp
          ((FiniteRow.hasGap_iff_mem_Ico _ i).mpr hi)
      have hcmp := (hU N).gap_comparison hβ (upperEnvelopeRow_labels_mono hcap hNM hne) hstart (hU M)
      filter_upwards [hcmp] with ω hc
      intro _ _ t i hi
      exact hc t i ((FiniteRow.hasGap_iff_mem_Ico _ i).mp ((upperEnvelopeRow_hasGap_iff hcap N i).mpr hi))
    · exact Eventually.of_forall (fun ω _ hn => False.elim (hne hn))
  · exact Eventually.of_forall (fun ω hn => False.elim (hNM hn))

/-- The finite upper envelope dominates every later original finite system
on its own finite gap support, without nested original particle boundaries. -/
theorem upper_envelope_solution_dominates_original_gaps
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U X : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hX : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (X N)) :
    ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → (supGapSupport a N).Nonempty → ∀ t i,
      i ∈ supGapSupport a N → realGaps (fun j => X M j t ω) i ≤ realGaps (fun j => U N j t ω) i := by
  apply ae_all_iff.mpr
  intro N
  apply ae_all_iff.mpr
  intro M
  by_cases hNM : N ≤ M
  · by_cases hne : (supGapSupport a N).Nonempty
    · have hstart (i : ℤ) (hi : i ∈ Finset.Ico (upperEnvelopeRow a C hcap N).left (upperEnvelopeRow a C hcap N).right) :
          realGaps (a M).positions i ≤ realGaps (upperEnvelopeRow a C hcap N).positions i := by
        apply original_gap_le_upperEnvelopeRow hcap hNM
        exact (upperEnvelopeRow_hasGap_iff hcap N i).mp
          ((FiniteRow.hasGap_iff_mem_Ico _ i).mpr hi)
      have hcmp := (hU N).gap_comparison hβ (upperEnvelopeRow_labels_subset_original hcap hNM hne) hstart (hX M)
      filter_upwards [hcmp] with ω hc
      intro _ _ t i hi
      exact hc t i ((FiniteRow.hasGap_iff_mem_Ico _ i).mp ((upperEnvelopeRow_hasGap_iff hcap N i).mpr hi))
    · exact Eventually.of_forall (fun ω _ hn => False.elim (hne hn))
  · exact Eventually.of_forall (fun ω hn => False.elim (hNM hn))

/-- The upper extended gap processes decrease on every coordinate,
including `⊤` off support and the early empty-support cases. -/
theorem upper_envelope_extended_gaps_antitone
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N)) :
    ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → ∀ i t,
      finiteGapProcess (upperEnvelopeRow a C hcap M) (U M) i t ω ≤
        finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω := by
  classical
  filter_upwards [upper_envelope_solution_gaps_antitone hcap hβ hU] with ω hc
  intro N M hNM i t
  by_cases hi : i ∈ supGapSupport a N
  · have hiM := supGapSupport_mono a hNM hi
    rw [finiteGapProcess, ite_eq_left ((upperEnvelopeRow_hasGap_iff hcap M i).mpr hiM),
      finiteGapProcess, ite_eq_left ((upperEnvelopeRow_hasGap_iff hcap N i).mpr hi)]
    exact ENNReal.ofReal_le_ofReal (hc N M hNM ⟨i, hi⟩ t i hi)
  · simp only [finiteGapProcess, ite_eq_right (mt (upperEnvelopeRow_hasGap_iff hcap N i).mp hi), le_top]

/-- Original finite extended gaps are bounded above by the upper-envelope
process on every label. This is the exact right-hand comparison in (8.17). -/
theorem upper_envelope_extended_dominates_original
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U X : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hβ : 0 ≤ β)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hX : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (X N)) :
    ∀ᵐ ω ∂P, ∀ N M : ℕ, N ≤ M → ∀ i t,
      finiteGapProcess (a M) (X M) i t ω ≤ finiteGapProcess (upperEnvelopeRow a C hcap N) (U N) i t ω := by
  classical
  filter_upwards [upper_envelope_solution_dominates_original_gaps hcap hβ hU hX] with ω hc
  intro N M hNM i t
  by_cases hi : i ∈ supGapSupport a N
  · have hiM := (mem_supGapSupport_iff a N i).mp hi M hNM
    rw [finiteGapProcess, ite_eq_left hiM, finiteGapProcess,
      ite_eq_left ((upperEnvelopeRow_hasGap_iff hcap N i).mpr hi)]
    exact ENNReal.ofReal_le_ofReal (hc N M hNM ⟨i, hi⟩ t i hi)
  · simp only [finiteGapProcess, ite_eq_right (mt (upperEnvelopeRow_hasGap_iff hcap N i).mp hi), le_top]

end
end InfiniteDyson
