module

public import InfiniteDyson.GapTailEnvelopes

/-! Deterministic regularity and reconstruction of the lower envelopes in
Assiotis–Li, arXiv:2609.26386v1, Definition 8.10, Lemma 8.11 and (8.9).
No existence of an infinite stochastic system is used in this module. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Anchoring the lower tail envelope at particle zero. -/
def lowerEnvelopePositions (a : ℕ → FiniteRow) (N : ℕ) : ℤ → ℝ :=
  gapPrimitive (fun i => (infGaps a N i).toReal)

@[simp] theorem realGaps_lowerEnvelopePositions (a : ℕ → FiniteRow) (N : ℕ) :
    realGaps (lowerEnvelopePositions a N) = fun i => (infGaps a N i).toReal :=
  realGaps_gapPrimitive _

@[simp] theorem lowerEnvelopePositions_zero (a : ℕ → FiniteRow) (N : ℕ) :
    lowerEnvelopePositions a N 0 = 0 := gapPrimitive_zero _

/-- Padded convergence alone makes every lower tail coordinate finite,
including the early envelopes before the regular index. -/
theorem infGaps_ne_top_of_padded_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (N : ℕ) (i : ℤ) : infGaps a N i ≠ ⊤ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_mem_supGapSupport hlim i)
  have hi := (mem_supGapSupport_iff a (max N M) i).mp (hM _ (le_max_right _ _))
    (max N M) le_rfl
  exact ne_top_of_le_ne_top ((FiniteRow.gap_ne_top_iff _ _).mpr hi)
    (iInf_le (fun n : {n : ℕ // N ≤ n} => (a n.val).gap i) ⟨max N M, le_max_left _ _⟩)

/-- The real lower gaps increase, with finiteness justified from the actual
padded convergence rather than from an implicit convention at `⊤`. -/
theorem lowerEnvelope_gaps_monotone {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal))) (i : ℤ) :
    Monotone (fun N => realGaps (lowerEnvelopePositions a N) i) := by
  intro N M hNM
  simp only [realGaps_lowerEnvelopePositions]
  exact ENNReal.toReal_mono (infGaps_ne_top_of_padded_tendsto hlim M i)
    (infGaps_monotone a i hNM)

/-- Every regular lower initial envelope is strictly ordered on all labels. -/
theorem lowerEnvelopePositions_strictMono {a : ℕ → FiniteRow} {κ ρ p : ℝ} {N : ℕ}
    (hreg : RegularGaps κ ρ p (fun i => (infGaps a N i).toReal)) :
    StrictMono (lowerEnvelopePositions a N) := hreg.gapPrimitive_regular.strictMono

/-- A fixed lower envelope lies below every later original active gap. -/
theorem lowerEnvelope_gap_le_original {a : ℕ → FiniteRow} {N M : ℕ} (hNM : N ≤ M)
    {i : ℤ} (hi : (a M).HasGap i) :
    realGaps (lowerEnvelopePositions a N) i ≤ realGaps (a M).positions i := by
  rw [realGaps_lowerEnvelopePositions]
  exact infGaps_toReal_le_realGaps hNM hi

/-- The lower reconstructed initial rows converge to the limiting row
anchored at zero, as required by the lower comparison construction. -/
theorem lowerEnvelopePositions_tendsto {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (i : ℤ) :
    Tendsto (fun N => lowerEnvelopePositions a N i) atTop (𝓝 (x i-x 0)) := by
  simpa only [lowerEnvelopePositions, gapPrimitive_realGaps] using
    gapPrimitive_tendsto (infGaps_toReal_tendsto hlim hx) i

/-- Exact deterministic lower-envelope data from the unchanged approximation
hypothesis: positive densities, their limit, regular strictly ordered rows,
the uniform density-error constant in (8.9), and domination of all later
finite rows. This statement constructs no stochastic infinite solution. -/
theorem RegularApproximation.lower_envelope_initial_data
    {κ ρ p : ℝ} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    (ha : RegularApproximation κ ρ p a x) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∃ density : ℕ → ℝ,
      (∀ N, 0 < density N) ∧ Tendsto density atTop (𝓝 ρ) ∧
      ∀ N ≥ N₀,
        RegularGaps κ (density N) p (realGaps (lowerEnvelopePositions a N)) ∧
        StrictMono (lowerEnvelopePositions a N) ∧
        (∀ m : ℤ, m ≠ 0 → Real.rpow |(m : ℝ)| κ *
          |gapAverage (realGaps (lowerEnvelopePositions a N)) 1 m-density N| ≤ C) ∧
        ∀ M ≥ N, ∀ i, (a M).HasGap i →
          realGaps (lowerEnvelopePositions a N) i ≤ realGaps (a M).positions i := by
  obtain ⟨C, N₀, density, hpos, hlim, htail, _⟩ := ha.2
  refine ⟨C, N₀, density, hpos, hlim, ?_⟩
  intro N hN
  obtain ⟨_, hreg, hden⟩ := htail N hN
  refine ⟨?_, lowerEnvelopePositions_strictMono hreg, ?_, ?_⟩
  · simpa only [realGaps_lowerEnvelopePositions] using hreg
  · simpa only [realGaps_lowerEnvelopePositions] using hden
  · intro M hNM i hi
    exact lowerEnvelope_gap_le_original hNM hi

end
end InfiniteDyson
