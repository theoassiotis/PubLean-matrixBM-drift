module

public import InfiniteDyson.UpperEnvelopeGapEquation

/-! Source compatibility and actual absolute convergence of the gap drift
in Assiotis–Li, arXiv:2609.26386v1, (8.15), (8.18). The positive lower
density route does not require separate principal values for the upper limit. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section



theorem RegularGaps.absoluteAdjacentGapDrift_eq_infiniteGapDrift
    {κ ρ p : ℝ} {x : ℤ → ℝ} (h : RegularGaps κ ρ p (realGaps x))
    (hκ : 0 < κ) (hρ : 0 < ρ) (i : ℤ) :
    absoluteAdjacentGapDrift x i = infiniteGapDrift x i := by
  have hlabels (k : ℤ) : ∀ᶠ N : ℕ in atTop, k ∈ Finset.Icc (-(N : ℤ)) N := by
    filter_upwards [eventually_ge_atTop k.natAbs] with N hN
    simp only [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast hN
  have ha := finite_gap_drifts_tendsto_of_regular_lower i hlabels h.strictMono h hκ hρ
    (h.1 i).le (fun _ => tendsto_const_nhds)
    (Eventually.of_forall (fun _ => h.strictMono.strictMonoOn _))
    (Eventually.of_forall (fun _ _ _ => le_rfl)) (Eventually.of_forall (fun _ => le_rfl))
  have hp := (h.labelCenteredDrift_tendsto hκ hρ (i+1)).sub
    (h.labelCenteredDrift_tendsto hκ hρ i)
  have hp' : Tendsto (fun N : ℕ => finiteGapDrift (Finset.Icc (-(N : ℤ)) N) x i)
      atTop (𝓝 (infiniteGapDrift x i)) := by
    simpa only [finiteGapDrift, finiteDrift_eq_sum, labelBlock, infiniteGapDrift] using hp
  exact tendsto_nhds_unique ha hp'

/-- A global gap comparison gives the source compression majorant on both
infinite tails, by restricting the telescoping argument to the interval
containing the three labels. -/
theorem gapCompressionTerm_le_global_majorant
    {x y : ℤ → ℝ} {M : ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hg : ∀ j, realGaps y j ≤ realGaps x j) {i k : ℤ} (hM : realGaps x i ≤ M) :
    gapCompressionTerm x i k ≤ M * adjacentReciprocalProduct y i k := by
  apply gapCompressionTerm_le_regular_majorant
    (l := min i k) (u := max (i+1) k) (hx.strictMonoOn _) hy
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · exact fun j _ => hg j
  · exact hM

/-- A positive gap vector above one regular lower row has an absolutely
summable adjacent compression series. No regularity or principal-value
hypothesis on that upper vector is required. -/
theorem summable_gapCompression_of_regular_lower
    {x y : ℤ → ℝ} {κ ρ p : ℝ} (hx : StrictMono x)
    (hy : RegularGaps κ ρ p (realGaps y)) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hg : ∀ j, realGaps y j ≤ realGaps x j) (i : ℤ) :
    Summable (fun k => gapCompressionTerm x i k) := by
  have hx0 : 0 ≤ realGaps x i := (sub_pos.mpr (hx (by omega))).le
  apply ((hy.summable_adjacentReciprocalProduct hκ hρ i).mul_left (realGaps x i)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (gapCompressionTerm_nonneg hx0)]
  exact gapCompressionTerm_le_global_majorant hx hy.strictMono hg le_rfl

/-- Actual absolute convergence of every upper-limit gap drift, at every
time and label on one event. Thus the series in the constructed limit
equation is the source's genuine convergent series, not a default `tsum`. -/
theorem ae_upper_envelope_compression_summable
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, Summable (fun k => gapCompressionTerm
      (upperEnvelopeLimitPositions a C hcap U t ω) i k) := by
  filter_upwards [ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_pos hcap hlim hx hβ hκ hκ1 hρ hU hY, hY.2] with ω hb hp hy
  intro i t
  have hz : StrictMono (upperEnvelopeLimitPositions a C hcap U t ω) := by
    apply strictMono_int_of_lt_succ
    intro j
    apply sub_pos.mp
    change 0 < realGaps (upperEnvelopeLimitPositions a C hcap U t ω) j
    rw [realGaps_upperEnvelopeLimitPositions]
    exact hp j t
  apply summable_gapCompression_of_regular_lower hz (hy.2.1.regularGaps_at t) hκ hρ _ i
  intro j
  have hh := ENNReal.toReal_mono (upperEnvelopeGapLimit_ne_top hcap hlim j t ω) (hb j t)
  rw [ENNReal.toReal_ofReal (hy.2.1.1 t j).le] at hh
  simpa only [realGaps_upperEnvelopeLimitPositions] using hh

end
end InfiniteDyson
