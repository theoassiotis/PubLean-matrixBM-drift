module

public import InfiniteDyson.UpperEnvelopeGapConstruction
public import InfiniteDyson.LowerEnvelopeRegularity

/-! The final upper-envelope identification in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15, following (8.19), proving the upper half of (8.16).
Tsai's greatest padded solutions and their vanishing-padding limit are
explicit external inputs. The actual upper solution, lower comparison,
countable probability-one intersection and continuity extension are proved. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The anchored initial row whose gaps are `l ∨ ε`. -/
def paddedGapPositions (x : ℤ → ℝ) (ε : ℝ) : ℤ → ℝ :=
  gapPrimitive (fun i => max (realGaps x i) ε)

@[simp] theorem realGaps_paddedGapPositions (x : ℤ → ℝ) (ε : ℝ) :
    realGaps (paddedGapPositions x ε) = fun i => max (realGaps x i) ε := realGaps_gapPrimitive _

/-- Literal greatest-solution property in the positive continuous
lower-density gap class: every adapted solution with smaller initial gaps
and positive lower density is dominated on the same Brownian space. -/
def GreatestLowerDensityGapSolution {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (B E : Particles Ω) (β : ℝ) (z : ℤ → ℝ) : Prop :=
  (∃ ρE : ℝ, 0 < ρE ∧ LowerDensityGapSolution P F B E β ρE z) ∧
  ∀ (ρQ : ℝ), 0 < ρQ → ∀ (y : ℤ → ℝ) (Q : Particles Ω),
    (∀ i, realGaps y i ≤ realGaps z i) → LowerDensityGapSolution P F B Q β ρQ y →
    ∀ᵐ ω ∂P, ∀ i t, Q i t ω ≤ E i t ω

/-- The precise Tsai inputs used by the source upper identification.
Only rational-time convergence is required; all-time identity is proved
using the already checked continuity of the upper and canonical paths. -/
structure TsaiGreatestPaddingApproximation {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (B L : Particles Ω) (β : ℝ) (x : ℤ → ℝ)
    (ε : ℕ → ℝ) (E : ℕ → Particles Ω) : Prop where
  padding_pos : ∀ k, 0 < ε k
  padding_antitone : Antitone ε
  padding_tendsto_zero : Tendsto ε atTop (𝓝 0)
  greatest : ∀ k, GreatestLowerDensityGapSolution P F B (E k) β (paddedGapPositions x (ε k))
  limit_at_rationals : ∀ (i : ℤ) (q : ℚ), ∀ᵐ ω ∂P,
    Tendsto (fun k => E k i (q : ℝ).toNNReal ω) atTop (𝓝 (L i (q : ℝ).toNNReal ω))

/-- Countable rational comparison and continuity give an all-time identity.
No monotonicity or continuity of the padded paths is needed for this step. -/
theorem continuous_eq_of_rational_sandwich
    {Q L : Time → ℝ} {E : ℕ → Time → ℝ}
    (hQ : Continuous Q) (hL : Continuous L)
    (hbelow : ∀ t, L t ≤ Q t) (habove : ∀ k t, Q t ≤ E k t)
    (hlim : ∀ q : ℚ, Tendsto (fun k => E k (q : ℝ).toNNReal) atTop
      (𝓝 (L (q : ℝ).toNNReal))) : ∀ t, Q t = L t := by
  have hr (q : ℚ) : Q (q : ℝ).toNNReal = L (q : ℝ).toNNReal := by
    apply le_antisymm
    · exact ge_of_tendsto (hlim q) (Eventually.of_forall (fun k => habove k _))
    · exact hbelow _
  have he : (fun r : ℝ => Q r.toNNReal) = (fun r : ℝ => L r.toNNReal) :=
    Rat.denseRange_cast.equalizer (hQ.comp continuous_real_toNNReal)
      (hL.comp continuous_real_toNNReal) (funext hr)
  intro t
  simpa only [Real.toNNReal_coe] using congrFun he (t : ℝ)

/-- A supplied greatest-padding approximation identifies every adapted
lower-density solution from `x` lying above the canonical continuous gap
process. Its external hypotheses are exactly the source comparison and
vanishing-padding limit, not the requested upper identity. -/
theorem LowerDensityGapSolution.eq_of_greatest_padding
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Q L : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ} {ε : ℕ → ℝ} {E : ℕ → Particles Ω}
    (hQ : LowerDensityGapSolution P F B Q β ρ x) (hρ : 0 < ρ)
    (hTsai : TsaiGreatestPaddingApproximation P F B L β x ε E)
    (hL : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => L i t ω))
    (hbelow : ∀ᵐ ω ∂P, ∀ i t, L i t ω ≤ Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i t, Q i t ω = L i t ω := by
  have hupper (k : ℕ) : ∀ᵐ ω ∂P, ∀ i t, Q i t ω ≤ E k i t ω :=
    (hTsai.greatest k).2 ρ hρ x Q
      (fun i => by rw [realGaps_paddedGapPositions]; exact le_max_left _ _) hQ
  have hrat : ∀ᵐ ω ∂P, ∀ (i : ℤ) (q : ℚ), Tendsto
      (fun k => E k i (q : ℝ).toNNReal ω) atTop (𝓝 (L i (q : ℝ).toNNReal ω)) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hTsai.limit_at_rationals i))
  filter_upwards [hQ.2, hL, hbelow, ae_all_iff.mpr hupper, hrat] with ω hq hl hb hu hr
  intro i
  exact continuous_eq_of_rational_sandwich (hq.1 i) (hl i) (hb i)
    (fun k t => hu k i t) (hr i)

/-- Actual upper-limit identity from the explicit Tsai greatest-padding
input and a supplied actual regular canonical solution. All upper solution
properties and the canonical-to-upper comparison are discharged here. -/
theorem ae_upper_envelope_eq_canonical_of_greatest_padding
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω} {ε : ℕ → ℝ} {E : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hTsai : TsaiGreatestPaddingApproximation P F B
      (fun i t ω => realGaps (fun j => Y j t ω) i) β x ε E) :
    ∀ᵐ ω ∂P, ∀ i t, upperEnvelopeGapProcess a C hcap U i t ω = realGaps (fun j => Y j t ω) i := by
  apply (upperEnvelopeGapProcess_solution hcap hlim hB hx hβ hκ hκ1 hρ hU hY).eq_of_greatest_padding hρ hTsai
  · filter_upwards [hY.2] with ω hy
    exact hy.2.1.2.1
  · filter_upwards [ae_upperEnvelopeGapLimit_dominates_regular hcap hlim hx hβ hκ hκ1 hρ hU hY,
      hY.2] with ω hb hy
    intro i t
    have hh := ENNReal.toReal_mono (upperEnvelopeGapLimit_ne_top hcap hlim i t ω) (hb i t)
    rwa [ENNReal.toReal_ofReal (hy.2.1.1 t i).le] at hh

/-- The upper half of source (8.16), with only its precise external Tsai
padding input remaining. Continuity, actual dynamics, and Dini are checked. -/
theorem ae_upper_envelope_uniform_canonical_of_greatest_padding
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω} {ε : ℕ → ℝ} {E : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hTsai : TsaiGreatestPaddingApproximation P F B
      (fun i t ω => realGaps (fun j => Y j t ω) i) β x ε E) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn (fun N t => realGaps (fun j => U N j t ω) i)
      (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  filter_upwards [ae_upper_envelope_uniform_limit hcap hlim hB hx hβ hκ hκ1 hρ hU hY,
    ae_upper_envelope_eq_canonical_of_greatest_padding hcap hlim hB hx hβ hκ hκ1 hρ hU hY hTsai]
    with ω hu he
  intro i T
  simpa only [show (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal) =
    (fun t => realGaps (fun j => Y j t ω) i) from funext (he i)] using hu i T

/-- The literal source padding sequence `2⁻ᵏ`. -/
def dyadicGapPadding (k : ℕ) : ℝ := (1/2 : ℝ)^k

theorem dyadicGapPadding_pos (k : ℕ) : 0 < dyadicGapPadding k := pow_pos (by norm_num) _

theorem dyadicGapPadding_antitone : Antitone dyadicGapPadding := by
  apply antitone_nat_of_succ_le
  intro k
  change (1/2 : ℝ)^(k+1) ≤ (1/2 : ℝ)^k
  rw [pow_succ]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) k]

theorem dyadicGapPadding_tendsto_zero : Tendsto dyadicGapPadding atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Exact normalization of the selected padding as the inverse dyadic power. -/
theorem dyadicGapPadding_eq_inv_pow (k : ℕ) : dyadicGapPadding k = ((2 : ℝ)^k)⁻¹ := by
  simp only [dyadicGapPadding, one_div, inv_pow]

/-- The source's dyadic approximation packet from its two explicit Tsai
assertions. The positive decreasing vanishing padding itself is proved. -/
theorem tsaiGreatestPaddingApproximation_dyadic
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B L : Particles Ω} {β : ℝ} {x : ℤ → ℝ} {E : ℕ → Particles Ω}
    (hgreatest : ∀ k, GreatestLowerDensityGapSolution P F B (E k) β
      (paddedGapPositions x (dyadicGapPadding k)))
    (hlimit : ∀ (i : ℤ) (q : ℚ), ∀ᵐ ω ∂P,
      Tendsto (fun k => E k i (q : ℝ).toNNReal ω) atTop (𝓝 (L i (q : ℝ).toNNReal ω))) :
    TsaiGreatestPaddingApproximation P F B L β x dyadicGapPadding E :=
  ⟨dyadicGapPadding_pos, dyadicGapPadding_antitone, dyadicGapPadding_tendsto_zero, hgreatest, hlimit⟩

/-- The full original finite-gap squeeze, given the lower envelope's
uniform limit. The supplied lower regular solutions derive their own
finite-system comparisons; the upper comparisons, identity and Dini are
already discharged. This is the exact remaining transfer in Corollary 8.16. -/
theorem ae_original_gap_uniform_of_regular_lower_limit_and_greatest_padding
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U X L : ℕ → Particles Ω} {ε : ℕ → ℝ} {E : ℕ → Particles Ω}
    {N₀ : ℕ} {density shift : ℕ → ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hX : ∀ N, FiniteDysonSolution P F B β (a N).labels (a N).positions (X N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hTsai : TsaiGreatestPaddingApproximation P F B
      (fun i t ω => realGaps (fun j => Y j t ω) i) β x ε E)
    (hdensity : ∀ N ≥ N₀, 0 < density N)
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hlower : ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => L N j t ω) i) (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T)) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => X N j t ω) i) (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  have hcmp (N : ℕ) : ∀ᵐ ω ∂P, N₀ ≤ N → ∀ t i, (a N).HasGap i →
      realGaps (fun j => L N j t ω) i ≤ realGaps (fun j => X N j t ω) i := by
    by_cases hN : N₀ ≤ N
    · have hh := (hX N).gap_comparison_regular hβ hκ hκ1 (hdensity N hN)
        (fun i hi => lowerEnvelope_gap_le_original le_rfl ((FiniteRow.hasGap_iff_mem_Ico _ i).mpr hi)) (hL N hN)
      filter_upwards [hh] with ω hc
      intro _ t i hi
      exact hc t i ((FiniteRow.hasGap_iff_mem_Ico _ i).mp hi)
    · exact Eventually.of_forall (fun _ hn => False.elim (hN hn))
  have hbelow : ∀ᵐ ω ∂P, ∀ i, ∀ᶠ N in atTop, ∀ t,
      realGaps (fun j => L N j t ω) i ≤ realGaps (fun j => X N j t ω) i := by
    filter_upwards [ae_all_iff.mpr hcmp] with ω hc
    intro i
    filter_upwards [eventually_ge_atTop N₀, eventually_mem_supGapSupport hlim i] with N hN hi t
    exact hc N hN t i ((mem_supGapSupport_iff a N i).mp hi N le_rfl)
  exact ae_original_gap_uniform_of_envelope_limits hcap hβ hU hX hlim
    (ae_upper_envelope_continuous hcap hlim hB hx hβ hκ hκ1 hρ hU hY)
    (ae_upper_envelope_eq_canonical_of_greatest_padding hcap hlim hB hx hβ hκ hκ1 hρ hU hY hTsai)
    hlower hbelow

/-- The finite strong-existence theorem constructs an actual upper array
converging compact-uniformly to the supplied canonical solution's gaps,
under precisely the explicit greatest-padding input above. -/
theorem exists_upper_envelope_canonical_approximation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {ε : ℕ → ℝ} {E : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y)
    (hTsai : TsaiGreatestPaddingApproximation P F B
      (fun i t ω => realGaps (fun j => Y j t ω) i) β x ε E) :
    ∃ U : ℕ → Particles Ω,
      (∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
        (upperEnvelopeRow a C hcap N).positions (U N)) ∧
      (∀ N, StrongFor P B (U N)) ∧
      StrongFor P B (upperEnvelopeGapProcess a C hcap U) ∧
      (∀ᵐ ω ∂P, ∀ i t, upperEnvelopeGapProcess a C hcap U i t ω = realGaps (fun j => Y j t ω) i) ∧
      ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn (fun N t => realGaps (fun j => U N j t ω) i)
        (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  obtain ⟨U, hU, hs⟩ := exists_upper_envelope_strong_solutions hB hcap β hβ
  refine ⟨U, hU, hs, upperEnvelopeGapProcess_strong hcap hs, ?_, ?_⟩
  · exact ae_upper_envelope_eq_canonical_of_greatest_padding hcap hlim hB hx
      (zero_le_one.trans hβ) hκ hκ1 hρ hU hY hTsai
  · exact ae_upper_envelope_uniform_canonical_of_greatest_padding hcap hlim hB hx
      (zero_le_one.trans hβ) hκ hκ1 hρ hU hY hTsai

/-- The adjacent-gap convergence supplied by the preceding squeeze also
gives the signed cumulative-gap convergence used by the checked particle
reconstruction. The finite sum uses both physical label directions. -/
theorem ae_cumulative_gap_limit_of_adjacent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Particles Ω} {Y : Particles Ω}
    (hgap : ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => X N j t ω) i)
      (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T)) :
    ∀ᵐ ω ∂P, ∀ T i, TendstoUniformlyOn (fun N t => X N i t ω-X N 0 t ω)
      (fun t => Y i t ω-Y 0 t ω) atTop (Iic T) := by
  filter_upwards [hgap] with ω hg
  intro T i
  exact cumulative_gaps_tendstoUniformlyOn_of_gap_convergence T (fun j => hg j T) i

end
end InfiniteDyson
