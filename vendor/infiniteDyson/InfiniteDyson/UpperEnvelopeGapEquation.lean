module

public import InfiniteDyson.UpperEnvelopeDriftIntegral
public import InfiniteDyson.EnvelopeUniformTransfer

/-! The actual continuous upper gap limit and its integral equation in
Assiotis–Li, arXiv:2609.26386v1, Proposition 8.15, after (8.18).
A regular lower solution is supplied explicitly. Identification with the
canonical/greatest infinite solution is not asserted. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The constructed upper limit solves the actual adjacent-gap integral
equation with the original Brownian driver and the exact limiting initial
gaps. Its drift is locally integrable at all real endpoints. -/
theorem ae_upper_envelope_gap_equation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i,
      (∀ a₀ b₀ : ℝ, IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i) volume a₀ b₀) ∧
      ∀ t : Time, (upperEnvelopeGapLimit a C hcap U i t ω).toReal =
        realGaps x i + (B (i+1) t ω-B i t ω) + β/2 *
          ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift
            (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i := by
  filter_upwards [ae_upper_envelope_real_gaps_tendsto hcap hβ hU hlim,
    ae_upper_envelope_integrated_drift_limit hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_all_iff.mpr (fun N => (hU N).ae_adjacent_gap_equation)] with ω hg hi he
  intro i
  refine ⟨fun a₀ b₀ => (hi i a₀ b₀).1, ?_⟩
  intro t
  have hinit : Tendsto (fun N => realGaps (upperEnvelopeRow a C hcap N).positions i)
      atTop (𝓝 (realGaps x i)) := by
    simpa only [upperEnvelopeRow_realGaps] using supGaps_toReal_tendsto hlim hx i
  have hr := (hinit.add_const (B (i+1) t ω-B i t ω)).add ((hi i 0 t).2.const_mul (β/2))
  have hr' : Tendsto (fun N => realGaps (fun j => U N j t ω) i) atTop
      (𝓝 (realGaps x i + (B (i+1) t ω-B i t ω) + β/2 *
        ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift
          (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i)) := by
    apply hr.congr'
    filter_upwards [eventually_mem_supGapSupport hlim i] with N hN
    have hn := (upperEnvelopeRow_hasGap_iff hcap N i).mpr hN
    exact (he N i hn.1 hn.2 t).2.symm
  have hgl : Tendsto (fun N => realGaps (fun j => U N j t ω) i) atTop
      (𝓝 (upperEnvelopeGapLimit a C hcap U i t ω).toReal) := by
    simpa only [realGaps_upperEnvelopeLimitPositions] using hg i t
  exact tendsto_nhds_unique hgl hr'

/-- Actual Brownian continuity and the locally integrable limiting drift
prove continuity of the upper gap limit; it is not a Dini hypothesis here. -/
theorem ae_upper_envelope_continuous
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal) := by
  filter_upwards [ae_upper_envelope_gap_equation hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_all_iff.mpr (fun i => (hB.1 i).1.cont)] with ω he hb
  intro i
  have hp : Continuous (fun t : Time => ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift
      (upperEnvelopeLimitPositions a C hcap U r.toNNReal ω) i) :=
    (intervalIntegral.continuous_primitive (he i).1 0).comp NNReal.continuous_coe
  apply ((continuous_const.add ((hb (i+1)).sub (hb i))).add (continuous_const.mul hp)).congr
  intro t
  exact (he i).2 t |>.symm

/-- Dini now gives actual compact uniform convergence of the finite upper
gaps to their constructed limit, with continuity fully discharged.
The remaining source identification with the canonical solution is separate. -/
theorem ae_upper_envelope_uniform_limit
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F G : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N))
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => U N j t ω) i)
      (fun t => (upperEnvelopeGapLimit a C hcap U i t ω).toReal) atTop (Iic T) :=
  ae_upperEnvelopeGapLimit_uniform_of_continuous hcap hβ hU hlim
    (ae_upper_envelope_continuous hcap hlim hB hx hβ hκ hκ1 hρ hU hY)

end
end InfiniteDyson
