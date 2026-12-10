module

public import InfiniteDyson.UpperEnvelopeLowerDensity

/-! Actual upper-envelope gap construction in Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.15. A supplied regular lower solution
is explicit. The output is an original-filtration continuous positive gap
solution with absolutely convergent drift and uniform positive lower density;
canonical/greatest-solution identification is a separate source input. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Real-valued version of the literal upper gap limit. -/
def upperEnvelopeGapProcess {Ω : Type*} (a : ℕ → FiniteRow) (C : ℝ)
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (U : ℕ → Particles Ω) : Particles Ω :=
  fun i t ω => (upperEnvelopeGapLimit a C hcap U i t ω).toReal




def LowerDensityGapSolution {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (B Q : Particles Ω)
    (β ρ : ℝ) (x : ℤ → ℝ) : Prop :=
  (∀ i, Adapted F (Q i)) ∧ ∀ᵐ ω ∂P,
    (∀ i, Continuous (fun t => Q i t ω)) ∧ (∀ i t, 0 < Q i t ω) ∧
    (∀ i, Q i 0 ω = realGaps x i) ∧ UniformGapLowerDensity ρ (fun t i => Q i t ω) ∧
    ∀ i,
      (∀ t, Summable (fun k => gapCompressionTerm (gapPrimitive (fun j => Q j t ω)) i k)) ∧
      (∀ a₀ b₀ : ℝ, IntervalIntegrable (fun r => absoluteAdjacentGapDrift
        (gapPrimitive (fun j => Q j r.toNNReal ω)) i) volume a₀ b₀) ∧
      ∀ t, Q i t ω = realGaps x i + (B (i+1) t ω-B i t ω) + β/2 *
        ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift (gapPrimitive (fun j => Q j r.toNNReal ω)) i

/-- Original-filtration adaptation follows from the literal countable infimum. -/
theorem upperEnvelopeGapProcess_adapted
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {C β : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hU : ∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
      (upperEnvelopeRow a C hcap N).positions (U N)) (i : ℤ) :
    Adapted F (upperEnvelopeGapProcess a C hcap U i) :=
  fun t => ENNReal.measurable_toReal.comp (upperEnvelopeGapLimit_adapted hcap hU i t)

 
theorem upperEnvelopeGapProcess_strong
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : Particles Ω}
    {a : ℕ → FiniteRow} {C : ℝ} {U : ℕ → Particles Ω}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hU : ∀ N, StrongFor P B (U N)) : StrongFor P B (upperEnvelopeGapProcess a C hcap U) :=
  fun i t => ENNReal.measurable_toReal.comp (upperEnvelopeGapLimit_strong hcap hU i t)

/-- Every actual finite upper array has the stated complete gap-solution
specification, conditional only on the supplied regular lower process. -/
theorem upperEnvelopeGapProcess_solution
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
    LowerDensityGapSolution P F B (upperEnvelopeGapProcess a C hcap U) β ρ x := by
  refine ⟨upperEnvelopeGapProcess_adapted hcap hU, ?_⟩
  filter_upwards [ae_upper_envelope_continuous hcap hlim hB hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_pos hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upperEnvelopeGapLimit_initial hcap hB hU hlim,
    ae_upper_envelope_uniform_lower_density hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upper_envelope_compression_summable hcap hlim hx hβ hκ hκ1 hρ hU hY,
    ae_upper_envelope_gap_equation hcap hlim hx hβ hκ hκ1 hρ hU hY]
    with ω hc hp hz hd hs he
  refine ⟨hc, hp, ?_, hd, ?_⟩
  · intro i
    change (upperEnvelopeGapLimit a C hcap U i 0 ω).toReal = _
    rw [hz i, ENNReal.toReal_ofReal]
    exact (sub_pos.mpr (hx (by omega))).le
  · intro i
    exact ⟨hs i, (he i).1, (he i).2⟩

/-- The finite strong-existence theorem actually constructs the upper array
and its strong continuous positive lower-density gap limit. No upper array,
integrable majorant, time-integral limit or continuity is left as an input. -/
theorem exists_upper_envelope_gap_solution
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {C β κ ρ p γ : ℝ}
    (hcap : ∀ n i, (a n).HasGap i → realGaps (a n).positions i ≤ C)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hB : BrownianFamily P F B) (hx : StrictMono x)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hY : RegularDysonSolution P G B β κ ρ p γ x Y) :
    ∃ U : ℕ → Particles Ω,
      (∀ N, FiniteDysonSolution P F B β (upperEnvelopeRow a C hcap N).labels
        (upperEnvelopeRow a C hcap N).positions (U N)) ∧
      (∀ N, StrongFor P B (U N)) ∧
      StrongFor P B (upperEnvelopeGapProcess a C hcap U) ∧
      LowerDensityGapSolution P F B (upperEnvelopeGapProcess a C hcap U) β ρ x ∧
      ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn (fun N t => realGaps (fun j => U N j t ω) i)
        (fun t => upperEnvelopeGapProcess a C hcap U i t ω) atTop (Iic T) := by
  obtain ⟨U, hU, hUs⟩ := exists_upper_envelope_strong_solutions hB hcap β hβ
  refine ⟨U, hU, hUs, upperEnvelopeGapProcess_strong hcap hUs,
    upperEnvelopeGapProcess_solution hcap hlim hB hx (zero_le_one.trans hβ) hκ hκ1 hρ hU hY, ?_⟩
  exact ae_upper_envelope_uniform_limit hcap hlim hB hx (zero_le_one.trans hβ) hκ hκ1 hρ hU hY

end
end InfiniteDyson
