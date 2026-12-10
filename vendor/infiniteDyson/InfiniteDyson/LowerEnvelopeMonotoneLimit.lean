module

public import InfiniteDyson.LowerEnvelopeTsaiInputs

/-! The actual monotone lower limit in Proposition 8.15 of
Assiotis–Li, arXiv:2609.26386v1, (8.17) and the paragraph following (8.19).
The supremum is defined everywhere; its probability-one properties are
derived from the named regular comparison input. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u

def lowerEnvelopeGapLimit {Ω : Type*} (N₀ : ℕ) (L : ℕ → Particles Ω)
    (i : ℤ) (t : Time) (ω : Ω) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal (realGaps (fun j => L (N+N₀) j t ω) i)

def lowerEnvelopeGapProcess {Ω : Type*} (N₀ : ℕ) (L : ℕ → Particles Ω) : Particles Ω :=
  fun i t ω => (lowerEnvelopeGapLimit N₀ L i t ω).toReal

def lowerEnvelopeLimitPositions {Ω : Type*} (N₀ : ℕ) (L : ℕ → Particles Ω)
    (t : Time) (ω : Ω) : ℤ → ℝ := gapPrimitive (fun i => lowerEnvelopeGapProcess N₀ L i t ω)

@[simp] theorem realGaps_lowerEnvelopeLimitPositions {Ω : Type*} (N₀ : ℕ)
    (L : ℕ → Particles Ω) (t : Time) (ω : Ω) :
    realGaps (lowerEnvelopeLimitPositions N₀ L t ω) = fun i => lowerEnvelopeGapProcess N₀ L i t ω :=
  realGaps_gapPrimitive _

theorem lowerEnvelopeGapProcess_adapted
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} {a : ℕ → FiniteRow} {β κ p : ℝ} {density shift : ℕ → ℝ}
    {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N)) (i : ℤ) :
    Adapted F (lowerEnvelopeGapProcess N₀ L i) := by
  intro t
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro N
  exact ENNReal.measurable_ofReal.comp
    (((hL (N+N₀) (by omega)).1 (i+1) t).sub ((hL (N+N₀) (by omega)).1 i t))

/-- Countably many comparison events give all lower comparisons at every
real time, including comparison with the canonical solution. -/
theorem ae_lower_envelope_comparisons
    (hTsai : TsaiRegularGapComparisonInput.{u})
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hB : BrownianFamily P F B)
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hx : StrictMono x) (hd : ∀ N ≥ N₀, 0 < density N)
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P,
      (∀ i t, Monotone (fun N => realGaps (fun j => L (N+N₀) j t ω) i)) ∧
      ∀ N i t, realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i := by
  have hm (N M : ℕ) : ∀ᵐ ω ∂P, N ≤ M → ∀ i t,
      realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => L (M+N₀) j t ω) i := by
    by_cases hNM : N ≤ M
    · have hh := hTsai P F B β κ p (density (N+N₀)) (density (M+N₀))
        (shift (N+N₀)) (shift (M+N₀)) _ _ _ _ hβ hκ hκ1 hp
        (hd _ (by omega)) (hd _ (by omega)) hB (hL _ (by omega)) (hL _ (by omega))
        (fun i => lowerEnvelope_gaps_monotone hlim i (by omega))
      exact hh.mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hNM h))
  have hu (N : ℕ) : ∀ᵐ ω ∂P, ∀ i t,
      realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i := by
    apply hTsai P F B β κ p (density (N+N₀)) ρ (shift (N+N₀)) γ _ _ _ _
      hβ hκ hκ1 hp (hd _ (by omega)) hρ hB (hL _ (by omega)) hY
    intro i
    exact (lowerEnvelope_gaps_monotone hlim i).ge_of_tendsto
      (by simpa only [realGaps_lowerEnvelopePositions] using infGaps_toReal_tendsto hlim hx i) _
  filter_upwards [ae_all_iff.mpr (fun N => ae_all_iff.mpr (hm N)), ae_all_iff.mpr hu]
    with ω hm hu
  exact ⟨fun i t N M hNM => hm N M hNM i t, hu⟩

/-- The actual supremum is finite, positive, and approached by every lower
gap on one event; it lies between each tail member and the canonical gap. -/
theorem ae_lower_envelope_limit_properties
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {a : ℕ → FiniteRow} {β κ p : ℝ} {density shift : ℕ → ℝ}
    {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hcmp : ∀ᵐ ω ∂P,
      (∀ i t, Monotone (fun N => realGaps (fun j => L (N+N₀) j t ω) i)) ∧
      ∀ N i t, realGaps (fun j => L (N+N₀) j t ω) i ≤ realGaps (fun j => Y j t ω) i) :
    ∀ᵐ ω ∂P, ∀ i t,
      lowerEnvelopeGapLimit N₀ L i t ω ≠ ⊤ ∧
      0 < lowerEnvelopeGapProcess N₀ L i t ω ∧
      (∀ N, realGaps (fun j => L (N+N₀) j t ω) i ≤ lowerEnvelopeGapProcess N₀ L i t ω) ∧
      lowerEnvelopeGapProcess N₀ L i t ω ≤ realGaps (fun j => Y j t ω) i ∧
      Tendsto (fun N => realGaps (fun j => L (N+N₀) j t ω) i) atTop
        (𝓝 (lowerEnvelopeGapProcess N₀ L i t ω)) := by
  filter_upwards [hcmp, ae_all_iff.mpr (fun N => (hL (N+N₀) (by omega)).2)] with ω hc hl
  intro i t
  have hpos (N : ℕ) : 0 < realGaps (fun j => L (N+N₀) j t ω) i := (hl N).2.1.1 t i
  have hfin : lowerEnvelopeGapLimit N₀ L i t ω ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact iSup_le (fun N => ENNReal.ofReal_le_ofReal (hc.2 N i t))
  have hlo (N : ℕ) : realGaps (fun j => L (N+N₀) j t ω) i ≤ lowerEnvelopeGapProcess N₀ L i t ω := by
    have hh := ENNReal.toReal_mono hfin
      (le_iSup (fun N => ENNReal.ofReal (realGaps (fun j => L (N+N₀) j t ω) i)) N)
    rwa [ENNReal.toReal_ofReal (hpos N).le] at hh
  have hup : lowerEnvelopeGapProcess N₀ L i t ω ≤ realGaps (fun j => Y j t ω) i := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (iSup_le (fun N => ENNReal.ofReal_le_ofReal (hc.2 N i t)))
    rwa [ENNReal.toReal_ofReal ((hpos 0).le.trans (hc.2 0 i t))] at hh
  refine ⟨hfin, (hpos 0).trans_le (hlo 0), hlo, hup, ?_⟩
  have ht := (ENNReal.tendsto_toReal hfin).comp
    (tendsto_atTop_iSup (fun N M hNM => ENNReal.ofReal_le_ofReal (hc.1 i t hNM)))
  apply ht.congr'
  exact Eventually.of_forall (fun N => ENNReal.toReal_ofReal (hpos N).le)

end
end InfiniteDyson
