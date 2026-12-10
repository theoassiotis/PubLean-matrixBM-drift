module

public import InfiniteDyson.LowerEnvelopeDensityPropagation

/-! Identification of the actual lower supremum and Dini convergence in
Assiotis–Li, arXiv:2609.26386v1, Proposition 8.15, (8.20) and its final
paragraph. The external Tsai inputs are named individually. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson
noncomputable section
universe u



theorem gapAverage_mono_of_nonneg {l q : ℤ → ℝ} {p : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hq : ∀ i, l i ≤ q i) (hp : 0 ≤ p) (m : ℤ) :
    gapAverage l p m ≤ gapAverage q p m := by
  unfold gapAverage
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (hl i) (hq i) hp)) (Nat.cast_nonneg _)

/-- The density conclusion of Tsai Lemma 6.4 and the canonical upper
moment bound give the full regular gap path required for uniqueness. -/
theorem regularGapPath_of_density_bound_and_regular_upper
    {q : Time → ℤ → ℝ} {y : Time → ℤ → ℝ} {κ ρ p : ℝ}
    (hqpos : ∀ t i, 0 < q t i) (hqc : ∀ i, Continuous (fun t => q t i))
    (hden : ∀ T : Time, ∃ D : ℝ, ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      Real.rpow |(m : ℝ)| κ * |gapAverage (q t) 1 m-ρ| ≤ D)
    (hy : RegularGapPath κ ρ p y) (hp : 0 ≤ p)
    (hcomp : ∀ t i, q t i ≤ realGaps (y t) i) :
    RegularGapPath κ ρ p (fun t => gapPrimitive (q t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [realGaps_gapPrimitive] using hqpos
  · simpa only [realGaps_gapPrimitive] using hqc
  · intro T
    obtain ⟨D, hD⟩ := hden T
    obtain ⟨D', M, hM⟩ := hy.2.2 T
    refine ⟨D, M, ?_⟩
    intro t ht m hm
    rw [realGaps_gapPrimitive]
    exact ⟨hD t ht m hm,
      (gapAverage_mono_of_nonneg (fun i => (hqpos t i).le) (hcomp t) hp m).trans (hM t ht m hm).2⟩

/-- The literal lower supremum equals the supplied canonical gaps on one
probability-one event at every label and every real time. -/
theorem ae_lower_envelope_eq_canonical_of_tsai
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hUnique : TsaiRegularGapUniquenessInput.{u})
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hB : BrownianFamily P F B)
    (hx : RegularGaps κ ρ p (realGaps x))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hd : ∀ N ≥ N₀, 0 < density N) (hdlim : Tendsto density atTop (𝓝 ρ))
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i t, lowerEnvelopeGapProcess N₀ L i t ω =
      realGaps (fun j => Y j t ω) i := by
  have hcmp := ae_lower_envelope_comparisons hComparison hβ hκ hκ1 hρ hp hB
    hlim hx.strictMono hd hL hY
  obtain ⟨hQ, hblocks⟩ := lowerEnvelopeGapProcess_solution_and_blocks hB hκ hκ1 hρ hd hdlim
    hlim hx.strictMono hL hY hcmp
  have hden := hDensity P F B (lowerEnvelopeGapProcess N₀ L) β κ ρ p x
    hβ hκ hκ1 hρ hp hB hx hQ hblocks
  have hR := hY.lowerDensityGapSolution hB hκ hκ1 hρ (by linarith : ρ/2 ≤ ρ)
  have hQreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p
      (fun t => gapPrimitive (fun i => lowerEnvelopeGapProcess N₀ L i t ω)) := by
    filter_upwards [hQ.2, hden, hY.2, ae_lower_envelope_limit_properties hL hcmp]
      with ω hq hd hy ht
    exact regularGapPath_of_density_bound_and_regular_upper (fun t i => hq.2.1 i t)
      hq.1 hd hy.2.1 (by linarith) (fun t i => (ht i t).2.2.2.1)
  have hRreg : ∀ᵐ ω ∂P, RegularGapPath κ ρ p
      (fun t => gapPrimitive (fun i => realGaps (fun j => Y j t ω) i)) := by
    filter_upwards [hY.2] with ω hy
    simpa only [RegularGapPath, realGaps_gapPrimitive] using hy.2.1
  have heq := hUnique P F B (lowerEnvelopeGapProcess N₀ L)
    (fun i t ω => realGaps (fun j => Y j t ω) i) β κ ρ p x
    hβ hκ hκ1 hρ hp hB hQ hR hQreg hRreg
  exact heq

/-- Exact lower half of Proposition 8.15: the supplied actual regular
lower-envelope systems converge compact-uniformly to the canonical gap
process. The monotone limit, equation, block density and moment argument
are all proved; only the three named Tsai assertions remain external. -/
theorem ae_lower_envelope_uniform_canonical_of_tsai
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hUnique : TsaiRegularGapUniquenessInput.{u})
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ} {density shift : ℕ → ℝ} {N₀ : ℕ} {L : ℕ → Particles Ω}
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hB : BrownianFamily P F B)
    (hx : RegularGaps κ ρ p (realGaps x))
    (hlim : ∀ i, Tendsto (fun N => (a N).padded i) atTop (𝓝 (x i : EReal)))
    (hd : ∀ N ≥ N₀, 0 < density N) (hdlim : Tendsto density atTop (𝓝 ρ))
    (hL : ∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p (shift N)
      (lowerEnvelopePositions a N) (L N))
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y) :
    ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
      (fun N t => realGaps (fun j => L N j t ω) i)
      (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  have hcmp := ae_lower_envelope_comparisons hComparison hβ hκ hκ1 hρ hp hB
    hlim hx.strictMono hd hL hY
  have heq := ae_lower_envelope_eq_canonical_of_tsai hComparison hDensity hUnique
    hβ hκ hκ1 hρ hp hB hx hlim hd hdlim hL hY
  filter_upwards [hcmp, ae_lower_envelope_limit_properties hL hcmp, heq,
    ae_all_iff.mpr (fun N => (hL (N+N₀) (by omega)).2), hY.2] with ω hc ht he hl hy
  intro i T
  apply lower_gap_envelope_uniform_of_pointwise N₀ (fun N => (hl N).2.1.2.1 i)
    (fun t => hc.1 i t) (hy.2.1.2.1 i) _ T
  intro t
  simpa only [he i t] using (ht i t).2.2.2.2

/-- Tsai's named regular existence constructs every actual lower system
from the unchanged deterministic approximation hypothesis. Their uniform
canonical convergence is then the checked theorem above. -/
theorem exists_lower_envelope_canonical_approximation
    (hExist : TsaiRegularDysonExistenceInput.{u})
    (hComparison : TsaiRegularGapComparisonInput.{u})
    (hDensity : TsaiGapDensityPropagationInput.{u})
    (hUnique : TsaiRegularGapUniquenessInput.{u})
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {a : ℕ → FiniteRow} {x : ℤ → ℝ}
    {β κ ρ p γ : ℝ}
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hB : BrownianFamily P F B) (hx : RegularGaps κ ρ p (realGaps x))
    (ha : RegularApproximation κ ρ p a x)
    (hY : RegularDysonSolution P F B β κ ρ p γ x Y) :
    ∃ (N₀ : ℕ) (density : ℕ → ℝ) (L : ℕ → Particles Ω),
      (∀ N, 0 < density N) ∧ Tendsto density atTop (𝓝 ρ) ∧
      (∀ N ≥ N₀, RegularDysonSolution P F B β κ (density N) p 0
        (lowerEnvelopePositions a N) (L N)) ∧
      ∀ᵐ ω ∂P, ∀ i T, TendstoUniformlyOn
        (fun N t => realGaps (fun j => L N j t ω) i)
        (fun t => realGaps (fun j => Y j t ω) i) atTop (Iic T) := by
  classical
  obtain ⟨C, N₀, density, hpos, hdlim, hdata⟩ := ha.lower_envelope_initial_data
  have hsol (N : ℕ) : ∃ LN : Particles Ω, N₀ ≤ N →
      RegularDysonSolution P F B β κ (density N) p 0 (lowerEnvelopePositions a N) LN := by
    by_cases hN : N₀ ≤ N
    · obtain ⟨LN, hLN⟩ := hExist P F B β κ (density N) p (lowerEnvelopePositions a N)
        hβ hκ hκ1 (hpos N) hp hB (hdata N hN).1
      exact ⟨LN, fun _ => hLN⟩
    · exact ⟨fun _ _ _ => 0, fun h => False.elim (hN h)⟩
  choose L hL using hsol
  refine ⟨N₀, density, L, hpos, hdlim, hL, ?_⟩
  exact ae_lower_envelope_uniform_canonical_of_tsai hComparison hDensity hUnique
    hβ hκ hκ1 hρ hp hB hx ha.1 (fun N _ => hpos N) hdlim hL hY

end
end InfiniteDyson
