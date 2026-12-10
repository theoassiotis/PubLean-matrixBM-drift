module

public import InfiniteDyson.LowerEnvelopeDensityPropagation
public import InfiniteDyson.TheoremBAssembly

/-! Particle pathwise uniqueness from gap pathwise uniqueness, as in
Tsai, arXiv:1405.6692v3, Propositions 2.1–2.2, and Assiotis–Li,
arXiv:2609.26386v1, Proposition 8.9. -/

@[expose] public section

open MeasureTheory

namespace InfiniteDyson

universe u

/-- Regular gap uniqueness determines the relative particle positions. The
common Brownian driver and the anchor equation determine their spatial offset. -/
theorem tsaiRegularDysonUniquenessInput_of_gapUniqueness
    (hGapUnique : TsaiRegularGapUniquenessInput.{u}) :
    TsaiRegularDysonUniquenessInput.{u} := by
  intro Ω m P hP F B β κ ρ p x hβ hκ hκ₁ hρ hp hB _hx Y Z hY hZ
  have hδ : ρ / 2 ≤ ρ := by linarith
  have hRegular (X : Particles Ω) (hX : RegularDysonSolution P F B β κ ρ p 0 x X) :
      ∀ᵐ ω ∂P, RegularGapPath κ ρ p
        (fun t => gapPrimitive (realGaps (fun j => X j t ω))) :=
    hX.2.mono fun _ hω => by
      simpa only [RegularGapPath, realGaps_gapPrimitive] using hω.2.1
  have hGaps := hGapUnique P F B
    (fun i t ω => realGaps (fun j => Y j t ω) i)
    (fun i t ω => realGaps (fun j => Z j t ω) i) β κ ρ p x
    hβ hκ hκ₁ hρ hp hB
    (hY.lowerDensityGapSolution hB hκ hκ₁ hρ hδ)
    (hZ.lowerDensityGapSolution hB hκ hκ₁ hρ hδ)
    (hRegular Y hY) (hRegular Z hZ)
  filter_upwards [hGaps, hY.2, hZ.2] with ω hg hYω hZω
  have hCentered (i : ℤ) (t : Time) : Y i t ω - Y 0 t ω = Z i t ω - Z 0 t ω := by
    have hRows : realGaps (fun j => Y j t ω) = realGaps (fun j => Z j t ω) :=
      funext (fun j => hg j t)
    simpa only [gapPrimitive_realGaps] using congrArg (fun l => gapPrimitive l i) hRows
  have hTranslation (t : Time) :
      (fun j => Y j t ω) = fun j => Z j t ω + (Y 0 t ω - Z 0 t ω) := by
    funext j
    linarith only [hCentered j t]
  have hDrift (s : ℝ) :
      principalDrift (fun j => Y j s.toNNReal ω) 0 =
        principalDrift (fun j => Z j s.toNNReal ω) 0 := by
    rw [hTranslation s.toNNReal, principalDrift_add_const]
  have hAnchor (t : Time) : Y 0 t ω = Z 0 t ω := by
    rw [(hYω.2.2.2 0 t).2, (hZω.2.2.2 0 t).2]
    simp only [hDrift]
  intro i t
  linarith only [hCentered i t, hAnchor t]

end InfiniteDyson

end
