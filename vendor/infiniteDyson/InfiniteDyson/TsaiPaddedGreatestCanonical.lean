module

public import InfiniteDyson.TsaiCanonicalGapIterates
public import InfiniteDyson.TsaiPaddedLimitPositivityIterates

/-! Tsai Proposition 2.5 on the canonical Brownian product, with
constant positive initial gaps and shift covariance of the greatest solution. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

theorem exists_tsai_canonicalGreatestGapIterates (β γ : ℝ) (hβ : 1 ≤ β) (hγ : 0 < γ) :
    ∃ Z : ℕ → Particles TsaiBrownianSample,
      (∀ n i, StronglyAdapted CountableBrownianBasis.jointFiltration (Z n i)) ∧
      (∀ n, TsaiStationaryGapRow (Z n)) ∧
      (∀ᵐ ω ∂tsaiBrownianProduct,
        TsaiGapIterates β (fun _ => γ) (fun i t => ω (i+1) t - ω i t)
          (fun n i t => Z n i t ω) ∧
        (∀ n, UniformGapLowerDensity γ (fun t i => Z n i t ω)) ∧
        UniformGapLowerDensity γ (fun t i => ⨅ n, Z n i t ω)) ∧
      GreatestLowerDensityGapSolution tsaiBrownianProduct CountableBrownianBasis.jointFiltration
        CountableBrownianBasis.coordinate (fun i t ω => ⨅ n, Z n i t ω) β
        (gapPrimitive (fun _ => γ)) := by
  obtain ⟨Z,hZa,hS,hZ⟩ := exists_tsai_canonicalGapIterates β γ hβ hγ
  have hB : BrownianFamily tsaiBrownianProduct CountableBrownianBasis.jointFiltration
      CountableBrownianBasis.coordinate := scalarWienerLaw_countableBrownianFamily
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hAnti := hZ.mono fun _ hz i t => hz.1.antitone hβ0 hγ hz.2.1 i t
  have hData := hZ.mono fun _ hz => hz.1
  have hD := hZ.mono fun _ hz => hz.2.2
  have hLoc := ae_tsaiGapArrayLimit_compact_lower_of_iterates hB hβ hγ (fun _ => hγ)
    hData hAnti hD
  refine ⟨Z,hZa,hS,hZ,?_⟩
  apply greatestLowerDensityGapSolution_of_tsaiGapIterates hB hβ0 hγ
    (Q := Z) (fun n i => (hZa n i).adapted)
  filter_upwards [hData,hD,hLoc] with ω hq hd he
  exact ⟨by simpa only [realGaps_gapPrimitive, CountableBrownianBasis.coordinate] using hq,hd,he⟩

end
end InfiniteDyson
