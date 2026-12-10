module

public import InfiniteDyson.TsaiPaddedGreatestCanonical
public import InfiniteDyson.TsaiPaddedGapTransport
public import InfiniteDyson.TsaiRegularGapAssembly
public import InfiniteDyson.TsaiStationaryCompactAnchors

/-! Tsai Proposition 2.5 for any initial row with a positive floor,
on the originally supplied countable Brownian space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace InfiniteDyson

noncomputable section

universe u


/-- A greatest positive-floor solution carries the compact tail anchors
of its stationary constant-start reference. The reference is used
pathwise under a measure-preserving pullback. -/
theorem exists_tsaiBoundedBelowGreatestGap_with_anchors
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ : 0 < γ) {x : ℤ → ℝ}
    (hx : ∀ i, γ ≤ realGaps x i) :
    ∃ E : Particles Ω, GreatestLowerDensityGapSolution P F B E β x ∧
      ∀ᵐ ω ∂P, ∀ T, TsaiCompactTailAnchors (fun t i => E i t ω) T := by
  obtain ⟨Z,_,hZS,hZ,hZG⟩ := exists_tsai_canonicalGreatestGapIterates β γ hβ hγ
  obtain ⟨Q,hQa,hQ,U,hU,hDom⟩ := exists_adapted_tsaiGapIterates_of_canonical_reference_dominates hB hβ hγ
    (realGaps x) hx Z hZ
  let R : Particles TsaiBrownianSample := fun i t ω => ⨅ n, Z n i t ω
  let E : Particles Ω := fun i t ω => ⨅ n, Q n i t ω
  obtain ⟨_,_,hR⟩ := hZG.1
  have hRm (i : ℤ) (t : Time) : Measurable (R i t) :=
    (hR.1 i t).mono (CountableBrownianBasis.jointFiltration.le t) le_rfl
  have hRP : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, Continuous (fun t => R i t ω) ∧
      ∀ t, 0 < R i t ω := hR.2.mono fun _ h i => ⟨h.1 i,h.2.1 i⟩
  have hA := ae_tsaiCompactTailAnchors hRm (tsaiStationaryGapRow_iInf Z hZS) hRP
  have hData := hQ.mono fun _ h => h.1
  have hAnti := hQ.mono fun _ h => h.2.2.1
  have hD := hQ.mono fun _ h => h.2.2.2.1
  have hLoc := ae_tsaiGapArrayLimit_compact_lower_of_iterates hB hβ hγ
    (fun j => hγ.trans_le (hx j)) hData hAnti hD
  refine ⟨E,?_,?_⟩
  · apply greatestLowerDensityGapSolution_of_tsaiGapIterates hB (zero_le_one.trans hβ) hγ
      (Q := Q) (fun n i => (hQa n i).adapted)
    filter_upwards [hData,hD,hLoc] with ω hq hd he
    exact ⟨hq,hd,he⟩
  · filter_upwards [hU.quasiMeasurePreserving.ae hA,hU.quasiMeasurePreserving.ae hRP,hDom]
      with ω ha hc hd
    intro T
    exact (ha T).mono le_rfl (fun i => (hc i).1) fun t _ i => hd t i

theorem tsaiBoundedBelowGreatestGapInput : TsaiBoundedBelowGreatestGapInput.{u} := by
  intro Ω m P hP F B β γ x hβ hγ hB hx
  obtain ⟨E,hE,_⟩ := exists_tsaiBoundedBelowGreatestGap_with_anchors hB hβ hγ hx
  exact ⟨E,hE⟩

/-- Any greatest solution with the same positive-floor initial data
inherits the anchors by its defining comparison property. -/
theorem GreatestLowerDensityGapSolution.ae_tsaiCompactTailAnchors
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B E : Particles Ω} (hB : BrownianFamily P F B)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ : 0 < γ) {x : ℤ → ℝ}
    (hx : ∀ i, γ ≤ realGaps x i) (hE : GreatestLowerDensityGapSolution P F B E β x) :
    ∀ᵐ ω ∂P, ∀ T, TsaiCompactTailAnchors (fun t i => E i t ω) T := by
  obtain ⟨R,hR,hA⟩ := exists_tsaiBoundedBelowGreatestGap_with_anchors hB hβ hγ hx
  obtain ⟨ρ,hρ,hR⟩ := hR.1
  have hDom := hE.2 ρ hρ x R (fun _ => le_rfl) hR
  filter_upwards [hA,hR.2,hDom] with ω ha hc hd
  intro T
  exact (ha T).mono le_rfl hc.1 fun t _ i => hd i t

end
end InfiniteDyson
