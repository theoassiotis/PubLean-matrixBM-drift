module

public import InfiniteDyson.TsaiStationaryCompactAnchorsDensity
public import InfiniteDyson.TsaiStationaryCompactAnchorsObservable
public import InfiniteDyson.TsaiPaddedLimitPositivityDensity
public import InfiniteDyson.TsaiVanishingPaddingDensityStep

/-! Stationary positive continuous gaps supply the compact-infimum tail
anchors in Tsai, arXiv:1405.6692v3, Proposition 6.3. The anchor density may
depend on the path and compact horizon; no ergodicity or deterministic
uniform positive density is assumed. -/
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace InfiniteDyson

/-- The actual compact infima have a strictly positive eventual spatial
mean on both tails, on one event for this compact horizon. -/
theorem ae_stationary_compactInf_gapAverage_lower
    {Z : Particles TsaiBrownianSample} (hZm : ∀ i t, Measurable (Z i t))
    (hZs : TsaiStationaryGapRow Z)
    (hZcp : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Z i t ω) ∧ ∀ t, 0 < Z i t ω) (T : Time) :
    ∀ᵐ ω ∂tsaiBrownianProduct, ∃ ρ : ℝ, 0 < ρ ∧
      ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
        ρ ≤ gapAverage (fun i => gapPrefixInf (fun t => Z i t ω) 0 T) 1 m := by
  have hq := ae_stationary_positive_bounded_gapAverage_lower
    (fun i => measurable_tsaiCompactGapObservable Z hZm T i)
    (fun _ _ => min_le_left _ _)
    (hZcp.mono fun ω hω i => tsaiCompactGapObservable_pos Z T i ω (hω i).1 (hω i).2)
    (hZs.compactGapObservable T)
  filter_upwards [hq,hZcp] with ω hd hc
  obtain ⟨ρ,hρ,M,hM⟩ := hd
  refine ⟨ρ,hρ,M,fun m hm hm0 => (hM m hm hm0).trans ?_⟩
  apply gapAverage_one_mono
  intro i
  rw [tsaiCompactGapObservable_eq Z T i ω (hc i).1]
  exact min_le_right _ _

/-- Exact directed-anchor packet for a fixed compact horizon. -/
theorem ae_tsaiCompactTailAnchors_fixed
    {Z : Particles TsaiBrownianSample} (hZm : ∀ i t, Measurable (Z i t))
    (hZs : TsaiStationaryGapRow Z)
    (hZcp : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Z i t ω) ∧ ∀ t, 0 < Z i t ω) (T : Time) :
    ∀ᵐ ω ∂tsaiBrownianProduct, TsaiCompactTailAnchors (fun t i => Z i t ω) T := by
  filter_upwards [ae_stationary_compactInf_gapAverage_lower hZm hZs hZcp T] with ω hω
  obtain ⟨ρ,hρ,M,hM⟩ := hω
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro a b
  obtain ⟨L,hLa,hL⟩ := exists_tsai_left_anchor_of_eventual_gapAverage
    (fun i => gapPrefixInf (fun t => Z i t ω) 0 T) (by linarith : ρ/2 < ρ) ⟨M,hM⟩ a
  obtain ⟨R,hbR,hR⟩ := exists_tsai_right_anchor_of_eventual_gapAverage
    (fun i => gapPrefixInf (fun t => Z i t ω) 0 T) (by linarith : ρ/2 < ρ) ⟨M,hM⟩ b
  exact ⟨L,hLa,R,hbR,fun i hi => hL i hi.le,fun i hi => hR i hi.le⟩

/-- A longer compact infimum supplies anchors for every shorter horizon. -/
theorem TsaiCompactTailAnchors.of_le_horizon {Y : Time → ℤ → ℝ}
    (hc : ∀ i, Continuous (fun t => Y t i)) {T N : Time} (hTN : T ≤ N)
    (hA : TsaiCompactTailAnchors Y N) : TsaiCompactTailAnchors Y T := by
  obtain ⟨c,hcpos,hcA⟩ := hA
  have hInf (i : ℤ) : gapPrefixInf (fun t => Y t i) 0 N ≤ gapPrefixInf (fun t => Y t i) 0 T := by
    apply le_csInf ((nonempty_Icc.mpr (show (0 : Time) ≤ T from zero_le)).image (fun t => Y t i))
    rintro z ⟨t,ht,rfl⟩
    exact gapPrefixInf_le (hc i) ⟨ht.1,ht.2.trans hTN⟩
  have hmass (a b : ℤ) : intervalGapMass (fun i => gapPrefixInf (fun t => Y t i) 0 N) a b ≤
      intervalGapMass (fun i => gapPrefixInf (fun t => Y t i) 0 T) a b :=
    Finset.sum_le_sum (fun i _ => hInf i)
  refine ⟨c,hcpos,?_⟩
  intro a b
  obtain ⟨L,hLa,R,hbR,hL,hR⟩ := hcA a b
  exact ⟨L,hLa,R,hbR,fun i hi => (hL i hi).trans (hmass i L),
    fun i hi => (hR i hi).trans (hmass R i)⟩

/-- One probability-one event supplies the exact source anchors for every
compact horizon. Countably many integer horizons suffice. -/
theorem ae_tsaiCompactTailAnchors
    {Z : Particles TsaiBrownianSample} (hZm : ∀ i t, Measurable (Z i t))
    (hZs : TsaiStationaryGapRow Z)
    (hZcp : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Z i t ω) ∧ ∀ t, 0 < Z i t ω) :
    ∀ᵐ ω ∂tsaiBrownianProduct, ∀ T, TsaiCompactTailAnchors (fun t i => Z i t ω) T := by
  filter_upwards [hZcp,ae_all_iff.mpr (fun n : ℕ =>
    ae_tsaiCompactTailAnchors_fixed hZm hZs hZcp (n : Time))] with ω hc hA
  intro T
  obtain ⟨n,hn⟩ := exists_nat_ge (T : ℝ)
  have ht : T ≤ (n : Time) := by exact_mod_cast hn
  exact (hA n).of_le_horizon (fun i => (hc i).1) ht

/-- Countably many stationary padded rows share one event for all rows and
all compact horizons. -/
theorem ae_tsaiCompactTailAnchors_rows
    {Z : ℕ → Particles TsaiBrownianSample} (hZm : ∀ n i t, Measurable (Z n i t))
    (hZs : ∀ n, TsaiStationaryGapRow (Z n))
    (hZcp : ∀ n, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Continuous (fun t => Z n i t ω) ∧ ∀ t, 0 < Z n i t ω) :
    ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n T,
      TsaiCompactTailAnchors (fun t i => Z n i t ω) T :=
  ae_all_iff.mpr (fun n => ae_tsaiCompactTailAnchors (hZm n) (hZs n) (hZcp n))

end InfiniteDyson
