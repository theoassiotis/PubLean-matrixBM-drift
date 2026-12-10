module

public import InfiniteDyson.TsaiStationaryGapDensityShift

/-! Signed fixed-time stationary averages for the induction in Tsai,
arXiv:1405.6692v3, Lemma 5.3(i), and the limit passage in Lemma 5.4. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson

/-- A single stationary row has almost-sure spatial-average limits on
both sides. The two limits are allowed to differ, and no ergodicity is
assumed. The finite mean is required only at the origin. -/
theorem ae_exists_stationary_signed_gapAverage_limits
    {q : ℤ → TsaiBrownianSample → ℝ}
    (hq : ∀ i, Measurable (q i))
    (hpos : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, 0≤q i ω)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      q i (tsaiBrownianShift k ω) = q (i+k) ω)
    (hfin : (∫⁻ ω, ENNReal.ofReal (q 0 ω) ∂tsaiBrownianProduct) ≠ ∞) :
    ∀ᵐ ω ∂tsaiBrownianProduct, ∃ Lp Ln : ℝ≥0∞,
      Tendsto (fun k : ℕ => ENNReal.ofReal
        (gapAverage (fun i => q i ω) 1 (k:ℤ))) atTop (𝓝 Lp) ∧
      Tendsto (fun k : ℕ => ENNReal.ofReal
        (gapAverage (fun i => q i ω) 1 (-(k:ℤ)))) atTop (𝓝 Ln) := by
  let q' : ℤ → TsaiBrownianSample → ℝ≥0∞ := fun i ω => ENNReal.ofReal (q i ω)
  have hqm (i : ℤ) : Measurable (q' i) := (hq i).ennreal_ofReal
  have hc : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ k i,
      q' i (tsaiBrownianShift k ω) = q' (i+k) ω := by
    filter_upwards [ae_all_iff.mpr hcov] with ω hω
    intro k i
    exact congrArg ENNReal.ofReal (hω k i)
  have hnegfin : (∫⁻ ω, q' (-1) ω ∂tsaiBrownianProduct) ≠ ∞ := by
    have he : (∫⁻ ω, q' (-1) ω ∂tsaiBrownianProduct) =
        ∫⁻ ω, q' 0 ω ∂tsaiBrownianProduct := by
      calc
        _ = ∫⁻ ω, q' 0 (tsaiBrownianShift (-1) ω) ∂tsaiBrownianProduct := by
          apply lintegral_congr_ae
          filter_upwards [hc] with ω hω
          simpa only [zero_add] using (hω (-1) 0).symm
        _ = _ := (tsaiBrownianShift_measurePreserving (-1)).lintegral_comp (hqm 0)
    rwa [he]
  obtain ⟨Lp,_,hp,_⟩ := exists_nonnegativeOrbitAverage_limit
    (tsaiBrownianShift_measurePreserving 1) (hqm 0) hfin
  obtain ⟨Ln,_,hn,_⟩ := exists_nonnegativeOrbitAverage_limit
    (tsaiBrownianShift_measurePreserving (-1)) (hqm (-1)) hnegfin
  filter_upwards [hp,hn,hc,hpos] with ω hp hn hc hpos
  refine ⟨Lp ω,Ln ω,?_,?_⟩
  · simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_pos q' ω hc, q',
      tsaiStationaryGapAverage_ofReal hpos] using hp
  · simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_neg q' ω hc, q',
      tsaiStationaryGapAverage_ofReal hpos] using hn

end InfiniteDyson
