module

public import InfiniteDyson.TsaiStationaryGapDensityAverages
public import InfiniteDyson.TsaiBrownianShift

/-! The two-sided canonical Brownian-shift realization of the stationary
fixed-time density passage in Tsai, arXiv:1405.6692v3, Lemma 5.4. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped BigOperators ENNReal Topology
namespace InfiniteDyson

theorem tsaiBrownianShift_iterate (k : ℤ) (n : ℕ) (ω : TsaiBrownianSample) :
    (tsaiBrownianShift k)^[n] ω = tsaiBrownianShift ((n:ℤ)*k) ω := by
  induction n with
  | zero => funext i; simp [tsaiBrownianShift]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    dsimp [tsaiBrownianShift]
    congr 1
    ring

theorem nonnegativeOrbitAverage_tsaiBrownianShift_pos
    (q : ℤ → TsaiBrownianSample → ℝ≥0∞) (ω : TsaiBrownianSample)
    (hq : ∀ k i, q i (tsaiBrownianShift k ω) = q (i+k) ω) (j : ℕ) :
    nonnegativeOrbitAverage (tsaiBrownianShift 1) (q 0) j ω =
      tsaiStationaryGapAverage (fun i => q i ω) (j:ℤ) := by
  rw [tsaiStationaryGapAverage_natCast]
  unfold nonnegativeOrbitAverage birkhoffSum
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [tsaiBrownianShift_iterate]
  simpa only [mul_one, zero_add] using hq (k:ℤ) 0

theorem nonnegativeOrbitAverage_tsaiBrownianShift_neg
    (q : ℤ → TsaiBrownianSample → ℝ≥0∞) (ω : TsaiBrownianSample)
    (hq : ∀ k i, q i (tsaiBrownianShift k ω) = q (i+k) ω) (j : ℕ) :
    nonnegativeOrbitAverage (tsaiBrownianShift (-1)) (q (-1)) j ω =
      tsaiStationaryGapAverage (fun i => q i ω) (-(j:ℤ)) := by
  rw [tsaiStationaryGapAverage_neg_natCast]
  unfold nonnegativeOrbitAverage birkhoffSum
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [tsaiBrownianShift_iterate]
  rw [show (k:ℤ)*(-1) = -(k:ℤ) by ring, hq]
  congr 1
  ring

/-- Two-sided fixed-time density passes to the nonnegative pointwise
infimum of canonical stationary iterates. Only the zeroth gap's finite
mean is supplied; the negative-side mean follows from stationarity. -/
theorem ae_tsaiStationaryGapAverage_iInf_lower_density
    {q : ℕ → ℤ → TsaiBrownianSample → ℝ≥0∞}
    (hq : ∀ n i, Measurable (q n i))
    (hanti : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, Antitone (fun n => q n i ω))
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n i,
      q n i (tsaiBrownianShift k ω) = q n (i+k) ω)
    (hfin : (∫⁻ ω, q 0 0 ω ∂tsaiBrownianProduct) ≠ ∞)
    {c : ℝ≥0∞}
    (hden : ∀ n, ∀ᵐ ω ∂tsaiBrownianProduct,
      (c ≤ liminf (fun j : ℕ => tsaiStationaryGapAverage (fun i => q n i ω) (j:ℤ)) atTop) ∧
      (c ≤ liminf (fun j : ℕ => tsaiStationaryGapAverage (fun i => q n i ω) (-(j:ℤ))) atTop)) :
    ∀ᵐ ω ∂tsaiBrownianProduct,
      (c ≤ liminf (fun j : ℕ => tsaiStationaryGapAverage (fun i => ⨅ n, q n i ω) (j:ℤ)) atTop) ∧
      (c ≤ liminf (fun j : ℕ => tsaiStationaryGapAverage (fun i => ⨅ n, q n i ω) (-(j:ℤ))) atTop) := by
  have hc : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ k n i,
      q n i (tsaiBrownianShift k ω) = q n (i+k) ω := ae_all_iff.mpr hcov
  have hfinNeg : (∫⁻ ω, q 0 (-1) ω ∂tsaiBrownianProduct) ≠ ∞ := by
    have he : (∫⁻ ω, q 0 (-1) ω ∂tsaiBrownianProduct) =
        ∫⁻ ω, q 0 0 ω ∂tsaiBrownianProduct := by
      calc
        _ = ∫⁻ ω, q 0 0 (tsaiBrownianShift (-1) ω) ∂tsaiBrownianProduct := by
          apply lintegral_congr_ae
          filter_upwards [hcov (-1)] with ω hω
          simpa only [zero_add] using (hω 0 0).symm
        _ = _ := (tsaiBrownianShift_measurePreserving (-1)).lintegral_comp (hq 0 0)
    rwa [he]
  have hp := ae_stationary_antitone_orbit_lower_density
    (tsaiBrownianShift_measurePreserving 1) (fun n => hq n 0)
    (hanti.mono fun ω hω => hω 0) hfin (c := c) (fun n => by
      filter_upwards [hc, hden n] with ω hω hd
      simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_pos (q n) ω
        (fun k i => hω k n i)] using hd.1)
  have hn := ae_stationary_antitone_orbit_lower_density
    (tsaiBrownianShift_measurePreserving (-1)) (fun n => hq n (-1))
    (hanti.mono fun ω hω => hω (-1)) hfinNeg (c := c) (fun n => by
      filter_upwards [hc, hden n] with ω hω hd
      simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_neg (q n) ω
        (fun k i => hω k n i)] using hd.2)
  filter_upwards [hp, hn, hc] with ω hp hn hc
  have hci (k i : ℤ) : (⨅ n, q n i (tsaiBrownianShift k ω)) = ⨅ n, q n (i+k) ω := by
    simp_rw [hc k]
  constructor
  · simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_pos (fun i ω => ⨅ n, q n i ω) ω hci] using hp
  · simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_neg (fun i ω => ⨅ n, q n i ω) ω hci] using hn

end InfiniteDyson
