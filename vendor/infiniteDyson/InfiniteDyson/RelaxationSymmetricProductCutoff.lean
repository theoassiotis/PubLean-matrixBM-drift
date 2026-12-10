module

public import InfiniteDyson.RestartNaturalTruncations
public import InfiniteDyson.FiniteCanonicalEmbedding
public import InfiniteDyson.CanonicalContinuity

/-! The canonical quotient is independent of the natural cutoff. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace InfiniteDyson

/-- Any two natural encodings of the same configuration have the same
canonical quotient off the real zero set. The cutoff may differ. -/
theorem NaturalData.canonical_ratio_eq {ξ : Configuration} {b c : ℝ}
    {v : ExtendedInitial b} {w : ExtendedInitial c}
    (hv : NaturalData ξ v) (hw : NaturalData ξ w) {z : ℂ} (hz : z.im ≠ 0) (u : ℂ) :
    v.canonical u / v.canonical z = w.canonical u / w.canonical z := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max b c)
  let N (n : ℕ) := n + k
  have hN : Tendsto N atTop atTop := tendsto_add_atTop_nat k
  have hbN (n : ℕ) : b < (N n : ℝ) :=
    ((le_max_left b c).trans_lt hk).trans_le (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
  have hcN (n : ℕ) : c < (N n : ℝ) :=
    ((le_max_right b c).trans_lt hk).trans_le (by dsimp [N]; exact_mod_cast Nat.le_add_left k n)
  obtain ⟨vN, hvN, hvlim⟩ := hv.exists_closedTruncations_natural_and_converge hN hbN
  obtain ⟨wN, hwN, hwlim⟩ := hw.exists_closedTruncations_natural_and_converge hN hcN
  let ζ (n : ℕ) := ξ.restrict (Icc (-(N n : ℝ)) (N n : ℝ)) measurableSet_Icc
  have hfin (n : ℕ) : IsFiniteMeasure (ζ n).mass := by
    let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
    refine ⟨?_⟩
    change (ξ.mass.restrict (Icc (-(N n : ℝ)) (N n : ℝ))) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isCompact_Icc.measure_lt_top
  have heq (n : ℕ) : (vN n).canonical u / (vN n).canonical z =
      (wN n).canonical u / (wN n).canonical z := by
    obtain ⟨s, hs, hratio⟩ := (vN n).exists_finite_root_multiset_canonical_ratio_of_naturalData
      (ζ n) (hvN n) (hfin n)
    rw [hratio, (wN n).canonical_ratio_eq_root_multiset_of_naturalData
      (ζ n) (hwN n) (hfin n) s hs]
  have hvU := (canonical_continuity hv.1.1 hvlim).tendstoLocallyUniformlyOn.tendsto_at (mem_univ u)
  have hvZ := (canonical_continuity hv.1.1 hvlim).tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  have hwU := (canonical_continuity hw.1.1 hwlim).tendstoLocallyUniformlyOn.tendsto_at (mem_univ u)
  have hwZ := (canonical_continuity hw.1.1 hwlim).tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  exact tendsto_nhds_unique (hvU.div hvZ (v.canonical_ne_zero_of_im_ne_zero hz))
    ((hwU.div hwZ (w.canonical_ne_zero_of_im_ne_zero hz)).congr fun n => (heq n).symm)

end InfiniteDyson
