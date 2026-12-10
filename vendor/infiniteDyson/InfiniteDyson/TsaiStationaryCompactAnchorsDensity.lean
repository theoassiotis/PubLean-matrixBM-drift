module

public import InfiniteDyson.TsaiStationaryCompactAnchorsCore
public import InfiniteDyson.TsaiStationaryGapDensityShift

/-! A strictly positive bounded stationary row has a random strictly
positive eventual lower mean simultaneously on its two spatial tails. -/
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson

theorem ae_stationary_positive_bounded_gapAverage_lower
    {q : ℤ → TsaiBrownianSample → ℝ} (hq : ∀ i, Measurable (q i))
    (hbound : ∀ i ω, q i ω ≤ 1)
    (hpos : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, 0 < q i ω)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      q i (tsaiBrownianShift k ω) = q (i+k) ω) :
    ∀ᵐ ω ∂tsaiBrownianProduct, ∃ ρ : ℝ, 0 < ρ ∧
      ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 → ρ ≤ gapAverage (fun i => q i ω) 1 m := by
  let g : ℤ → TsaiBrownianSample → ℝ≥0∞ := fun i ω => ENNReal.ofReal (q i ω)
  have hgm (i : ℤ) : Measurable (g i) := (hq i).ennreal_ofReal
  have hgb (i : ℤ) (ω) : g i ω ≤ 1 := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hbound i ω)
  obtain ⟨Lp,hLpm,hLp⟩ := exists_positive_nonnegativeOrbitAverage_limit
    (tsaiBrownianShift_measurePreserving 1) (hgm 0) (hgb 0)
    (hpos.mono fun ω hω => ENNReal.ofReal_pos.mpr (hω 0))
  obtain ⟨Ln,hLnm,hLn⟩ := exists_positive_nonnegativeOrbitAverage_limit
    (tsaiBrownianShift_measurePreserving (-1)) (hgm (-1)) (hgb (-1))
    (hpos.mono fun ω hω => ENNReal.ofReal_pos.mpr (hω (-1)))
  have hc : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ k i,
      g i (tsaiBrownianShift k ω) = g (i+k) ω := by
    filter_upwards [ae_all_iff.mpr hcov] with ω hω
    intro k i
    exact congrArg ENNReal.ofReal (hω k i)
  filter_upwards [hLp,hLn,hpos,hc] with ω hp hn hpos hc
  have hpfin : Lp ω ≠ ∞ := ne_top_of_le_ne_top (by simp) hp.2.2
  have hnfin : Ln ω ≠ ∞ := ne_top_of_le_ne_top (by simp) hn.2.2
  have hp0 : 0 < (Lp ω).toReal := ENNReal.toReal_pos hp.2.1.ne' hpfin
  have hn0 : 0 < (Ln ω).toReal := ENNReal.toReal_pos hn.2.1.ne' hnfin
  let ρ := min (Lp ω).toReal (Ln ω).toReal / 2
  have hρ : 0 < ρ := half_pos (lt_min hp0 hn0)
  have hρp : ρ < (Lp ω).toReal := by dsimp [ρ]; linarith [min_le_left (Lp ω).toReal (Ln ω).toReal]
  have hρn : ρ < (Ln ω).toReal := by dsimp [ρ]; linarith [min_le_right (Lp ω).toReal (Ln ω).toReal]
  have havg (m : ℤ) : 0 ≤ gapAverage (fun i => q i ω) 1 m := by
    simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one]
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hpos i).le) (Nat.cast_nonneg _)
  have hp' : Tendsto (fun n : ℕ => gapAverage (fun i => q i ω) 1 (n:ℤ)) atTop (𝓝 (Lp ω).toReal) := by
    have hh := (ENNReal.tendsto_toReal hpfin).comp hp.1
    simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_pos g ω hc, g,
      tsaiStationaryGapAverage_ofReal (fun i => (hpos i).le),
      Function.comp_def, ENNReal.toReal_ofReal (havg _)] using hh
  have hn' : Tendsto (fun n : ℕ => gapAverage (fun i => q i ω) 1 (-(n:ℤ))) atTop (𝓝 (Ln ω).toReal) := by
    have hh := (ENNReal.tendsto_toReal hnfin).comp hn.1
    simpa only [nonnegativeOrbitAverage_tsaiBrownianShift_neg g ω hc, g,
      tsaiStationaryGapAverage_ofReal (fun i => (hpos i).le),
      Function.comp_def, ENNReal.toReal_ofReal (havg _)] using hh
  obtain ⟨Mp,hMp⟩ := eventually_atTop.mp ((tendsto_order.mp hp').1 ρ hρp)
  obtain ⟨Mn,hMn⟩ := eventually_atTop.mp ((tendsto_order.mp hn').1 ρ hρn)
  refine ⟨ρ,hρ,max Mp Mn,?_⟩
  intro m hm hm0
  rcases le_or_gt 0 m with hmpos | hmneg
  · have he : ((m.natAbs : ℕ) : ℤ) = m := by omega
    simpa only [he] using (hMp m.natAbs ((le_max_left _ _).trans hm)).le
  · have he : -((m.natAbs : ℕ) : ℤ) = m := by omega
    simpa only [he] using (hMn m.natAbs ((le_max_right _ _).trans hm)).le

end InfiniteDyson
