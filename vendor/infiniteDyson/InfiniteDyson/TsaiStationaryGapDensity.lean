module

public import InfiniteDyson.TsaiStationaryGapDensityShift

/-! Fixed-time density for the nonnegative limit of the constant-start
stationary iterates, Tsai, arXiv:1405.6692v3, Lemma 5.4, page 22. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson

/-- The actual real-valued, signed-block conclusion. The limit need not be
strictly positive, continuous, or adapted for this fixed-time passage. -/
theorem ae_tsaiFixedGapLowerDensity_of_stationary_antitone_limit
    {q : ℕ → ℤ → TsaiBrownianSample → ℝ} {z : ℤ → TsaiBrownianSample → ℝ}
    (hq : ∀ n i, Measurable (q n i))
    (hpos : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n i, 0 ≤ q n i ω)
    (hanti : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i, Antitone (fun n => q n i ω))
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ n i,
      q n i (tsaiBrownianShift k ω) = q n (i+k) ω)
    (hfin : (∫⁻ ω, ENNReal.ofReal (q 0 0 ω) ∂tsaiBrownianProduct) ≠ ∞)
    (hlim : ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      Tendsto (fun n => q n i ω) atTop (𝓝 (z i ω)))
    {γ : ℝ} (hden : ∀ n, ∀ᵐ ω ∂tsaiBrownianProduct,
      TsaiFixedGapLowerDensity γ (fun i => q n i ω)) :
    ∀ᵐ ω ∂tsaiBrownianProduct, TsaiFixedGapLowerDensity γ (fun i => z i ω) := by
  have hp := ae_tsaiStationaryGapAverage_iInf_lower_density
    (q := fun n i ω => ENNReal.ofReal (q n i ω))
    (fun n i => (hq n i).ennreal_ofReal)
    (hanti.mono fun ω hω i n m hnm => ENNReal.ofReal_le_ofReal (hω i hnm))
    (fun k => (hcov k).mono fun ω hω n i => congrArg ENNReal.ofReal (hω n i)) hfin
    (c := ENNReal.ofReal γ) (fun n => by
      filter_upwards [hpos,hden n] with ω hω hd
      exact (tsaiFixedGapLowerDensity_iff_signed_liminf (hω n)).mp hd)
  filter_upwards [hp,hpos,hanti,hlim] with ω hp hpos ha hl
  have hz (i : ℤ) : 0 ≤ z i ω :=
    ge_of_tendsto (hl i) (Eventually.of_forall (fun n => hpos n i))
  have he (i : ℤ) : (⨅ n, ENNReal.ofReal (q n i ω)) = ENNReal.ofReal (z i ω) := by
    exact tendsto_nhds_unique (tendsto_atTop_iInf
      (fun n m hnm => ENNReal.ofReal_le_ofReal (ha i hnm))) (ENNReal.tendsto_ofReal (hl i))
  simp_rw [he] at hp
  exact (tsaiFixedGapLowerDensity_iff_signed_liminf hz).mpr hp

end InfiniteDyson
