module

public import InfiniteDyson.TsaiStationaryExterior

/-! Stationary transport of the controlled endpoint error in Tsai (5.9).
The moving endpoint has the same error distribution as a fixed endpoint
with the signed interval reversed. -/

@[expose] public section

open Set Filter MeasureTheory LaguerreGeneral.Internal
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- A moving integer shift of an error that vanishes at the origin still
vanishes in probability on the canonical Brownian space. -/
theorem tendstoInMeasure_tsai_shifted_error
    (f : ℕ → TsaiBrownianSample → ℝ) (k : ℕ → ℤ) (hm : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂tsaiBrownianProduct, Tendsto (fun n => f n ω) atTop (𝓝 0)) :
    TendstoInMeasure tsaiBrownianProduct (fun n ω => f n (tsaiBrownianShift (k n) ω))
      atTop (0 : TsaiBrownianSample → ℝ) := by
  have ht := tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) h
  rw [tendstoInMeasure_iff_dist] at ht ⊢
  intro ε hε
  apply (ht ε hε).congr'
  refine Eventually.of_forall fun n => ?_
  let S : Set TsaiBrownianSample := {ω | ε ≤ dist (f n ω) 0}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const ((hm n).dist measurable_const)
  exact ((tsaiBrownianShift_measurePreserving (k n)).measure_preimage hS.nullMeasurableSet).symm

/-- On a common subsequence, the actual exterior costs at both endpoints
of the signed interval tend to zero almost surely. -/
theorem exists_tsaiStationaryExteriorCosts_subsequence
    (Z : Particles TsaiBrownianSample) (hZa : ∀ i, StronglyAdapted CountableBrownianBasis.jointFiltration (Z i))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hZ : ∀ᵐ ω ∂tsaiBrownianProduct, UniformGapLowerDensity ρ (fun t j => Z j t ω) ∧
      (∀ t j, 0 < Z j t ω) ∧ (∀ j, Continuous (fun t => Z j t ω)))
    (T : Time)
    (hUp : ∀ᵐ ω ∂tsaiBrownianProduct, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (fun j => Z j t ω) 1 m ≤ M)
    (k : ℕ → ℤ) (hk : Tendsto (fun n => (k n).natAbs) atTop atTop) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ ω ∂tsaiBrownianProduct,
      Tendsto (fun n => tsaiOriginExteriorCost Z (k (u n)) T ω) atTop (𝓝 0) ∧
      Tendsto (fun n => tsaiOriginExteriorCost Z (-k (u n)) T (tsaiBrownianShift (k (u n)) ω))
        atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (tsaiOriginExteriorCost Z (-k n) T) :=
    ((tsaiOriginExteriorCost_stronglyAdapted hZa (-k n) T).mono
      (CountableBrownianBasis.jointFiltration.le T)).measurable
  have hneg : ∀ᵐ ω ∂tsaiBrownianProduct,
      Tendsto (fun n => tsaiOriginExteriorCost Z (-k n) T ω) atTop (𝓝 0) := by
    filter_upwards [hZ,hUp] with ω h ⟨M,hM,hU⟩
    exact tendsto_tsaiOriginExteriorCost_zero ω hρ h.1 h.2.1 h.2.2 T M hM hU _
      (by simpa only [Int.natAbs_neg] using hk)
  have hpos : ∀ᵐ ω ∂tsaiBrownianProduct,
      Tendsto (fun n => tsaiOriginExteriorCost Z (k n) T ω) atTop (𝓝 0) := by
    filter_upwards [hZ,hUp] with ω h ⟨M,hM,hU⟩
    exact tendsto_tsaiOriginExteriorCost_zero ω hρ h.1 h.2.1 h.2.2 T M hM hU _ hk
  obtain ⟨u,hu,hLim⟩ := (tendstoInMeasure_tsai_shifted_error _ k hm hneg).exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  filter_upwards [hpos,hLim] with ω hp hn
  exact ⟨hp.comp (hu.tendsto_atTop), hn⟩

end
end InfiniteDyson
