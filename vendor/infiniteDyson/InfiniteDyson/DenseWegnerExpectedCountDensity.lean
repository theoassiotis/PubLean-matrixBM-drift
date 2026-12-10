module

public import InfiniteDyson.DenseWegnerExpectedCountDyson
public import InfiniteDyson.RestartSymmetricDensityWegner

/-! Native-law density consequences of the checked scalar passage.
The finite complex-GUE spectral hit estimate remains an explicit input;
no matrix-to-Dyson identification is encoded by these interfaces. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson
noncomputable section

/-- The final shrinking-interval step of Assiotis–Li Lemma 5.13, using
the actual finite simple Dyson law and its explicit native hit estimate. -/
theorem FiniteSimpleDysonLaw.diagonal_re_le_of_interval_hit_bound
    {ξ : Configuration} {P : ConfigurationLaw} (hFinite : FiniteSimpleDysonLaw ξ P)
    {S : Set ℝ} {K : CorrelationKernel} (hD : Determinantal S P K)
    (T : Time) (ht : (T:ℝ) ∈ S)
    (hc : Continuous (fun x => (K T x T x).re)) {C : ℝ} (hC : 0 ≤ C)
    (hhit : ∀ a b : ℝ, a < b → P {η | (η (T:ℝ)).mass (Ioc a b) ≠ 0} ≤
      ENNReal.ofReal (C*(b-a))) :
    ∀ x, (K T x T x).re ≤ C := by
  exact hD.diagonal_re_le_of_expected_interval_count ht hc hC
    (fun a b hab => hFinite.expected_Ioc_count_le_of_interval_hit_bound T hC hhit hab.le)

/-- Closed hit intervals, as stated in APSSS (4.3), suffice for the same
pointwise density consequence; endpoints need no separate regularity input. -/
theorem FiniteSimpleDysonLaw.diagonal_re_le_of_closed_interval_hit_bound
    {ξ : Configuration} {P : ConfigurationLaw} (hFinite : FiniteSimpleDysonLaw ξ P)
    {S : Set ℝ} {K : CorrelationKernel} (hD : Determinantal S P K)
    (T : Time) (ht : (T:ℝ) ∈ S)
    (hc : Continuous (fun x => (K T x T x).re)) {C : ℝ} (hC : 0 ≤ C)
    (hhit : ∀ a b : ℝ, a < b → P {η | (η (T:ℝ)).mass (Icc a b) ≠ 0} ≤
      ENNReal.ofReal (C*(b-a))) :
    ∀ x, (K T x T x).re ≤ C := by
  exact hD.diagonal_re_le_of_expected_interval_count ht hc hC
    (fun a b hab => hFinite.expected_Ioc_count_le_of_closed_interval_hit_bound T hC hhit hab.le)

/-- Original closed finite laws: their expected-count condition follows
from their own hit-event condition, retaining the square-root-rank scale. -/
theorem RestartClosedFamily.expected_Ioc_counts_of_hit_bounds
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b}
    (hSimple : ξ.Simple) (F : RestartClosedFamily ξ v) {t C : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hhit : ∀ n a c, a < c → F.law n {z | (z t).mass (Ioc a c) ≠ 0} ≤
      ENNReal.ofReal ((C*Real.sqrt (m n))*(c-a))) :
    ∀ n a c, a < c → (∫⁻ z, (z t).mass (Ioc a c) ∂F.law n) ≤
      ENNReal.ofReal ((C*Real.sqrt (m n))*(c-a)) := by
  intro n a c hac
  obtain ⟨k, _, hs, _⟩ := (F.finite n).2.2
  exact (hs (F.simple hSimple n)).expected_Ioc_count_le_of_interval_hit_bound
    (⟨t, ht.le⟩ : Time) (mul_nonneg hC (Real.sqrt_nonneg _)) (hhit n) hac.le

end
end InfiniteDyson
