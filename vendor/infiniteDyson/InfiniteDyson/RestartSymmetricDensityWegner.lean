module

public import InfiniteDyson.RestartSymmetricDensityRegularity

/-! The last step of Lemma 5.13. The external Gaussian-perturbation input
is retained as an exact native-law expected interval-count bound; neither
that estimate nor a Dyson--matrix law identification is asserted here. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- Continuous densities are bounded pointwise by an interval mean bound. -/
theorem continuous_le_of_intervalIntegral_le {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {C : ℝ} (h : ∀ a c : ℝ, a < c → (∫ x in a..c, ρ x) ≤ C * (c-a)) :
    ∀ x, ρ x ≤ C := by
  intro x
  by_contra hx
  have hCx : C < ρ x := lt_of_not_ge hx
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hρ).mem_nhds hCx)
  have hlt (y : ℝ) (hy : y ∈ Icc (x-ε/2) (x+ε/2)) : C < ρ y := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show x-ε/2 < x+ε/2 by linarith) continuous_const.continuousOn hρ.continuousOn
    (fun y hy => (hlt y ⟨hy.1.le,hy.2⟩).le)
    ⟨x, ⟨by linarith,by linarith⟩, hCx⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith [h (x-ε/2) (x+ε/2) (by linarith)]

/-- An exact external expected-count estimate for the native determinantal
law gives the pointwise diagonal bound, including every deterministic point. -/
theorem Determinantal.diagonal_re_le_of_expected_interval_count
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (hD : Determinantal S P K) {t : ℝ} (ht : t ∈ S)
    (hc : Continuous (fun x => (K t x t x).re)) {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ a c : ℝ, a < c →
      (∫⁻ z, (z t).mass (Ioc a c) ∂P) ≤ ENNReal.ofReal (C*(c-a))) :
    ∀ x, (K t x t x).re ≤ C := by
  apply continuous_le_of_intervalIntegral_le hc
  intro a c hac
  rw [intervalIntegral.integral_of_le hac.le,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (hD.diagonal_re_nonneg_of_continuous ht hc))
      hc.aestronglyMeasurable.restrict]
  have he := hD.expected_mass_eq_first_intensity ht measurableSet_Ioc
    (show Bornology.IsBounded (Ioc a c) from isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)
  rw [← he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcount a c hac)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hac.le)))

end
end InfiniteDyson
