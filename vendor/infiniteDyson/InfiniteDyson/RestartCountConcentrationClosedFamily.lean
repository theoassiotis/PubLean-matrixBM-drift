module

public import InfiniteDyson.RestartCountConcentrationSimpleLaws
public import InfiniteDyson.RestartSymmetricDensityLimitCoupling
public import InfiniteDyson.RestartSymmetricDensitySpaced

/-! Original-law count events for the actual closed restrictions in
Assiotis–Li arXiv:2609.26386v1, §6.2, Lemmas 6.11–6.14. Finite coordinate
concentration, the count moments, the limiting Fatou passage and the
measurable-event construction are all checked. The remaining premise in
the general result is the source's uniform sublinear first-density bound. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace InfiniteDyson
noncomputable section

/-- Every original finite closed law and the actual limiting law satisfy
the count-good-event conclusion, at any exponent exceeding the density
exponent. No concentration, moment or coupling premise remains. -/
theorem RestartClosedFamily.count_configuration_events_of_density_bound
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    {α δ C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : α < δ) (hC : 0 < C)
    (hbound : ∀ j x, restartLawDensity F.kernels t j x ≤ C*(1+|x|^α)) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (restartLawDensity F.kernels t j) δ A L) ∧
        (((F.laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η := by
  let T : Time := ⟨t, ht.le⟩
  have hT : 0 < T := ht
  let P := F.laws (Xi.withInitial b v)
  have hD := F.determinantal_laws hXi hv
  letI (j : Option ℕ) : IsProbabilityMeasure (P j) := (hD j).1
  have hFinite (N : ℕ) : FiniteSimpleDysonLaw (F.initial N) (P (some N)) := by
    obtain ⟨n, hcard, hs, _⟩ := (F.finite N).2.2
    exact hs (F.simple hSimple N)
  have hc (j : Option ℕ) : Continuous (restartLawDensity F.kernels t j) := by
    cases j with
    | none => exact v.continuous_diagonal_re hv.1.1 (by rw [hv.times_eq_positive]; exact ht)
    | some n =>
      exact (F.parameter n).continuous_diagonal_re hv.1.1
        (by rw [(F.natural n).times_eq_positive]; exact ht)
  obtain ⟨ns, hns, Ω, mΩ, μ, hμ, Zn, Z, hLawN, hLaw, hvague, hno⟩ :=
    F.exists_oneTime_vague_coupling hXi hv ht
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := hμ
  exact simpleDyson_count_configuration_events_of_density_and_coupling_sharp μ P F.kernels
    F.initial hFinite hD hT ht ns Zn Z hLawN hLaw hvague hno hα hα1 hδ hC
    (fun j a c => (hc j).intervalIntegrable a c)
    (F.density_regular hXi hv ht).2 hbound
    (fun n _ s => (F.tendsto_oneSidedMean hv ht s n).comp hns.tendsto_atTop)

/-- Symmetry cancels the mean reciprocal tail, while the checked count
concentration supplies the other probabilistic premise of Proposition 6.9. -/
theorem RestartClosedFamily.densityCountControl_of_symmetric_density_bound
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (hSym : ξ.mass.map (fun x : ℝ => -x) = ξ.mass)
    (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    {α C δ : ℝ} (hα : 0 ≤ α) (hαδ : α < δ) (hδ : δ < 1) (hC : 0 < C)
    (hbound : ∀ j x, restartLawDensity F.kernels t j x ≤ C*(1+|x|^α)) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  exact F.densityCountControl_of_symmetric hXi hv hSimple hSym ht hα hαδ hδ hC hbound
    (F.count_configuration_events_of_density_bound hXi hv hSimple ht hα
      (hαδ.trans hδ).le hαδ hC hbound)

/-- The spaced symmetric class has its uniform density bound proved;
there are no remaining count or density hypotheses. -/
theorem RestartClosedFamily.densityCountControl_of_symmetric_spaced
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : SymmetricSpaced ξ) (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨C, hC, hbound⟩ := F.exists_spaced_density_bound hv hξ ht
  apply F.densityCountControl_of_symmetric_density_bound hXi hv hξ.1 hξ.2.1 ht
    (α := 0) (δ := 1/2) le_rfl (by norm_num) (by norm_num) hC
  intro j x
  simp only [Real.rpow_zero]
  nlinarith [hbound j x]

/-- Actual restart for every symmetric spaced simple configuration,
using the source density estimate and the checked finite-to-limit counts. -/
theorem TheoremAConstruction.restartProperty_of_symmetric_spaced
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : SymmetricSpaced ξ) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  apply hXi.restartProperty_of_density_count_controls hv hξ.1
  intro t ht
  exact (restartClosedFamily hv).densityCountControl_of_symmetric_spaced hXi hv hξ ht

end
end InfiniteDyson
