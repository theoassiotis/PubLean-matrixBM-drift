module

public import InfiniteDyson.RestartSymmetricDensity
public import InfiniteDyson.RestartSpacedNaturalDensity

/-! Uniformly spaced symmetric actual closed laws satisfy every density
and mean-tail premise of the restart criterion. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

theorem RestartClosedFamily.exists_spaced_density_bound
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : SymmetricSpaced ξ) (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ j x, restartLawDensity F.kernels t j x ≤ C := by
  obtain ⟨d, hd, hsep⟩ := hξ.2.2
  obtain ⟨C, hC, hbound⟩ := exists_natural_spaced_onePoint_bound_real hd ht
  refine ⟨C, hC, ?_⟩
  intro j
  cases j with
  | none => exact hbound b v ξ hv hξ.1 hsep
  | some n =>
      apply hbound b (F.parameter n) (F.initial n) (F.natural n) (F.simple hξ.1 n)
      intro a c ha hc hac
      apply hsep a c ?_ ?_ hac
      · exact ha.trans_le (Measure.restrict_apply_le _ _)
      · exact hc.trans_le (Measure.restrict_apply_le _ _)

/-- In the uniformly spaced symmetric class the source density and
reciprocal-density-tail conditions are proved. Concentration events are
the sole remaining analytic input. -/
theorem RestartClosedFamily.densityCountControl_of_symmetric_spaced_count_events
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : SymmetricSpaced ξ) (F : RestartClosedFamily ξ v) {t : ℝ} (ht : 0 < t)
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ (restartLawDensity F.kernels t j) (1/2) A L) ∧
        (((F.laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t := by
  obtain ⟨C, hC, hbound⟩ := F.exists_spaced_density_bound hv hξ ht
  apply F.densityCountControl_of_symmetric hXi hv hξ.1 hξ.2.1 ht
    (α := 0) (δ := 1/2) le_rfl (by norm_num) (by norm_num) hC ?_ hcount
  intro j x
  simp only [Real.rpow_zero]
  nlinarith [hbound j x]

theorem TheoremAConstruction.restartProperty_of_symmetric_spaced_count_events
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : SymmetricSpaced ξ)
    (hcount : ∀ t > 0, ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ζ ∈ E, RestartCountDiscrepancies ζ
          (restartLawDensity (restartClosedFamily hv).kernels t j) (1/2) A L) ∧
        ((((restartClosedFamily hv).laws (Xi.withInitial b v)) j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  apply hXi.restartProperty_of_density_count_controls hv hξ.1
  intro t ht
  exact (restartClosedFamily hv).densityCountControl_of_symmetric_spaced_count_events
    hXi hv hξ ht (hcount t ht)

end
end InfiniteDyson
