module

public import InfiniteDyson.RestartCriterionControl

/-! Assiotis–Li v1 Proposition 6.9 from explicit density and concentration
estimates on the actual closed truncations. All coupling and natural-state
inputs to the finite-grid Markov passage are constructed. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

theorem RestartClosedFamily.determinantal_laws
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (F : RestartClosedFamily ξ v) :
    ∀ j, Determinantal (Ioi 0) (F.laws (Xi.withInitial b v) j) (F.kernels j) := by
  intro j
  cases j with
  | none =>
      have hd := (hXi.withInitial b hv.1.1 v).1
      simpa only [RestartClosedFamily.laws, RestartClosedFamily.kernels, hv.times_eq_positive] using hd
  | some n => exact F.determinantal n

/-- The coupled-grid input of the checked restart assembly is a theorem
under original-law density and count estimates. -/
theorem RestartClosedFamily.restartCoupledGridInput
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (F : RestartClosedFamily ξ v)
    (hControl : ∀ t > 0, RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t) :
    RestartCoupledGridInput (Xi.withInitial b v) := by
  intro m times _htime hpos
  let prev : Fin (m + 2) := (Fin.last m).castSucc
  let P := F.laws (Xi.withInitial b v)
  let K := F.kernels
  have hD := F.determinantal_laws hXi hv
  obtain ⟨α, C, δ, ν, C₂, hα, hαδ, hδ, hC, hν, _hC₂, hdensity, hρpos, hρ, hbar, hcount⟩ :=
    hControl (times prev) (hpos prev)
  obtain ⟨ns, _hns, Ω, mΩ, μ, hμ, XN, X, hXN, hX, hconv⟩ :=
    exists_subsequence_restartLabelledGrid_coupling P K hD
      (F.marginalsConverge hXi hv) times hpos prev hα (hαδ.trans hδ) hC hρ
      (restartLawDensity K (times prev)) hdensity hρpos hδ hν hbar hcount
  letI : MeasurableSpace Ω := mΩ
  refine ⟨(fun n => F.initial (ns n)), (fun n => F.law (ns n)),
    (fun n => ⟨F.simple hSimple (ns n), F.finite (ns n)⟩),
    Ω, mΩ, μ, hμ, XN, X, hXN, hX, ?_⟩
  filter_upwards [hconv] with ω hω
  exact ⟨hω.1, 1, hω.2⟩

/-- Proposition 6.9 for any constructed actual closed-truncation family.
The only remaining hypotheses are the stated density and concentration
estimates, including their limiting counterparts. -/
theorem TheoremAConstruction.restartProperty_of_closedFamily_controls
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple) (F : RestartClosedFamily ξ v)
    (hControl : ∀ t > 0, RestartDensityCountControl (F.laws (Xi.withInitial b v)) F.kernels t) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ := by
  have hdom : ∀ t > 0, ∀ᵐ x ∂Xi.withInitial b v, NaturalConfiguration (x t) := by
    intro t ht
    exact (hControl t ht).ae_naturalConfiguration (F.determinantal_laws hXi hv) ht none
  exact hXi.restartProperty_withInitial_of_coupledGrids hv hdom
    (F.restartCoupledGridInput hXi hv hSimple hControl)

/-- Canonical representative form of the restart criterion. Its finite
laws are constructed from the original datum by literal closed spatial
restriction and the checked finite Dyson kernel theorem. No approximation,
coupling, encoding or parameter convergence is supplied by the caller. -/
theorem TheoremAConstruction.restartProperty_of_density_count_controls
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hSimple : ξ.Simple)
    (hControl : ∀ t > 0,
      RestartDensityCountControl ((restartClosedFamily hv).laws (Xi.withInitial b v))
        (restartClosedFamily hv).kernels t) :
    RestartProperty Xi.withInitial (Xi.withInitial b v) ξ :=
  hXi.restartProperty_of_closedFamily_controls hv hSimple (restartClosedFamily hv) hControl

end
end InfiniteDyson
