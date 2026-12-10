module

public import InfiniteDyson.RestartCriterionClosedFamily

/-! Explicit density and concentration hypotheses of the restart criterion.
The reference densities are the actual diagonal correlation densities. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

def restartLawDensity {ι : Type*} (K : ι → CorrelationKernel) (t : ℝ) (j : ι) (x : ℝ) : ℝ :=
  (K j t x t x).re

/-- Source (6.2), (6.3), and the measurable count-event consequence of
Lemma 6.11, all on the original laws and their actual centered densities.
This contains no coupling, natural parameter, or limiting Markov premise. -/
def RestartDensityCountControl {ι : Type*} (P : ι → ConfigurationLaw)
    (K : ι → CorrelationKernel) (t : ℝ) : Prop :=
  ∃ α C δ ν C₂ : ℝ,
    0 ≤ α ∧ α < δ ∧ δ < 1 ∧ 0 < C ∧ 0 < ν ∧ 0 < C₂ ∧
    (∀ j, LocallyIntegrable (restartLawDensity K t j) volume) ∧
    (∀ j x, 0 ≤ restartLawDensity K t j x) ∧
    (∀ j x, restartLawDensity K t j x ≤ C * (1 + |x| ^ α)) ∧
    (∀ j L, 1 ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (restartLawDensity K t j) L) atTop (𝓝 q) ∧
        |q| ≤ C₂ * L ^ (-ν)) ∧
    (∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (restartLawDensity K t j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η)

/-- Original one-time good events also control the possibly nonmeasurable
bad-discrepancy event in the original path law. -/
theorem restart_count_control_native
    {ι : Type*} (P : ι → ConfigurationLaw) [∀ j, IsFiniteMeasure (P j)] (t : ℝ)
    (density : ι → ℝ → ℝ) (δ : ℝ)
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, (P j).real {x | ¬RestartCountDiscrepancies (x t) (density j) δ A L} ≤ η := by
  intro η hη
  obtain ⟨A, hA, hE⟩ := hcount η hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hE] with L hL
  intro j
  obtain ⟨E, hm, hgood, hbad⟩ := hL j
  have hEval : HasLaw (fun x : ℝ → Configuration => x t) ((P j).map (fun x => x t)) (P j) :=
    hasLaw_map (measurable_pi_apply t).aemeasurable
  apply (measureReal_mono (μ := P j) (show
    {x | ¬RestartCountDiscrepancies (x t) (density j) δ A L} ⊆
      {x | x t ∈ Eᶜ} from fun x hx hxE => hx (hgood _ hxE))).trans
  exact (hEval.measureReal_eq (p := fun ξ => ξ ∈ Eᶜ) hm.compl).le.trans hbad

/-- The natural-state conclusion of Proposition 6.4 follows from exactly
these original-law density and concentration estimates. -/
theorem RestartDensityCountControl.ae_naturalConfiguration
    {ι : Type*} {P : ι → ConfigurationLaw} {K : ι → CorrelationKernel} {S : Set ℝ}
    (hD : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    (h : RestartDensityCountControl P K t) (j : ι) :
    ∀ᵐ x ∂P j, NaturalConfiguration (x t) := by
  letI (j : ι) : IsProbabilityMeasure (P j) := (hD j).1
  obtain ⟨α, C, δ, ν, C₂, hα, hαδ, hδ, hC, _hν, _hC₂, hdensity, hpos, hρ, hbar, hcount⟩ := h
  have hc := restart_count_control_native P t (restartLawDensity K t) δ hcount
  apply (hD j).ae_naturalConfiguration_of_count_events ht hα (hαδ.trans hδ) hC
    (hρ j) (hdensity j) (hpos j) hδ
    (fun L hL => (hbar j L hL).imp fun q hq => hq.1)
  intro η hη
  obtain ⟨A, hA, hE⟩ := hc η hη
  exact ⟨A, hA, hE.mono fun L hL => hL j⟩

end
end InfiniteDyson
