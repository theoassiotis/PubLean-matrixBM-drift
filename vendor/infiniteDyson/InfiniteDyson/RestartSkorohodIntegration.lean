module

public import InfiniteDyson.RestartSkorohodIntegrationParameters

/-! Actual finite-grid coupling with convergent natural parameters,
Assiotis–Li v1 Lemma 6.17. Only density and concentration estimates,
in addition to the known finite-dimensional convergence, are supplied. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- The finite-grid Skorohod and natural-parameter steps on one common
subsequence, with exact original grid laws. -/
theorem exists_subsequence_restartGrid_coupling
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j))
    (hweak : MarginalsConverge atTop S (fun n => P (some n)) (P none))
    (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ S) (t : J)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ Y : ℕ → (J → Configuration) × unitInterval → (J → Configuration),
        (∀ n, Measurable (Y n)) ∧
        (∀ n, HasLaw (Y n) (marginals J (P (some (ns n))))
          ((marginals J (P none)).prod volume)) ∧
        HasLaw Prod.fst (marginals J (P none))
          ((marginals J (P none)).prod (volume : Measure unitInterval)) ∧
        ∀ᵐ z ∂(marginals J (P none)).prod (volume : Measure unitInterval),
          Tendsto (fun n => Y n z) atTop (𝓝 z.1) ∧
          ∃ (v : ExtendedInitial 1) (u : ℕ → ExtendedInitial 1),
            NaturalData (z.1 t) v ∧ (∀ n, NaturalData (Y n z t) (u n)) ∧
            ExtendedInitial.Converges u v := by
  letI : IsProbabilityMeasure (P none) := (h none).1
  letI (n : ℕ) : IsProbabilityMeasure (P (some n)) := (h (some n)).1
  obtain ⟨a, ha, Y, hYm, hY, hX, hvague⟩ :=
    hweak.exists_subsequence_coupled_grid (fun j : J => (j : ℝ)) (fun j => hJ j.property)
  let μ := (marginals J (P none)).prod (volume : Measure unitInterval)
  letI : IsProbabilityMeasure (marginals J (P none)) := isProbabilityMeasure_marginals J (P none)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((marginals J (P none)).prod (volume : Measure unitInterval)))
  let Z : Option ℕ → (J → Configuration) × unitInterval → J → Configuration :=
    fun j => match j with | none => Prod.fst | some n => Y n
  let sel : Option ℕ → Option ℕ := Option.map a
  have hZ : ∀ j, HasLaw (Z j) (marginals J (P (sel j))) μ := by
    intro j
    cases j with
    | none => exact hX
    | some n => exact hY n
  have hcount' : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density (sel j)) δ A L) ∧
        ((P (sel j)).map (fun x => x t)).real Eᶜ ≤ η := by
    intro η hη
    obtain ⟨A, hA, hE⟩ := hcount η hη
    exact ⟨A, hA, hE.mono fun L hL j => hL (sel j)⟩
  obtain ⟨b, hb, v, hparams⟩ := exists_subsequence_grid_natural_parameters_of_vague μ
    (fun j => P (sel j)) (fun j => K (sel j)) (fun j => h (sel j)) J hJ t
    hα hα1 hC (fun j => hρ (sel j)) Z hZ (fun j => density (sel j))
    (fun j => hdensity (sel j)) (fun j => hpos (sel j)) hδ hν
    (fun j => hbar (sel j)) hcount' hvague
  refine ⟨a ∘ b, ha.comp hb, (fun n => Y (b n)), (fun n => hYm (b n)),
    (fun n => hY (b n)), hX, ?_⟩
  filter_upwards [hparams] with z hz
  exact ⟨hz.1, v none z, (fun n => v (some (b n)) z),
    hz.2.1 none, (fun n => hz.2.1 (some (b n))), hz.2.2⟩

end
end InfiniteDyson
