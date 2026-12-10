module

public import InfiniteDyson.RestartSkorohodIntegrationLaws
public import InfiniteDyson.RestartNaturalMembership

/-! Parameter recovery from actual finite-grid copies. Padding is used
only to apply the checked one-time law estimates. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- Finite-grid law equality suffices for the parameter step in Lemma 6.17.
The natural encodings are still supplied in this intermediate adapter. -/
theorem exists_subsequence_grid_parameters_of_vague
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j))
    (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ S) (t : J)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → J → Configuration)
    (hZ : ∀ j, HasLaw (Z j) (marginals J (P j)) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω) atTop (𝓝 (Z none ω)))
    (v : Option ℕ → Ω → ExtendedInitial b)
    (hNat : ∀ j, ∀ᵐ ω ∂μ, NaturalData (Z j ω t) (v j ω)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n => Z (some (ns n)) ω) atTop (𝓝 (Z none ω)) ∧
      ExtendedInitial.Converges (fun n => v (some (ns n)) ω) (v none ω) := by
  let Q := fun j => restartGridPathLaw J (P j)
  let W := fun j ω => padConfiguration J (Z j ω)
  have hQ : ∀ j, Determinantal (↑J : Set ℝ) (Q j) (K j) :=
    fun j => (h j).restartGridPathLaw J hJ
  have hW : ∀ j, HasLaw (W j) (Q j) μ := fun j => (hZ j).restartGridPathLaw
  have he (j : Option ℕ) (ω : Ω) : W j ω t = Z j ω t := by
    simp only [W, padConfiguration, dite_eq_left t.property]
  have hcounts := restartGrid_count_control_of_hasLaw μ P Z hZ t density δ hcount
  have hv : ∀ᵐ ω ∂μ, Tendsto (fun n => W (some n) ω t) atTop (𝓝 (W none ω t)) := by
    filter_upwards [hvague] with ω hω
    simpa only [he, Function.comp_def] using (continuous_apply t).continuousAt.tendsto.comp hω
  obtain ⟨ns, hns, hparams⟩ := exists_subsequence_coupled_parameters_of_vague
    μ Q K hQ t.property hα hα1 hC hb hρ W hW density hdensity hpos hδ hν hbar
    (by simpa only [he] using hcounts) hv v (by simpa only [he] using hNat)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hvague, hparams] with ω hv hp
  exact ⟨hv.comp hns.tendsto_atTop, hp⟩

/-- Fixed-cutoff natural parameters are constructed from density and
count control; no natural-encoding premise remains in this grid adapter. -/
theorem exists_subsequence_grid_natural_parameters_of_vague
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j))
    (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ S) (t : J)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → J → Configuration)
    (hZ : ∀ j, HasLaw (Z j) (marginals J (P j)) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω) atTop (𝓝 (Z none ω))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ v : Option ℕ → Ω → ExtendedInitial 1, ∀ᵐ ω ∂μ,
        Tendsto (fun n => Z (some (ns n)) ω) atTop (𝓝 (Z none ω)) ∧
        (∀ j, NaturalData (Z j ω t) (v j ω)) ∧
        ExtendedInitial.Converges (fun n => v (some (ns n)) ω) (v none ω) := by
  let Q := fun j => restartGridPathLaw J (P j)
  let W := fun j ω => padConfiguration J (Z j ω)
  have hQ : ∀ j, Determinantal (↑J : Set ℝ) (Q j) (K j) :=
    fun j => (h j).restartGridPathLaw J hJ
  have hW : ∀ j, HasLaw (W j) (Q j) μ := fun j => (hZ j).restartGridPathLaw
  have he (j : Option ℕ) (ω : Ω) : W j ω t = Z j ω t := by
    simp only [W, padConfiguration, dite_eq_left t.property]
  have hcounts := restartGrid_count_control_of_hasLaw μ P Z hZ t density δ hcount
  obtain ⟨v, hv⟩ := exists_ae_naturalParameters_one_of_count_events μ Q K hQ t.property
    hα hα1 hC hρ W hW density hdensity hpos hδ
    (fun j L hL => (hbar j L hL).imp fun q hq => hq.1)
    (by simpa only [he] using hcounts)
  have hNat : ∀ᵐ ω ∂μ, ∀ j, NaturalData (Z j ω t) (v j ω) := by
    simpa only [he] using hv
  obtain ⟨ns, hns, hconv⟩ := exists_subsequence_grid_parameters_of_vague μ P K h J hJ t
    hα hα1 hC zero_lt_one hρ Z hZ density hdensity hpos hδ hν hbar hcount hvague v
    (ae_all_iff.mp hNat)
  refine ⟨ns, hns, v, ?_⟩
  filter_upwards [hNat, hconv] with ω hn hc
  exact ⟨hc.1, hn, hc.2⟩

end
end InfiniteDyson
