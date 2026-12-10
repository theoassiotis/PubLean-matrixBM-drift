module

public import InfiniteDyson.RestartSkorohodIntegration

/-! Labelled-grid form of the checked restart coupling. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

private theorem grid_copy_reindex_hasLaw
    {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] {μ : Measure Ω}
    {J : Finset ℝ} {Z : Ω → J → Configuration} {P : ConfigurationLaw}
    (hZ : HasLaw Z (marginals J P) μ) (e : T → J) :
    HasLaw (fun ω i => Z ω (e i)) (P.map (fun x i => x (e i))) μ := by
  have hm : Measurable (fun z : J → Configuration => fun i => z (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hR : HasLaw (fun z : J → Configuration => fun i => z (e i))
      (P.map (fun x i => x (e i))) (marginals J P) := by
    refine ⟨hm.aemeasurable, ?_⟩
    rw [marginals, Measure.map_map hm
      (measurable_pi_iff.mpr fun j : J =>
        (measurable_pi_apply (j : ℝ) : Measurable (fun x : ℝ → Configuration => x j)))]
    rfl
  exact hR.fun_comp hZ

/-- The exact coupling shape used by restart assembly on a chronological
labelled grid. Natural membership and parameter convergence are constructed;
only the original law estimates are hypotheses. -/
theorem exists_subsequence_restartLabelledGrid_coupling
    {T : Type} [Fintype T] {S : Set ℝ}
    (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j))
    (hweak : MarginalsConverge atTop S (fun n => P (some n)) (P none))
    (times : T → ℝ) (htimes : ∀ i, times i ∈ S) (prev : T)
    {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C)
    (hρ : ∀ j x, (K j (times prev) x (times prev) x).re ≤ C * (1 + |x| ^ α))
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x (times prev))).real Eᶜ ≤ η) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := mΩ
        ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
          ∃ (XN : ℕ → Ω → T → Configuration) (X : Ω → T → Configuration),
            (∀ n, HasLaw (XN n) ((P (some (ns n))).map (fun x i => x (times i))) μ) ∧
            HasLaw X ((P none).map (fun x i => x (times i))) μ ∧
            (∀ᵐ ω ∂μ, Tendsto (fun n => XN n ω) atTop (𝓝 (X ω)) ∧
              ∃ (v : ExtendedInitial 1) (u : ℕ → ExtendedInitial 1),
                NaturalData (X ω prev) v ∧ (∀ n, NaturalData (XN n ω prev) (u n)) ∧
                ExtendedInitial.Converges u v) := by
  classical
  let J : Finset ℝ := Finset.univ.image times
  let e (i : T) : J := ⟨times i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hJS : (↑J : Set ℝ) ⊆ S := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact htimes i
  obtain ⟨ns, hns, Y, _, hY, hX, hconv⟩ := exists_subsequence_restartGrid_coupling
    P K h hweak J hJS (e prev) hα hα1 hC hρ density hdensity hpos hδ hν hbar hcount
  let μ := (marginals J (P none)).prod (volume : Measure unitInterval)
  letI : IsProbabilityMeasure (P none) := (h none).1
  letI : IsProbabilityMeasure (marginals J (P none)) := isProbabilityMeasure_marginals J (P none)
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    ((marginals J (P none)).prod (volume : Measure unitInterval)))
  let R : (J → Configuration) → T → Configuration := fun z i => z (e i)
  have hR : Continuous R := continuous_pi fun i => continuous_apply (e i)
  refine ⟨ns, hns, (J → Configuration) × unitInterval, inferInstance, μ, hμ,
    (fun n ω => R (Y n ω)), (fun ω => R ω.1),
    (fun n => grid_copy_reindex_hasLaw (hY n) e), grid_copy_reindex_hasLaw hX e, ?_⟩
  filter_upwards [hconv] with ω hω
  refine ⟨?_, hω.2⟩
  exact hR.continuousAt.tendsto.comp hω.1

end
end InfiniteDyson
