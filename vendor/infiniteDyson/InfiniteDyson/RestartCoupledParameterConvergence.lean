module

public import InfiniteDyson.RestartOrderedRankRecovery
public import InfiniteDyson.TheoremA

/-! Joint Skorokhod-input assembly in Assiotis–Li v1 Lemma 6.17.
A vague coupling, original density assumptions, concentration/count-event
control, and actual natural encodings remain explicit. Lemma 6.16 and
all compact-truncation continuity are proved in the imported modules. -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
namespace InfiniteDyson
noncomputable section

/-- Genuine parameter convergence on one common almost-sure subsequence
of the supplied vague coupling. No scalar, root-array, or compact-cap
convergence assumptions are left in this wrapper. -/
theorem exists_subsequence_coupled_parameters_of_vague
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ j, HasLaw (Z j) (P j) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω t) atTop (𝓝 (Z none ω t)))
    (v : Option ℕ → Ω → ExtendedInitial b)
    (hNat : ∀ j, ∀ᵐ ω ∂μ, NaturalData (Z j ω t) (v j ω)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      ExtendedInitial.Converges (fun n => v (some (ns n)) ω) (v none ω) := by
  obtain ⟨ns, hns, hstat⟩ := exists_subsequence_coupled_reciprocal_square_of_vague
    μ P K h ht hα hα1 hC hb hρ Z hZ density hdensity hpos hδ hν hbar hcount hvague
  have hNatAll : ∀ᵐ ω ∂μ, ∀ j, NaturalData (Z j ω t) (v j ω) := ae_all_iff.mpr hNat
  have hz : ∀ᵐ ω ∂μ, (Z none ω t).mass {0} = 0 := by
    have hm : MeasurableSet {x : ℝ → Configuration | (x t).mass {0} = 0} :=
      measurableSet_eq_fun ((measurable_configuration_mass_apply (measurableSet_singleton 0)).comp
        (measurable_pi_apply t)) measurable_const
    exact ((hZ none).ae_iff (measurableSet_setOfPred.mp hm)).mpr ((h none).ae_no_fixed_atom ht 0)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hstat, hNatAll, hz] with ω hs hn hz
  exact NaturalData.converges_of_vague_and_statistics
    (fun n => hn (some (ns n))) (hn none) hs.1 hz hs.2.2.1 hs.2.2.2



theorem MarginalsConverge.tendsto_restart_transition_test
    {PN : ℕ → ConfigurationLaw} {P : ConfigurationLaw} {S : Set ℝ} {t : ℝ}
    (h : MarginalsConverge atTop S PN P) (ht : t ∈ S) (φ : Configuration →ᵇ ℝ) :
    Tendsto (fun N => ∫ x, φ (x t) ∂PN N) atTop (𝓝 (∫ x, φ (x t) ∂P)) := by
  let J : Finset ℝ := {t}
  let j : J := ⟨t, Finset.mem_singleton_self t⟩
  let f : (J → Configuration) →ᵇ ℝ := φ.compContinuous ⟨fun x => x j, continuous_apply _⟩
  have hMap : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  have he (Q : ConfigurationLaw) : (∫ y, f y ∂marginals J Q) = ∫ x, φ (x t) ∂Q := by
    unfold marginals
    rw [integral_map hMap.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  simpa only [he] using h J (by simpa [J, Set.singleton_subset_iff] using ht) f

/-- Theorem A(i) gives precisely the transition-factor convergence in
Lemma 6.17 after recovery of the natural parameters. -/
theorem TheoremAConstruction.tendsto_transition_test_of_natural_parameters
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {b : ℝ} {u : ℕ → ExtendedInitial b} {v : ExtendedInitial b}
    {ξ : Configuration} (hv : NaturalData ξ v) (hu : ExtendedInitial.Converges u v)
    {τ : ℝ} (hτ : 0 < τ) (φ : Configuration →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, φ (x τ) ∂Xi b (u n)) atTop
      (𝓝 (∫ x, φ (x τ) ∂Xi b v)) := by
  have ht : τ ∈ v.times := by
    exact ⟨hτ, by rw [hv.2.2.1.2.2]; simp⟩
  exact ((hXi b hv.1.1 v).2.2.2 u hu).2.tendsto_restart_transition_test ht φ

/-- The same full event supports transition-factor convergence for every
positive increment and every bounded continuous configuration test. No
measurability of a selected parameter encoding is needed for this
pointwise consequence. -/
theorem ae_transition_tests_of_ae_natural_parameter_convergence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {b : ℝ} (u : ℕ → Ω → ExtendedInitial b) (v : Ω → ExtendedInitial b)
    (ξ : Ω → Configuration) (hNat : ∀ᵐ ω ∂μ, NaturalData (ξ ω) (v ω))
    (hconv : ∀ᵐ ω ∂μ, ExtendedInitial.Converges (fun n => u n ω) (v ω)) :
    ∀ᵐ ω ∂μ, ∀ τ : ℝ, 0 < τ → ∀ φ : Configuration →ᵇ ℝ,
      Tendsto (fun n => ∫ x, φ (x τ) ∂Xi b (u n ω)) atTop
        (𝓝 (∫ x, φ (x τ) ∂Xi b (v ω))) := by
  filter_upwards [hNat, hconv] with ω hn hc
  exact fun τ hτ φ => hXi.tendsto_transition_test_of_natural_parameters hn hc hτ φ


/-- The joint common-subsequence conclusion needed in the transition part
of Lemma 6.17. Theorem A(i), the supplied vague coupling, density inputs,
concentration/count-event input, and natural encodings are explicit. -/
theorem exists_subsequence_coupled_parameters_and_transition_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi)
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ j, HasLaw (Z j) (P j) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω t) atTop (𝓝 (Z none ω t)))
    (v : Option ℕ → Ω → ExtendedInitial b)
    (hNat : ∀ j, ∀ᵐ ω ∂μ, NaturalData (Z j ω t) (v j ω)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      ExtendedInitial.Converges (fun n => v (some (ns n)) ω) (v none ω) ∧
      ∀ τ : ℝ, 0 < τ → ∀ φ : Configuration →ᵇ ℝ,
        Tendsto (fun n => ∫ x, φ (x τ) ∂Xi b (v (some (ns n)) ω)) atTop
          (𝓝 (∫ x, φ (x τ) ∂Xi b (v none ω))) := by
  obtain ⟨ns, hns, hparams⟩ := exists_subsequence_coupled_parameters_of_vague
    μ P K h ht hα hα1 hC hb hρ Z hZ density hdensity hpos hδ hν hbar hcount hvague v hNat
  have htests := ae_transition_tests_of_ae_natural_parameter_convergence μ hXi
    (fun n ω => v (some (ns n)) ω) (v none) (fun ω => Z none ω t) (hNat none) hparams
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hparams, htests] with ω hp ht
  exact ⟨hp, ht⟩

end
end InfiniteDyson
