module

public import InfiniteDyson.FiniteDysonRestart

/-! Agreement with an arbitrary source transition in the finite simple
Markov identity (Definition 6.8, Assiotis–Li arXiv:2609.26386v1).
The visited finite simple sector and the strict-start law used to test
agreement are derived from checked finite Dyson laws. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction Classical
namespace InfiniteDyson

/-- The full one-time configuration law is the actual Gaussian chamber
transition pushed through the unique ordered enumeration. -/
theorem FiniteDysonLaw.map_eval_eq_gaussian_configuration {n : ℕ} (y : StrictY n)
    {P : ConfigurationLaw} (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    {t : ℝ} (ht : 0 < t) :
    P.map (fun x => x t) = (gaussianDyson n t.toNNReal y).map strictChamberConfiguration := by
  let : IsProbabilityMeasure P := hP.1
  let : IsMarkovKernel (gaussianDyson n t.toNNReal) := isMarkovKernel_gaussianDyson n t.toNNReal
  let : IsProbabilityMeasure (P.map (fun x => x t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((gaussianDyson n t.toNNReal y).map strictChamberConfiguration) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_strictChamberConfiguration n).measurable.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map (measurable_pi_apply t).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    FiniteDysonLaw.integral_eval_eq_chamberTransition y hP ht φ,
    integral_map (continuous_strictChamberConfiguration n).measurable.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
  rfl

/-- At every positive deterministic time, the actual path law is carried
by the simple sector with the original cardinality, including cardinality zero. -/
theorem FiniteDysonLaw.ae_eval_mem_strict_configuration_sector {n : ℕ} (y : StrictY n)
    {P : ConfigurationLaw} (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂P, x t ∈ range (@strictChamberConfiguration n) := by
  have hsector := (measurableEmbedding_strictChamberConfiguration n).measurableSet_range
  have hm := (continuous_strictChamberConfiguration n).measurable
  have hae : ∀ᵐ η ∂(gaussianDyson n t.toNNReal y).map strictChamberConfiguration,
      η ∈ range (@strictChamberConfiguration n) :=
    (ae_map_iff hm.aemeasurable hsector).mpr (Eventually.of_forall (fun z => mem_range_self z))
  rw [← FiniteDysonLaw.map_eval_eq_gaussian_configuration y hP ht] at hae
  have hev : Measurable (fun x : ℝ → Configuration => x t) := measurable_pi_apply t
  exact (ae_map_iff hev.aemeasurable hsector).mp hae

theorem FiniteDysonLaw.ae_eval_simple_and_hasCardinality {n : ℕ} (y : StrictY n)
    {P : ConfigurationLaw} (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂P, (x t).Simple ∧ HasCardinality (x t) n := by
  filter_upwards [FiniteDysonLaw.ae_eval_mem_strict_configuration_sector y hP ht] with x hx
  obtain ⟨z, hz⟩ := hx
  rw [← hz]
  exact ⟨Configuration.simple_ofTuple_of_injective z.property.injective,
    Configuration.hasCardinality_ofTuple z.val⟩



theorem exists_finiteDysonLaw_of_strictChamber {n : ℕ} (y : StrictY n) :
    ∃ Q : ConfigurationLaw, FiniteDysonLaw (strictChamberConfiguration y) Q := by
  let : IsFiniteMeasure (strictChamberConfiguration y).mass := ⟨by
    rw [show (strictChamberConfiguration y).mass univ = (n : ℝ≥0∞) from
      Configuration.hasCardinality_ofTuple y.val]
    exact ENNReal.natCast_lt_top n⟩
  exact exists_finiteDysonLaw_of_finite_mass (strictChamberConfiguration y)

/-- Agreement with every finite-law scalar expectation identifies an
arbitrary transition on each strict finite state. -/
theorem transition_eq_chamber_of_finiteDysonLaw_agreement
    (transition : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ)
    (hagree : ∀ t : ℝ, 0 < t → ∀ (φ : Configuration →ᵇ ℝ) (η : Configuration)
      (Q : ConfigurationLaw), FiniteDysonLaw η Q →
        transition t φ η = ∫ x, φ (x t) ∂Q)
    {n : ℕ} (y : StrictY n) {t : ℝ} (ht : 0 < t) (φ : Configuration →ᵇ ℝ) :
    transition t φ (strictChamberConfiguration y) = finiteDysonChamberTransition t.toNNReal φ y := by
  obtain ⟨Q, hQ⟩ := exists_finiteDysonLaw_of_strictChamber y
  exact (hagree t ht φ _ Q hQ).trans
    (FiniteDysonLaw.integral_eval_eq_chamberTransition y hQ ht φ)

/-- Exact finite simple side of the source Markov passage: any transition
agreeing with actual finite Dyson scalar expectations can replace the Gaussian
transition in Definition 6.8. No repeated-start Markov assertion is used. -/
theorem FiniteDysonLaw.integral_configuration_grid_restart_of_transition_agreement
    {n : ℕ} (y : StrictY n) {P : ConfigurationLaw}
    (hP : FiniteDysonLaw (Configuration.ofTuple y.val) P)
    (transition : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ)
    (hagree : ∀ t : ℝ, 0 < t → ∀ (φ : Configuration →ᵇ ℝ) (η : Configuration)
      (Q : ConfigurationLaw), FiniteDysonLaw η Q →
        transition t φ η = ∫ x, φ (x t) ∂Q)
    (m : ℕ) (times : Fin (m+2) → ℝ) (ht : StrictMono times) (hpos : ∀ i, 0 < times i)
    (tests : Fin (m+2) → Configuration →ᵇ ℝ) :
    let last : Fin (m+2) := Fin.last (m+1)
    let prev : Fin (m+2) := (Fin.last m).castSucc
    (∫ x, ∏ i, tests i (x (times i)) ∂P) =
      ∫ x, (∏ i : Fin (m+1), tests i.castSucc (x (times i.castSucc))) *
        transition (times last-times prev) (tests last) (x (times prev)) ∂P := by
  let last : Fin (m+2) := Fin.last (m+1)
  let prev : Fin (m+2) := (Fin.last m).castSucc
  have hprevlast : prev < last := Fin.castSucc_lt_last _
  have hδ : 0 < times last-times prev := sub_pos.mpr (ht hprevlast)
  have hh := FiniteDysonLaw.integral_configuration_grid_restart y hP m times ht hpos tests
  apply hh.trans
  apply integral_congr_ae
  filter_upwards [FiniteDysonLaw.ae_eval_mem_strict_configuration_sector y hP (hpos prev)] with x hx
  obtain ⟨z, hz⟩ := hx
  congr 1
  rw [← hz, finiteDysonConfigurationTransition_of_chamber]
  exact (transition_eq_chamber_of_finiteDysonLaw_agreement transition hagree z hδ (tests last)).symm

end InfiniteDyson
