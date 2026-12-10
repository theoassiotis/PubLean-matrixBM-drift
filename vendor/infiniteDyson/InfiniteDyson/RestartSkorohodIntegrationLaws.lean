module

public import InfiniteDyson.RestartSkorohodGrid
public import InfiniteDyson.RestartCoupledParameterConvergence
public import InfiniteDyson.DeterminantalLimitAssembly
public import InfiniteDyson.FactorialExpectedMeasure
public import InfiniteDyson.FiniteGridFactorialAssembly

/-! Finite-grid padding and law-level concentration adapters for the
Skorohod argument in Assiotis–Li v1 Lemma 6.17. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- A finite-grid law padded outside its observed times. -/
def restartGridPathLaw (J : Finset ℝ) (P : ConfigurationLaw) : ConfigurationLaw :=
  (marginals J P).map (padConfiguration J)

theorem Determinantal.restartGridPathLaw {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (J : Finset ℝ)
    (hJ : (↑J : Set ℝ) ⊆ S) :
    Determinantal (↑J : Set ℝ) (restartGridPathLaw J P) K := by
  classical
  let F : (ℝ → Configuration) → (ℝ → Configuration) :=
    fun x => padConfiguration J (fun j => x j)
  have hm : Measurable F := (measurable_padConfiguration J).comp (Finset.measurable_restrict J)
  have hmap : InfiniteDyson.restartGridPathLaw J P = P.map F := by
    rw [InfiniteDyson.restartGridPathLaw, marginals, Measure.map_map (measurable_padConfiguration J)
      (Finset.measurable_restrict J)]
    rfl
  rw [hmap]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h.1,
    fun s hs t ht => h.2.1 s (hJ hs) t (hJ ht), ?_⟩
  intro I hI n
  have hD := h.2.2 I (hI.trans hJ) n
  refine ⟨hD.1, fun A hA => ⟨(measurable_factorialCount I n hA).aemeasurable, ?_⟩⟩
  rw [lintegral_map (measurable_factorialCount I n hA) hm]
  have he (x : ℝ → Configuration) : factorialCount I (F x) n A = factorialCount I x n A := by
    apply factorialCount_congr_observations I
    intro t
    dsimp only [F, padConfiguration]
    split_ifs with ht
    · rfl
    · exact (ht (hI t.property)).elim
  exact (lintegral_congr he).trans (hD.2 A hA).2

theorem _root_.ProbabilityTheory.HasLaw.restartGridPathLaw
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Finset ℝ} {Z : Ω → J → Configuration} {P : ConfigurationLaw}
    (h : HasLaw Z (marginals J P) μ) :
    HasLaw (fun ω => padConfiguration J (Z ω)) (restartGridPathLaw J P) μ := by
  refine ⟨(measurable_padConfiguration J).comp_aemeasurable h.aemeasurable, ?_⟩
  rw [InfiniteDyson.restartGridPathLaw, ← h.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_padConfiguration J).aemeasurable h.aemeasurable]
  rfl

/-- One coordinate of a grid copy has the original one-time law. -/
theorem _root_.ProbabilityTheory.HasLaw.restartGridCoordinate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Finset ℝ} {Z : Ω → J → Configuration} {P : ConfigurationLaw}
    (h : HasLaw Z (marginals J P) μ) (t : J) :
    HasLaw (fun ω => Z ω t) (P.map (fun x => x t)) μ := by
  have hcoord : HasLaw (fun z : J → Configuration => z t)
      (P.map (fun x => x t)) (marginals J P) := by
    refine ⟨(measurable_pi_apply t).aemeasurable, ?_⟩
    rw [marginals, Measure.map_map
      (measurable_pi_apply t : Measurable (fun z : J → Configuration => z t))
      (measurable_pi_iff.mpr fun j : J =>
        (measurable_pi_apply (j : ℝ) : Measurable (fun x : ℝ → Configuration => x j)))]
    rfl
  exact hcoord.fun_comp h

/-- Concentration is supplied on the original one-time law through
measurable good events. Its transport does not require the uncountable
discrepancy predicate itself to be Borel. -/
theorem restartGrid_count_control_of_hasLaw
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {J : Finset ℝ} (P : ι → ConfigurationLaw) (Z : ι → Ω → J → Configuration)
    (hZ : ∀ j, HasLaw (Z j) (marginals J (P j)) μ) (t : J)
    (density : ι → ℝ → ℝ) (δ : ℝ)
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (density j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η := by
  intro η hη
  obtain ⟨A, hA, hE⟩ := hcount η hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hE] with L hL
  intro j
  obtain ⟨E, hm, hgood, hbad⟩ := hL j
  apply (measureReal_mono (μ := μ) (show
    {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ⊆
      {ω | Z j ω t ∈ Eᶜ} from fun ω hω hmem => hω (hgood _ hmem))).trans
  exact (((hZ j).restartGridCoordinate t).measureReal_eq (p := fun ξ => ξ ∈ Eᶜ) hm.compl).le.trans hbad

end
end InfiniteDyson
