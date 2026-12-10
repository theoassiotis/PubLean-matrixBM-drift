module

public import InfiniteDyson.TheoremAPathPassage

/-! The time-zero initial configuration for the restart formulation. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal Classical

namespace InfiniteDyson

def configurationPathWithInitial (η : Configuration) (x : ℝ → Configuration) (t : ℝ) :=
  if t = 0 then η else x t

theorem measurable_configurationPathWithInitial (η : Configuration) :
    Measurable (configurationPathWithInitial η) := by
  apply measurable_pi_iff.mpr
  intro t
  by_cases h : t = 0
  · simpa only [configurationPathWithInitial, ite_eq_left h] using
      (measurable_const : Measurable (fun _ : ℝ → Configuration => η))
  · simpa only [configurationPathWithInitial, ite_eq_right h] using
      (measurable_pi_apply t : Measurable (fun x : ℝ → Configuration => x t))

theorem sameLawOn_configurationPathWithInitial (η : Configuration) (P : ConfigurationLaw)
    {S : Set ℝ} (hS : 0 ∉ S) :
    SameLawOn S P (P.map (configurationPathWithInitial η)) := by
  intro J hJ
  have hEval : Measurable (fun x : ℝ → Configuration => fun j : J => x j) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℝ)
  unfold marginals
  rw [Measure.map_map hEval (measurable_configurationPathWithInitial η)]
  congr 1
  funext x j
  have hj : (j : ℝ) ≠ 0 := fun h => hS (h ▸ hJ j.property)
  simp [configurationPathWithInitial, hj]

theorem Determinantal.map_configurationPathWithInitial {S : Set ℝ} {P : ConfigurationLaw}
    {K : CorrelationKernel} (h : Determinantal S P K) (hS : 0 ∉ S) (η : Configuration) :
    Determinantal S (P.map (configurationPathWithInitial η)) K := by
  let : IsProbabilityMeasure P := h.1
  let F := configurationPathWithInitial η
  have hF := measurable_configurationPathWithInitial η
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr h.1, h.2.1, ?_⟩
  intro J hJ n
  have hD := h.2.2 J hJ n
  refine ⟨hD.1, ?_⟩
  intro A hA
  refine ⟨(measurable_factorialCount J n hA).aemeasurable, ?_⟩
  rw [lintegral_map (measurable_factorialCount J n hA) hF]
  have he (x : ℝ → Configuration) : factorialCount J (F x) n A = factorialCount J x n A := by
    apply factorialCount_congr_observations J
    intro t
    have ht : (t : ℝ) ≠ 0 := fun h => hS (h ▸ hJ t.property)
    simp [F, configurationPathWithInitial, ht]
  exact (lintegral_congr he).trans (hD.2 A hA).2

/-- Choose the initial root configuration at time zero in the cylinder law. -/
def DysonFamily.withInitial (Xi : DysonFamily) : DysonFamily :=
  fun b v => (Xi b v).map (configurationPathWithInitial v.rootConfiguration)

theorem DysonFamily.withInitial_ae_initial (Xi : DysonFamily) (b : ℝ)
    (v : ExtendedInitial b) :
    ∀ᵐ x ∂Xi.withInitial b v, x 0 = v.rootConfiguration := by
  have hm : MeasurableSet {x : ℝ → Configuration | x 0 = v.rootConfiguration} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  apply (ae_map_iff (measurable_configurationPathWithInitial v.rootConfiguration).aemeasurable hm).mpr
  exact Eventually.of_forall fun x => by simp [configurationPathWithInitial]

theorem TheoremAConstruction.withInitial {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) :
    TheoremAConstruction Xi.withInitial := by
  have hkeep (b : ℝ) (v : ExtendedInitial b) {S : Set ℝ} (hS : 0 ∉ S) :
      SameLawOn S (Xi b v) (Xi.withInitial b v) :=
    sameLawOn_configurationPathWithInitial v.rootConfiguration (Xi b v) hS
  intro b hb v
  have hv : 0 ∉ v.times := fun ht => (lt_irrefl 0) ht.1
  have hOld := hXi b hb v
  have hD := hOld.1.map_configurationPathWithInitial hv v.rootConfiguration
  refine ⟨hD, fun P hP => hP.sameLawOn hD, ?_, ?_⟩
  · obtain ⟨ξN, PN, hPN, hlim⟩ := hOld.2.2.1
    exact ⟨ξN, PN, hPN, hlim.congr_limit_law (hkeep b v hv)⟩
  · intro u hu
    obtain ⟨hK, hconv⟩ := hOld.2.2.2 u hu
    refine ⟨hK, fun J hJ f => ?_⟩
    simp_rw [← hkeep b _ hv J hJ]
    exact hconv J hJ f

/-- The first three clauses and the actual initial configuration hold for
one family. The zero-time representative is fixed before restart is proved. -/
theorem exists_theoremAConstruction_affine_paths_withInitial :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi ∧ TheoremAPaths Xi ∧
      ∀ (b : ℝ) (v : ExtendedInitial b), ∀ᵐ x ∂Xi b v, x 0 = v.rootConfiguration := by
  obtain ⟨Xi, hXi, _, _⟩ := exists_theoremAConstruction_affine_and_paths
  have hNew := hXi.withInitial
  exact ⟨Xi.withInitial, hNew, theoremAAffine_of_construction _ hNew, hNew.theoremAPaths,
    Xi.withInitial_ae_initial⟩

end InfiniteDyson
