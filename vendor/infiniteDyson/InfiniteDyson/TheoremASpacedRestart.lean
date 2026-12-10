module

public import InfiniteDyson.RelaxationTheoremA
public import InfiniteDyson.RestartCountConcentrationClosedFamily

/-! The same time-zero family proves A(i)–(iii), the spaced case of
A(iv), and A(v) of Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Filter

namespace InfiniteDyson

theorem exists_theoremAConstruction_affine_paths_spaced_restart_relaxation :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi ∧ TheoremAPaths Xi ∧
      (∀ (ξ : Configuration) (b : ℝ) (v : ExtendedInitial b),
        NaturalData ξ v → SymmetricSpaced ξ → RestartProperty Xi (Xi b v) ξ) ∧
      TheoremARelaxation Xi ∧
      ∀ (b : ℝ) (v : ExtendedInitial b), ∀ᵐ x ∂Xi b v, x 0 = v.rootConfiguration := by
  obtain ⟨Xi, hXi, _, _⟩ := exists_theoremAConstruction_affine_and_paths
  have hWithInitial := hXi.withInitial
  exact ⟨Xi.withInitial, hWithInitial, theoremAAffine_of_construction _ hWithInitial,
    hWithInitial.theoremAPaths, fun _ _ _ hv hs => hXi.restartProperty_of_symmetric_spaced hv hs,
    hWithInitial.theoremARelaxation, Xi.withInitial_ae_initial⟩

end InfiniteDyson
