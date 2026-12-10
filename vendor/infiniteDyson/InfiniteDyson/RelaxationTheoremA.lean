module

public import InfiniteDyson.RelaxationScaledContourIdentity
public import InfiniteDyson.TheoremAAssembly
public import InfiniteDyson.RestartInitialLaw

/-! Assiotis–Li v1, Theorem 7.1 and Theorem A(v). The original fixed
contour is deformed through the exact finite-time saddles. The residue
converges to the Fourier integral and the full deformed remainder vanishes. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

/-- The analytic saddle limit (7.8), with all four variables locally
uniform and the literal Fourier normalization. -/
theorem relaxationSaddleLimitInput : RelaxationSaddleLimitInput := by
  intro ξ ε a q c h hξ b v hv
  have hResidue := h.tendstoLocallyUniformly_relaxationCrossedResidue ε
  have hRem := h.tendstoLocallyUniformly_relaxationSaddleRemainder ε
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hResidue hRem ⊢
  intro K hK
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hResidue K hK) (η / 2) (half_pos hη),
    Metric.tendstoUniformlyOn_iff.mp (hRem K hK) (η / 2) (half_pos hη),
    h.eventually_longTimeContour_eq_crossedResidue_add_remainder ε hv hξ hR.le] with T hRes hError hEq
  intro p hp
  have hpR := (hRK p hp).le
  have h₁ : ‖p.1‖ ≤ R := (le_max_left ‖p.1‖ ‖p.2‖).trans hpR
  have h₂ : ‖p.2‖ ≤ R := (le_max_right ‖p.1‖ ‖p.2‖).trans hpR
  have hs : |p.1.1| ≤ R := (le_max_left |p.1.1| |p.1.2|).trans h₁
  have hx : |p.1.2| ≤ R := (le_max_right |p.1.1| |p.1.2|).trans h₁
  have ht : |p.2.1| ≤ R := (le_max_left |p.2.1| |p.2.2|).trans h₂
  have hy : |p.2.2| ≤ R := (le_max_right |p.2.1| |p.2.2|).trans h₂
  have hr := hRes p hp
  have he := hError p hp
  rw [dist_comm, dist_eq_norm] at hr
  rw [dist_zero_left] at he ⊢
  rw [hEq _ _ _ _ hs hx ht hy, add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith only [hr, he])



theorem TheoremAConstruction.theoremARelaxation {Xi : DysonFamily}
    (hXi : TheoremAConstruction Xi) : TheoremARelaxation Xi :=
  theoremARelaxation_of_construction_and_contour_limit Xi hXi relaxationSaddleLimitInput

/-- A single family has the checked construction, affine and path limits,
the exact initial root measure, and the stationary extended Sine limit. -/
theorem exists_theoremAConstruction_affine_paths_relaxation_withInitial :
    ∃ Xi : DysonFamily, TheoremAConstruction Xi ∧ TheoremAAffine Xi ∧ TheoremAPaths Xi ∧
      TheoremARelaxation Xi ∧
      ∀ (b : ℝ) (v : ExtendedInitial b), ∀ᵐ x ∂Xi b v, x 0 = v.rootConfiguration := by
  obtain ⟨Xi, hXi, hAffine, hPath, hInit⟩ := exists_theoremAConstruction_affine_paths_withInitial
  exact ⟨Xi, hXi, hAffine, hPath, hXi.theoremARelaxation, hInit⟩

end InfiniteDyson
