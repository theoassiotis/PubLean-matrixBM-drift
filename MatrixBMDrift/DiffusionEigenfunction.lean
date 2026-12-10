module

public import MatrixBMDrift.Conditioned
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

open scoped Topology

namespace MatrixBMDrift

/-- Admissibility supplies the classical eigenvalue equation also at spectral parameter zero. -/
theorem DiffusionFamily.IsAdmissibleAt.eigenfunction_smooth_generator_on
    {D : DiffusionFamily} {rate : ℝ} (h : D.IsAdmissibleAt rate) (hrate : 0 ≤ rate)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ D.interval) :
    ContDiffOn ℝ 2 (D.eigenfunction rate) J ∧
      ∀ x ∈ J, diffusionGenerator D.a D.b (D.eigenfunction rate) x =
        rate * D.eigenfunction rate x := by
  rcases eq_or_lt_of_le hrate with hr | hr
  · obtain ⟨c, _, hc⟩ := h.1 hr.symm
    refine ⟨contDiffOn_const.congr (fun x hx => hc x (hJI hx)), ?_⟩
    intro x hx
    have heq : D.eigenfunction rate =ᶠ[𝓝 x] fun _ => c :=
      Filter.Eventually.mono (hJ.mem_nhds hx) (fun y hy => hc y (hJI hy))
    rw [diffusionGenerator, (heq.iteratedDeriv 2).eq_of_nhds, heq.deriv_eq]
    simp [iteratedDeriv_const, ← hr]
  · exact ⟨((h.2.1 hr).2.1.of_le (by norm_num)).mono hJI,
      fun x hx => (h.2.1 hr).2.2.1 x (hJI hx)⟩

theorem DiffusionFamily.IsAdmissibleAt.eigenfunction_monotoneOn {D : DiffusionFamily} {r : ℝ}
    (hr : 0 ≤ r) (h : D.IsAdmissibleAt r) :
    MonotoneOn (D.eigenfunction r) D.interval := by
  rcases hr.eq_or_lt with h0 | hpos
  · obtain ⟨c, _, hc⟩ := h.1 h0.symm
    intro x hx y hy _
    simp [hc x hx, hc y hy]
  · exact (h.2.1 hpos).1.monotoneOn

end MatrixBMDrift
