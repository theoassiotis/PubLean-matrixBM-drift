module

public import MatrixBMDrift.TwoLevel
public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.FellerCompatibility
public import MatrixBMDrift.WideDiffusionBoundaries

/-! The general scalar coefficients used by both Section 4 interlacing widths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open InterlacingDiffusions

namespace MatrixBMDrift

/-- All nonnegative spectral parameters, including zero, have smooth eigenfunctions. -/
theorem DiffusionFamily.IsAdmissibleAt.eigenfunction_contDiffOn
    {D : DiffusionFamily} {θ : ℝ} (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (D.eigenfunction θ) D.interval := by
  by_cases hzero : θ = 0
  · obtain ⟨c,_,hc⟩ := hθ.1 hzero
    exact contDiffOn_const.congr fun x hx => hc x hx
  · exact (hθ.2.1 (lt_of_le_of_ne hθ0 (Ne.symm hzero))).2.1

/-- The literal wide drift is smooth throughout the supplied open state interval. -/
theorem DiffusionFamily.HasSmoothCoefficients.wideDrift_contDiffOn
    {D : DiffusionFamily} (hc : D.HasSmoothCoefficients) {θ : ℝ}
    (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (wideDrift D.a D.b (D.eigenfunction θ)) D.interval := by
  have hψ := hθ.eigenfunction_contDiffOn hθ0
  have hψ' := hψ.deriv_of_isOpen D.isOpen_interval (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  unfold wideDrift
  exact hc.2.2.1.add (((contDiffOn_const.mul hc.2.1).mul hψ').div hψ
    (fun x hx => (hθ.2.2.1 x hx).ne'))

/-- Smoothness also holds for the exact Siegmund dual drift. -/
theorem DiffusionFamily.HasSmoothCoefficients.dualWideDrift_contDiffOn
    {D : DiffusionFamily} (hc : D.HasSmoothCoefficients) {θ : ℝ}
    (hθ : D.IsAdmissibleAt θ) (hθ0 : 0 ≤ θ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) D.interval :=
  (hc.2.1.deriv_of_isOpen D.isOpen_interval (by simp)).sub
    (hc.wideDrift_contDiffOn hθ hθ0)

namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

theorem primal_regularOn :
    ScalarDiffusionRegularOn D.a (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) :=
  h.2.1.wideDrift_regularOn h.2.2.2.2.2.2.1 h.2.2.2.2.1.1 h.1

theorem dual_regularOn :
    ScalarDiffusionRegularOn D.a
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) (Ioi 0) :=
  h.primal_regularOn.dual

theorem diffusion_contDiffOn :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) D.a (Ioi 0) := h.1 ▸ h.2.1.2.1

theorem primal_drift_contDiffOn :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (wideDrift D.a D.b (D.eigenfunction θ)) (Ioi 0) :=
  h.1 ▸ h.2.1.wideDrift_contDiffOn h.2.2.2.2.2.2.1 h.2.2.2.2.1.1

theorem dual_drift_contDiffOn :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x => deriv D.a x-wideDrift D.a D.b (D.eigenfunction θ) x) (Ioi 0) :=
  h.1 ▸ h.2.1.dualWideDrift_contDiffOn h.2.2.2.2.2.2.1 h.2.2.2.2.1.1

theorem primal_boundary :
    EntranceZeroNaturalInfinity D.a (wideDrift D.a D.b (D.eigenfunction θ)) :=
  h.2.1.entranceZeroNaturalInfinity_wideDrift h.2.2.2.2.2.2.1
    h.2.2.2.2.1.1 h.1 h.2.2.2.1 h.2.2.2.2.2.2.2.1

end commonTwoLevelAssumptions
end MatrixBMDrift
