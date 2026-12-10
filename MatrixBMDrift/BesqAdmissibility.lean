module

public import MatrixBMDrift.BesqHittingLaplace
public import MatrixBMDrift.BesqFellerConditioning

/-!
# Admissibility data for the interior BESQ family

The zero-rate path uses the ordinary BESQ law. At positive rates the
transition is its explicitly normalized eigenfunction transform. The
hitting identity, coefficient equation, and density requirements of
Section 3 are proved from these laws.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace MatrixBMDrift

private theorem wideBesqDensity_at_zero_rate {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (y : ℝ) :
    wideBesqDensity ν 0 t x y = besqDensity ν t x y := by
  have hψ : besselPhi ν 0 y = besselPhi ν 0 x := by simp [besselPhi_zero]
  simp [wideBesqDensity, hψ, (besselPhi_pos hν le_rfl hx).ne']

/-- The transition data used by the interior family at zero and positive
spectral parameters. Negative parameters have no admissibility obligations. -/
noncomputable def besqDiffusionTransitions (ν : ℝ) (hν : 0 ≤ ν) (rate : ℝ) :
    MarkovSemigroup ℝ :=
  if hr : 0 < rate then wideBesqMarkovSemigroup ν rate hν hr.le
  else besqMarkovSemigroup ν hν

@[simp] theorem besqDiffusionTransitions_zero (ν : ℝ) (hν : 0 ≤ ν) :
    besqDiffusionTransitions ν hν 0 = besqMarkovSemigroup ν hν := by
  simp [besqDiffusionTransitions]

theorem besqDiffusionTransitions_of_pos (ν : ℝ) (hν : 0 ≤ ν) {rate : ℝ}
    (hr : 0 < rate) :
    besqDiffusionTransitions ν hν rate = wideBesqMarkovSemigroup ν rate hν hr.le := by
  simp [besqDiffusionTransitions, hr]

noncomputable def besqInteriorDiffusionFamily (ν : ℝ) (hν : 0 ≤ ν)
    (L : ℝ → ℝ → Measure RealPath) : DiffusionFamily where
  left := 0
  right := ⊤
  a := fun z => 2*z
  b := fun _ => 2*(ν+1)
  p := besqDensity ν
  eigenfunction := besselPhi ν
  paths := L
  transitions := besqDiffusionTransitions ν hν

@[simp] theorem besqInteriorDiffusionFamily_interval (ν : ℝ) (hν : 0 ≤ ν)
    (L : ℝ → ℝ → Measure RealPath) :
    (besqInteriorDiffusionFamily ν hν L).interval = Ioi 0 := by
  ext x
  change (0 < (x : EReal) ∧ (x : EReal) < ⊤) ↔ 0 < x
  simp

theorem besqInteriorDiffusionFamily_hasSmoothCoefficients (ν : ℝ) (hν : 0 ≤ ν)
    (L : ℝ → ℝ → Measure RealPath) :
    (besqInteriorDiffusionFamily ν hν L).HasSmoothCoefficients := by
  unfold DiffusionFamily.HasSmoothCoefficients
  rw [besqInteriorDiffusionFamily_interval]
  refine ⟨nonempty_Ioi, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · exact contDiffOn_const
  · intro x hx
    exact mul_pos (by norm_num) hx

theorem wideDrift_besselPhi_zero (ν : ℝ) (a b : ℝ → ℝ) :
    wideDrift a b (besselPhi ν 0) = b := by
  have hψ : besselPhi ν 0 = fun _ => 1 / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) :=
    funext (besselPhi_zero ν)
  funext x
  simp [wideDrift, hψ]

/-- The checked scalar law, support, and generator assertions on positive
starts supply the paper's complete spectral admissibility conditions. -/
theorem besqInteriorDiffusionFamily_isAdmissible {ν : ℝ} (hν : 0 ≤ ν)
    (L : ℝ → ℝ → Measure RealPath)
    (hL : ∀ (rate : ℝ), 0 ≤ rate → ∀ (x : ℝ), 0 < x →
      (∀ᵐ w ∂L rate x, w.val 0 = x ∧ ∀ t, 0 < w.val t) ∧
      HasMarkovLaw (L rate x) (fun t w => w.val t) (besqDiffusionTransitions ν hν rate) ∧
      SolvesDiffusionMartingaleProblem (Ioi 0) (fun z => 2*z)
        (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν rate)) (L rate x)) :
    (besqInteriorDiffusionFamily ν hν L).IsAdmissible := by
  let D := besqInteriorDiffusionFamily ν hν L
  have hI : D.interval = Ioi 0 := besqInteriorDiffusionFamily_interval ν hν L
  refine ⟨besqInteriorDiffusionFamily_hasSmoothCoefficients ν hν L, ?_⟩
  intro rate hrate
  change D.IsAdmissibleAt rate
  unfold DiffusionFamily.IsAdmissibleAt
  rw [hI]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    subst rate
    exact ⟨besselPhi ν 0 0, besselPhi_pos hν le_rfl le_rfl,
      fun x _ => by change besselPhi ν 0 x = besselPhi ν 0 0; simp [besselPhi_zero]⟩
  · intro hr
    refine ⟨(strictMonoOn_besselPhi hν hr).mono Ioi_subset_Ici_self,
      (contDiff_besselPhi hν rate).contDiffOn,
      fun x _ => diffusionGenerator_besselPhi hν rate x, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hS, hM, _⟩ := hL 0 le_rfl x hx
    rw [besqDiffusionTransitions_zero] at hM
    exact (hM.besq_pointHittingTime_laplace hν hr hx.le hxy
      (hS.mono fun _ hw => hw.1)
      (hS.mono fun _ hw t => (hw.2 t).le)).symm
  · exact fun x hx => besselPhi_pos hν hrate hx.le
  · intro x hx
    obtain ⟨hS, hM, hMP⟩ := hL rate hrate x hx
    refine ⟨hS, hM, hMP, ?_⟩
    intro t ht
    change HasDensityOn (((besqDiffusionTransitions ν hν rate).kernel t) x) volume (Ioi 0)
      (wideBesqDensity ν rate t x)
    rcases hrate.eq_or_lt with h0 | hp
    · subst rate
      rw [besqDiffusionTransitions_zero]
      have heq : wideBesqDensity ν 0 t x = besqDensity ν t x :=
        funext (wideBesqDensity_at_zero_rate hν hx.le t)
      rw [heq]
      exact hasDensityOn_besqTransition hν hx.le t ht
    · rw [besqDiffusionTransitions_of_pos ν hν hp]
      exact wideBesqMarkovSemigroup_hasDensity hν hp.le hx.le t ht

end MatrixBMDrift
