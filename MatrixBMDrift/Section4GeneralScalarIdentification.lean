module

public import MatrixBMDrift.Section4GeneralScalarFamilies
public import MatrixBMDrift.Section3LifetimeIdentification

/-! Identification of the actual general scalar lifetime kernels with the
supplied primal and zero-absorbed dual laws in Section 4. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

/-- For nonnegative paths absorbed at zero, positivity at the terminal time
is exactly survival throughout the observed prefix. -/
theorem scalarPathKilledLaw_eq_restrict_of_absorbed {P : Measure RealPath}
    (hAbs : ∀ᵐ w ∂P, (∀ t : Time, 0 ≤ w.val t) ∧
      ∀ s t : Time, s ≤ t → w.val s = 0 → w.val t = 0) (t : Time) :
    scalarPathKilledLaw P (Ioi 0) t = (P.map (fun w => w.val t)).restrict (Ioi 0) := by
  have hm : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  ext O hO
  rw [scalarPathKilledLaw, Measure.map_apply hm hO, Measure.restrict_apply (hm hO),
    Measure.restrict_apply hO, Measure.map_apply hm (hO.inter measurableSet_Ioi)]
  apply measure_congr
  filter_upwards [hAbs] with w hw
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi]
  apply propext
  constructor
  · rintro ⟨hO,hsurv⟩
    exact ⟨hO,hsurv t le_rfl⟩
  · rintro ⟨hO,ht⟩
    refine ⟨hO,fun s hs => ?_⟩
    exact lt_of_le_of_ne (hw.1 s) (fun hz => ht.ne' (hw.2 s t hs hz.symm))

namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row n} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- The supplied conservative rate-θ transition equals the actual general
primal lifetime kernel, at every time including zero. -/
theorem scalarPrimalFamily_kernel (x : Ioi (0 : ℝ)) (t : Time) :
    (D.transitions θ).kernel t x.val = h.scalarPrimalFamily.kernel h.primal_regularOn (x,t) := by
  let hθ := h.2.2.2.2.2.2.1
  have hx : x.val ∈ D.interval := h.1.ge x.property
  let : IsProbabilityMeasure (D.paths θ x.val) := hθ.isProbabilityMeasure hx
  have hp := (hθ.2.2.2 x.val hx).1
  have hi := hp.mono fun _ hw => hw.1
  have hMP := (hθ.2.2.2 x.val hx).2.2.1
  rw [h.1] at hMP
  have he := hMP.lifetimeKilledLaw_eq_kernel h.scalarPrimalFamily h.primal_regularOn
    h.diffusion_contDiffOn h.primal_drift_contDiffOn (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) x hi t
  have hs : ∀ᵐ w ∂D.paths θ x.val, w ∈ {w : RealPath | ∀ s ≤ t, w.val s ∈ Ioi 0} :=
    hp.mono fun _ hw s _ => h.1 ▸ hw.2 s
  rw [scalarPathKilledLaw, Measure.restrict_eq_self_of_ae_mem hs] at he
  exact ((hθ.2.2.2 x.val hx).2.1.map_eq_kernel hi t).symm.trans he

/-- The supplied tilted scalar density is a density of the actual primal
lifetime kernel. -/
theorem scalarPrimalFamily_hasDensity (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (h.scalarPrimalFamily.kernel h.primal_regularOn (x,t)) volume (Ioi 0)
      (fun y => Real.exp (-θ*(t : ℝ)) *
        (D.eigenfunction θ y / D.eigenfunction θ x.val) * D.p t x.val y) := by
  rw [← h.scalarPrimalFamily_kernel x t]
  have hd := (h.2.2.2.2.2.2.1.2.2.2 x.val (h.1.ge x.property)).2.2.2 t ht
  rwa [h.1] at hd

/-- The supplied dual can be chosen with its original continuous paths and
Markov semigroup, and its interior transition is the actual dual lifetime kernel.
The open-interior restriction explicitly retains any absorbing boundary mass. -/
theorem exists_scalarDualFamily_kernel :
    ∃ (L : ℝ → Measure RealPath) (Q : MarkovSemigroup ℝ),
      ∀ x : Ioi (0 : ℝ),
        (∀ᵐ w ∂L x.val, w.val 0 = x.val ∧ (∀ t : Time, 0 ≤ w.val t) ∧
          ∀ s t : Time, s ≤ t → w.val s = 0 → w.val t = 0) ∧
        HasMarkovLaw (L x.val) (fun t w => w.val t) Q ∧
        SolvesDiffusionMartingaleProblem (Ioi 0) D.a
          (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction θ) z) (L x.val) ∧
        (∀ t : Time, (Q.kernel t x.val).restrict (Ioi 0) =
          h.scalarDualFamily.kernel h.dual_regularOn (x,t)) ∧
        ∀ t : Time, 0 < t → HasDensityOn ((Q.kernel t x.val).restrict (Ioi 0))
          volume (Ioi 0) (dualP t x.val) := by
  obtain ⟨L,Q,hL⟩ := h.2.2.2.2.2.2.2.2.2
  refine ⟨L,Q,fun x => ?_⟩
  obtain ⟨hPaths,hLaw,hMP,hDen⟩ := hL x.val x.property
  let : IsProbabilityMeasure (L x.val) := hLaw.1
  refine ⟨hPaths,hLaw,hMP,?_,hDen⟩
  intro t
  have hi := hPaths.mono fun _ hw => hw.1
  have he := hMP.lifetimeKilledLaw_eq_kernel h.scalarDualFamily h.dual_regularOn
    h.diffusion_contDiffOn h.dual_drift_contDiffOn (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (fun N _ hN => constructedScalarFiltration_null_initial N hN) x hi t
  rw [scalarPathKilledLaw_eq_restrict_of_absorbed (hPaths.mono fun _ hw => hw.2),
    hLaw.map_eq_kernel hi t] at he
  exact he

/-- The exact supplied dual density is a density of the actual general dual
lifetime kernel; no pointwise density equality is an extra premise. -/
theorem scalarDualFamily_hasDensity (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (h.scalarDualFamily.kernel h.dual_regularOn (x,t))
      volume (Ioi 0) (dualP t x.val) := by
  obtain ⟨_,_,hL⟩ := h.exists_scalarDualFamily_kernel
  obtain ⟨_,_,_,hk,hd⟩ := hL x
  rw [← hk t]
  exact hd t ht

end commonTwoLevelAssumptions
end MatrixBMDrift
