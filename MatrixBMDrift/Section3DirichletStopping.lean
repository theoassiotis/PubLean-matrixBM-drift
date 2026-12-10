module

public import MatrixBMDrift.Section3DirichletTest
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

 

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- Measurability of the capped first exit on the actual scalar path space. -/
theorem measurable_scalarPath_compactExit (l u : ℝ) (T : Time) :
    Measurable (scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T) := by
  let X (s : Time) (w : RealPath) := w.val s
  let τ := scalarInteriorExit X l u T
  have hτ : IsStoppingTime diffusionPathHistory (fun w => (τ w : WithTop Time)) :=
    scalarInteriorExit_isStoppingTime diffusionPathHistory X l u T
      (fun s => (measurable_naturalPast X (s := s) le_rfl).stronglyMeasurable) (fun w => w.property)
  apply measurable_of_Iic
  intro s
  change MeasurableSet {w | τ w ≤ s}
  apply (diffusionPathHistory.le s) _
  simpa only [WithTop.coe_le_coe] using hτ.measurableSet_le s

/-- The surviving scalar test is jointly measurable in real time and path. -/
theorem measurable_scalarPath_killedTest {τ : RealPath → Time} (hτ : Measurable τ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (fun p : ℝ × RealPath => if p.1.toNNReal < τ p.2 then f (p.2.val p.1.toNNReal) else 0) := by
  let eval (r : ℝ) (w : RealPath) := w.val r.toNNReal
  have hEval : Measurable eval.uncurry := measurable_uncurry_of_continuous_of_measurable
    (fun w : RealPath => w.property.comp continuous_real_toNNReal)
    (fun r : ℝ => (measurable_pi_apply r.toNNReal).comp measurable_subtype_coe)
  have hSet : MeasurableSet {p : ℝ × RealPath | p.1.toNNReal < τ p.2} :=
    measurableSet_lt (continuous_real_toNNReal.measurable.comp measurable_fst) (hτ.comp measurable_snd)
  exact (hf.measurable.comp hEval).indicator hSet

/-- Stop the smooth Dirichlet test at the physical compact exit. The
terminal test equals zero at a real exit, so only strictly surviving paths
contribute to its terminal value. -/
theorem SolvesDiffusionMartingaleProblem.stopped_dirichlet_mean
    {I : Set ℝ} {a b f g : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P]
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    {l u x rate : ℝ} (hx : x ∈ Ioo l u) (hInit : ∀ᵐ w ∂P, w.val 0 = x)
    (hg : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (hsupp : tsupport g ⊆ I)
    (hEq : ∀ y ∈ Icc l u, rate*g y - diffusionGenerator a b g y = f y)
    (hgl : g l = 0) (hgu : g u = 0) {T t : Time} (ht : t < T) :
    let τ := scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T
    Integrable (fun w => (if t < τ w then g (w.val t) else 0) - g x -
      (∫ r in (0 : ℝ)..(min (τ w) t : Time), rate*g (w.val r.toNNReal) - f (w.val r.toNNReal))) P ∧
    (∫ w, (if t < τ w then g (w.val t) else 0) - g x -
      (∫ r in (0 : ℝ)..(min (τ w) t : Time), rate*g (w.val r.toNNReal) - f (w.val r.toNNReal)) ∂P) = 0 := by
  let X (s : Time) (w : RealPath) := w.val s
  let τ := scalarInteriorExit X l u T
  let ρ (w : RealPath) := min (τ w) t
  have hτ : IsStoppingTime diffusionPathHistory (fun w => (τ w : WithTop Time)) :=
    scalarInteriorExit_isStoppingTime diffusionPathHistory X l u T
      (fun s => (measurable_naturalPast X (s := s) le_rfl).stronglyMeasurable) (fun w => w.property)
  have hρ : IsStoppingTime diffusionPathHistory (fun w => (ρ w : WithTop Time)) := by
    simpa only [ρ,WithTop.coe_min] using hτ.min_const t
  have hG := continuous_diffusionGenerator_of_support hI ha hb hg hsupp
  have hStop := (hMP.test_martingale_identities g hg hcomp hsupp).stopped_integral_zero
    hg.continuous hG ρ hρ t (fun w => min_le_right _ _)
  have he : ∀ᵐ w ∂P, diffusionTestCompensator a b g (ρ w) w =
      (if t < τ w then g (w.val t) else 0) - g x -
        (∫ r in (0 : ℝ)..(ρ w : ℝ), rate*g (w.val r.toNNReal) - f (w.val r.toNNReal)) := by
    filter_upwards [hInit] with w hw
    have hl : l < X 0 w := by
      change l < w.val 0
      rw [hw]
      exact hx.1
    have hu : X 0 w < u := by
      change w.val 0 < u
      rw [hw]
      exact hx.2
    have hTerm : g (X (ρ w) w) = if t < τ w then g (X t w) else 0 := by
      by_cases h : t < τ w
      · simp only [ρ,min_eq_right h.le,ite_eq_left h]
      · have hle : τ w ≤ t := le_of_not_gt h
        rw [ite_eq_right h,show ρ w = τ w from min_eq_left hle]
        rcases scalarInteriorExit_terminal_eq_endpoint X l u T w w.property hl hu (hle.trans_lt ht) with h | h
        · rw [h,hgl]
        · rw [h,hgu]
    have hInt : (∫ r in (0 : ℝ)..(ρ w : ℝ), diffusionGenerator a b g (w.val r.toNNReal)) =
        ∫ r in (0 : ℝ)..(ρ w : ℝ), rate*g (w.val r.toNNReal) - f (w.val r.toNNReal) := by
      simp only [intervalIntegral.integral_of_le (ρ w).coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ ρ w := by
        simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
      have h := hEq _ (scalarInteriorExit_bounds X l u T w w.property (zero_le.trans_lt ht)
        hl hu (hrt.trans (min_le_left _ _)))
      linarith only [h]
    unfold diffusionTestCompensator
    rw [hInt,hw]
    exact congrArg (fun z => z - g x - _) hTerm
  exact ⟨hStop.1.congr he,(integral_congr_ae he).symm.trans hStop.2⟩

end MatrixBMDrift
