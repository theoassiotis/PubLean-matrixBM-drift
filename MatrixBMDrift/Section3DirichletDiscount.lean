module

public import MatrixBMDrift.Section3DirichletMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Discounted compact-test identities for the scalar resolvent argument. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- The integrating factor for a time-integral equation with integrable
forcing, using absolute continuity and the Lebesgue differentiation theorem. -/
theorem exp_mul_eq_sub_integral_of_dirichletMean {m f : ℝ → ℝ} {T rate c : ℝ}
    (hT : 0 ≤ T) (hi : IntervalIntegrable (fun s => rate*m s-f s) volume 0 T)
    (h : ∀ t ∈ Icc 0 T, m t = c + ∫ s in (0 : ℝ)..t, rate*m s-f s) :
    Real.exp (-rate*T)*m T = c - ∫ s in (0 : ℝ)..T, Real.exp (-rate*s)*f s := by
  let V (t : ℝ) := c + ∫ s in (0 : ℝ)..t, rate*m s-f s
  let E (t : ℝ) := Real.exp (-rate*t)
  have hV : AbsolutelyContinuousOnInterval V 0 T :=
    (contDiffOn_const (c := c) : ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 T)).absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hE : AbsolutelyContinuousOnInterval E 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hDiff := hE.integral_deriv_mul_eq_sub hV
  have he : (∫ s in (0 : ℝ)..T, deriv E s * V s + E s * deriv V s) =
      ∫ s in (0 : ℝ)..T, -(E s * f s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hx
    have hx' : s ∈ uIcc 0 T := uIoc_subset_uIcc hx
    have hs' : s ∈ Icc 0 T := by rwa [uIcc_of_le hT] at hx'
    have hvd : deriv V s = rate*m s-f s :=
      ((hs hx' 0 (by simp)).const_add c).deriv
    have hed : deriv E s = E s*(-rate) := by
      simpa only [E,id_eq,mul_one] using (((hasDerivAt_id s).const_mul (-rate)).exp).deriv
    rw [hvd,hed,show V s = m s from (h s hs').symm]
    ring
  rw [he,intervalIntegral.integral_neg,show V T = m T from (h T ⟨hT,le_rfl⟩).symm] at hDiff
  have hv0 : V 0 = c := by simp [V]
  have he0 : E 0 = 1 := by simp [E]
  rw [hv0,he0,one_mul] at hDiff
  change E T * m T = _
  linarith only [hDiff]

/-- For the actual compact killed path means, the finite-horizon
Laplace occupation equals the initial test value minus the discounted
terminal test. The terminal test vanishes on paths that exit. -/
theorem SolvesDiffusionMartingaleProblem.killed_dirichlet_mean_discounted
    {I : Set ℝ} {a b f g : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P]
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    {l u x rate : ℝ} (hx : x ∈ Ioo l u) (hInit : ∀ᵐ w ∂P, w.val 0 = x)
    (hg : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (hsupp : tsupport g ⊆ I)
    (hf : Continuous f) (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf) (hgB : ∀ y, ‖g y‖ ≤ Cg)
    (hEq : ∀ y ∈ Icc l u, rate*g y - diffusionGenerator a b g y = f y)
    (hgl : g l = 0) (hgu : g u = 0) {T t : Time} (ht : t < T) :
    let τ := scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T
    let m (h : ℝ → ℝ) (s : Time) := ∫ w, (if s < τ w then h (w.val s) else 0) ∂P
    Real.exp (-rate*(t : ℝ))*m g t = g x -
      ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-rate*r)*m f r.toNNReal := by
  let X (s : Time) (w : RealPath) := w.val s
  let τ := scalarInteriorExit X l u T
  let m (h : ℝ → ℝ) (r : ℝ) := ∫ w, (if r.toNNReal < τ w then h (w.val r.toNNReal) else 0) ∂P
  suffices Real.exp (-rate*(t : ℝ))*m g (t : ℝ) = g x -
      ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-rate*r)*m f r by
    simpa only [m,Real.toNNReal_coe] using this
  have hm {h : ℝ → ℝ} (hh : Continuous h) : Measurable (m h) :=
    (measurable_scalarPath_killedTest (measurable_scalarPath_compactExit l u T)
      hh).stronglyMeasurable.integral_prod_right'.measurable
  have hBound {h : ℝ → ℝ} {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) (r : ℝ) : ‖m h r‖ ≤ C := by
    have hn : 0 ≤ C := (norm_nonneg (h 0)).trans (hC 0)
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (f := fun w =>
        if r.toNNReal < τ w then h (w.val r.toNNReal) else 0) (C := C) (ae_of_all _ fun w => by
          by_cases hw : r.toNNReal < τ w
          · simpa only [ite_eq_left hw] using hC (w.val r.toNNReal)
          · simpa only [ite_eq_right hw,norm_zero] using hn))
  have hi : IntervalIntegrable (fun s => rate*m g s-m f s) volume 0 (t : ℝ) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))) := Real.isFiniteMeasure_restrict_Ioc _ _
    exact Integrable.of_bound ((measurable_const.mul (hm hg.continuous)).sub (hm hf)).aestronglyMeasurable
      (‖rate‖*Cg+Cf) (ae_of_all _ fun r => (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBound hgB r) (norm_nonneg _)) (hBound hfB r)))
  apply exp_mul_eq_sub_integral_of_dirichletMean t.coe_nonneg hi
  intro r hr
  have hrle : r.toNNReal ≤ t := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hr.2
  have hr' : r.toNNReal < T := hrle.trans_lt ht
  simpa only [m,Real.coe_toNNReal _ hr.1] using
    hMP.killed_dirichlet_mean_integral hI ha hb hx hInit hg hcomp hsupp hf Cf Cg hfB hgB hEq hgl hgu hr'

end MatrixBMDrift
