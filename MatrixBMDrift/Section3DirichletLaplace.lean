module

public import MatrixBMDrift.Section3DirichletDiscount
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uncapped compact-killed resolvent identity for the scalar martingale problem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace MatrixBMDrift

/-- The compact-killed test under the original law, with survival verified
through every instant of the observation prefix. -/
def scalarPathCompactKilledMean (P : Measure RealPath) (l u : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical
  exact ∫ w, if ∀ s ≤ r.toNNReal, w.val s ∈ Ioo l u then f (w.val r.toNNReal) else 0 ∂P

theorem scalarPathCompactKilledMean_eq_capped (P : Measure RealPath) (l u : ℝ)
    (f : ℝ → ℝ) {r : ℝ} {T : Time} (ht : r.toNNReal < T) :
    scalarPathCompactKilledMean P l u f r =
      ∫ w, if r.toNNReal < scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T w
        then f (w.val r.toNNReal) else 0 ∂P := by
  classical
  unfold scalarPathCompactKilledMean
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    dsimp only
    have he := scalarInteriorExit_survives_iff (fun s (w : RealPath) => w.val s) l u ht w w.property
    by_cases hw : ∀ s ≤ r.toNNReal, w.val s ∈ Ioo l u
    · simp only [ite_eq_left hw,ite_eq_left (he.mpr hw)]
    · simp only [ite_eq_right hw,ite_eq_right (fun h => hw (he.mp h))]

theorem measurable_scalarPathCompactKilledMean (P : Measure RealPath) [SFinite P] (l u : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) : Measurable (scalarPathCompactKilledMean P l u f) := by
  let F (n : ℕ) (r : ℝ) := ∫ w, if r.toNNReal <
    scalarInteriorExit (fun s (w : RealPath) => w.val s) l u ((n : Time)+1) w
      then f (w.val r.toNNReal) else 0 ∂P
  apply measurable_of_tendsto_metrizable (f := F)
  · intro n
    have hm := measurable_scalarPath_killedTest (measurable_scalarPath_compactExit l u ((n : Time)+1)) hf
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · apply tendsto_pi_nhds.mpr
    intro r
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈r.toNNReal⌉₊] with n hn
    apply scalarPathCompactKilledMean_eq_capped
    exact (Nat.le_ceil r.toNNReal).trans_lt ((Nat.cast_le.mpr hn).trans_lt (lt_add_one _))

private theorem norm_scalarPathCompactKilledMean_le (P : Measure RealPath) [IsProbabilityMeasure P]
    (l u : ℝ) {f : ℝ → ℝ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (r : ℝ) :
    ‖scalarPathCompactKilledMean P l u f r‖ ≤ C := by
  classical
  have hn : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  unfold scalarPathCompactKilledMean
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P) (C := C)
      (f := fun w : RealPath => if ∀ s ≤ r.toNNReal, w.val s ∈ Ioo l u then f (w.val r.toNNReal) else 0)
      (ae_of_all _ fun w => by split <;> simp_all only [norm_zero]))

/-- The bounded killed terminal test vanishes at infinite discount horizon.
This gives the resolvent identity for the actual compact killed path means. -/
theorem SolvesDiffusionMartingaleProblem.compactDirichlet_laplace
    {I : Set ℝ} {a b f g : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P]
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (hI : IsOpen I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    {l u x rate : ℝ} (hx : x ∈ Ioo l u) (hInit : ∀ᵐ w ∂P, w.val 0 = x) (hRate : 0 < rate)
    (hg : ContDiff ℝ ∞ g) (hcomp : HasCompactSupport g) (hsupp : tsupport g ⊆ I)
    (hf : Continuous f) (Cf Cg : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf) (hgB : ∀ y, ‖g y‖ ≤ Cg)
    (hEq : ∀ y ∈ Icc l u, rate*g y - diffusionGenerator a b g y = f y)
    (hgl : g l = 0) (hgu : g u = 0) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-rate*r)*scalarPathCompactKilledMean P l u f r) = g x := by
  let E (r : ℝ) := Real.exp (-rate*r)
  let m (h : ℝ → ℝ) := scalarPathCompactKilledMean P l u h
  have hFin (n : ℕ) : E n * m g n = g x - ∫ r in (0 : ℝ)..(n : ℝ), E r * m f r := by
    let T : Time := n+1
    have ht : (n : Time) < T := lt_add_one _
    have h := hMP.killed_dirichlet_mean_discounted hI ha hb hx hInit hg hcomp hsupp hf
      Cf Cg hfB hgB hEq hgl hgu ht
    have hNorm (r : ℝ) (hr : r ≤ (n : ℝ)) : r.toNNReal < T := by
      have hle := Real.toNNReal_le_toNNReal hr
      simp only [Real.toNNReal_natCast] at hle
      exact hle.trans_lt ht
    have hConv (r : ℝ) (hr : r ≤ (n : ℝ)) (f' : ℝ → ℝ) :
        m f' r = ∫ w, if r.toNNReal < scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T w
          then f' (w.val r.toNNReal) else 0 ∂P :=
      scalarPathCompactKilledMean_eq_capped P l u f' (hNorm r hr)
    rw [hConv n le_rfl g]
    have hInt : (∫ r in (0 : ℝ)..(n : ℝ), E r * m f r) =
        ∫ r in (0 : ℝ)..(n : ℝ), E r * ∫ w,
          if r.toNNReal < scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T w
            then f (w.val r.toNNReal) else 0 ∂P := by
      apply intervalIntegral.integral_congr
      intro r hr
      dsimp only
      have hrle : r ≤ (n : ℝ) := ((uIcc_of_le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)) ▸ hr).2
      rw [hConv r hrle f]
    rw [hInt]
    simpa only [E,NNReal.coe_natCast,Real.toNNReal_natCast] using h
  have hInt : IntegrableOn (fun r => E r * m f r) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0).mul_bdd
      (measurable_scalarPathCompactKilledMean P l u hf).aestronglyMeasurable
      (ae_of_all _ (norm_scalarPathCompactKilledMean_le P l u hfB))
  have hLim := intervalIntegral_tendsto_integral_Ioi 0 hInt (tendsto_natCast_atTop_atTop (R := ℝ))
  have hE : Tendsto (fun n : ℕ => E n) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hRate)
    simpa only [Function.comp_def,E,neg_mul] using he
  have hGone : Tendsto (fun n : ℕ => E n * m g n) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (by simpa only [zero_mul] using hE.mul_const Cg)
    intro n
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_scalarPathCompactKilledMean_le P l u hgB n) (Real.exp_pos _).le
  have hSame : Tendsto (fun n : ℕ => E n * m g n) atTop
      (𝓝 (g x - ∫ r in Ioi (0 : ℝ), E r * m f r)) :=
    (hLim.const_sub (g x)).congr fun n => (hFin n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique hSame hGone) |>.symm

/-- The compact killed resolvent of the supplied martingale problem equals
the pinned scalar Dirichlet resolvent on smooth bounded forcing. -/
theorem SolvesDiffusionMartingaleProblem.compactKilled_laplace_eq_resolvent
    {I : Set ℝ} {a b f : ℝ → ℝ} {P : Measure RealPath} [IsProbabilityMeasure P]
    (hMP : SolvesDiffusionMartingaleProblem I a b P) (R : ScalarDiffusionRegularOn a b I)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (hf : ContDiff ℝ ∞ f)
    (Cf : ℝ) (hfB : ∀ y, ‖f y‖ ≤ Cf)
    {A l u C x rate : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate) (hx : x ∈ Ioo l u)
    (hInit : ∀ᵐ w ∂P, w.val 0 = x) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-rate*r)*scalarPathCompactKilledMean P l u f r) =
      R.compactDirichletResolvent hAl hlu huC hseg hRate f hf.continuous.continuousOn x := by
  obtain ⟨g,hg,hgComp,hgSupp,hgEq,hgl,hgu⟩ :=
    exists_compactSmoothDirichletTest R hAl hlu huC hseg hRate ha hb hf.contDiffOn
  obtain ⟨B,hB⟩ := hgComp.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hgB (y : ℝ) : ‖g y‖ ≤ max B 0 := by
    by_cases hy : y ∈ tsupport g
    · exact (hB y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
      exact le_max_right _ _
  rw [hMP.compactDirichlet_laplace R.isOpen ha.continuousOn hb.continuousOn hx hInit hRate
    hg hgComp hgSupp hf.continuous Cf (max B 0) hfB hgB hgEq hgl hgu]
  obtain ⟨hv,hvEq,hvl,hvu⟩ := R.compactDirichletResolvent_spec hAl hlu huC hseg hRate f
    hf.continuous.continuousOn
  have hSecond : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have hG (y : ℝ) (hy : y ∈ Icc l u) : rate*g y-scalarDiffusionGenerator a b g y = f y := by
    simpa only [diffusionGenerator,scalarDiffusionGenerator,hSecond]
      using hgEq y hy
  exact R.compact_dirichlet_poisson_unique hAl hlu huC hseg hRate
    (hg.of_le (by simp)).contDiffOn hv hG hvEq hgl hgu hvl hvu (Ioo_subset_Icc_self hx)

end MatrixBMDrift
