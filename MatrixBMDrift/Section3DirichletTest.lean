module

public import MatrixBMDrift.DiffusionMartingaleCutoffs
public import InterlacingDiffusions.Analysis.CompactDirichletResolvent

 

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology
open InterlacingDiffusions

namespace MatrixBMDrift

private theorem contDiffOn_of_scalar_poisson {J : Set ℝ} (hJ : IsOpen J)
    {a b f v : ℝ → ℝ} {rate : ℝ} (ha : ContDiffOn ℝ ∞ a J) (hb : ContDiffOn ℝ ∞ b J)
    (hf : ContDiffOn ℝ ∞ f J) (ha0 : ∀ x ∈ J, a x ≠ 0) (hv : ContDiffOn ℝ 2 v J)
    (hEq : ∀ x ∈ J, scalarDiffusionGenerator a b v x = rate*v x-f x) : ContDiffOn ℝ ∞ v J := by
  have hv1 : ContDiffOn ℝ 1 (deriv v) J := hv.deriv_of_isOpen hJ (by norm_num)
  have hsecond : EqOn (deriv (deriv v)) (fun x => (rate*v x-f x-b x*deriv v x)/a x) J := by
    intro x hx
    apply (eq_div_iff (ha0 x hx)).mpr
    unfold scalarDiffusionGenerator at hEq
    linarith only [hEq x hx]
  have hs (m : ℕ) : ContDiffOn ℝ m v J ∧ ContDiffOn ℝ m (deriv v) J := by
    induction m with
    | zero => exact ⟨hv.of_le (by norm_num),hv1.of_le (by norm_num)⟩
    | succ m ih =>
      have hd : ContDiffOn ℝ m (deriv (deriv v)) J := by
        apply ContDiffOn.congr _ hsecond
        exact (((contDiffOn_const.mul ih.1).sub (contDiffOn_infty.mp hf m)).sub
          ((contDiffOn_infty.mp hb m).mul ih.2)).div (contDiffOn_infty.mp ha m) ha0
      simp only [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hJ]
      exact ⟨⟨hv.differentiableOn (by norm_num),by simp,ih.2⟩,
        ⟨hv1.differentiableOn (by norm_num),by simp,hd⟩⟩
  exact contDiffOn_infty.mpr fun m => (hs m).1

/-- Construct the compact Dirichlet solution with the Poisson equation
on a larger open neighbourhood, where smooth data give a smooth solution. -/
theorem exists_smooth_compact_dirichlet_poisson
    {a b f : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A l u C rate : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (hf : ContDiffOn ℝ ∞ f I) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ ∞ v (Ioo A C) ∧
      (∀ x ∈ Ioo A C, scalarDiffusionGenerator a b v x = rate*v x-f x) ∧ v l = 0 ∧ v u = 0 := by
  have hAC := hAl.trans (hlu.trans huC)
  have hlI : l ∈ I := hseg ⟨hAl.le,(hlu.trans huC).le⟩
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  obtain ⟨Y,hY0,hY,_,_⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg (f := fun _ => 0) continuousOn_const (1,0)
  obtain ⟨Z,hZ0,hZ,_,_⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg (f := fun _ => 0) continuousOn_const (0,1)
  obtain ⟨P,_,hP,_,_⟩ := R.exists_poisson_flux_ivp hlI (by norm_num : (0 : ℝ) < 1)
    hAC hseg hf.continuousOn (0,0)
  obtain ⟨α,hα⟩ := R.poissonFlux_boundary_surjective hlI (by norm_num)
    hAl hlu huC hseg hRate hY0 hZ0 hY hZ ((P l).1,(P u).1)
  let H (x : ℝ) := P x-α.1 • Y x-α.2 • Z x
  have hH : IsScalarPoissonFluxSolution a b l 1 rate f A C H :=
    poissonFlux_subtract_homogeneous hP hY hZ α.1 α.2
  obtain ⟨hC,hEq⟩ := R.poisson_of_flux hlI (by norm_num : (0 : ℝ) < 1) hseg hf.continuousOn H hH
  refine ⟨fun x => (H x).1, contDiffOn_of_scalar_poisson isOpen_Ioo (ha.mono hJI)
    (hb.mono hJI) (hf.mono hJI) (fun x hx => (R.positive x (hJI hx)).ne') hC hEq, hEq, ?_, ?_⟩
  · have h := congrArg Prod.fst hα
    change α.1*(Y l).1+α.2*(Z l).1 = (P l).1 at h
    change (P l).1-α.1*(Y l).1-α.2*(Z l).1 = 0
    linarith only [h]
  · have h := congrArg Prod.snd hα
    change α.1*(Y u).1+α.2*(Z u).1 = (P u).1 at h
    change (P u).1-α.1*(Y u).1-α.2*(Z u).1 = 0
    linarith only [h]

/-- A smooth solution near a closed interval has a globally smooth
compact representative with the same germs throughout the interval. -/
private theorem exists_compactSmoothTest_of_Ioo {A l u C : ℝ} {v : ℝ → ℝ}
    (hAl : A < l) (hlu : l ≤ u) (huC : u < C) (hv : ContDiffOn ℝ ∞ v (Ioo A C)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo A C ∧
      ∀ x ∈ Icc l u, g =ᶠ[𝓝 x] v := by
  let c := (l+u)/2
  let r := (u-l)/2
  let d := min (l-A) (C-u)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hd : 0 < d := lt_min (sub_pos.mpr hAl) (sub_pos.mpr huC)
  let χ : ContDiffBump c := ⟨r+d/4,r+d/2,by linarith,by linarith⟩
  have hs : tsupport χ ⊆ Ioo A C := by
    rw [χ.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    change c-(r+d/2) ≤ x ∧ x ≤ c+(r+d/2) at hx
    have hl := hx.1
    have hu := hx.2
    dsimp [c,r] at hl hu
    exact ⟨by linarith [min_le_left (l-A) (C-u)],by linarith [min_le_right (l-A) (C-u)]⟩
  let g (x : ℝ) := χ x * v x
  have hg : tsupport g ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun x => ?_), χ.hasCompactSupport.mul_right, hg.trans hs, ?_⟩
  · by_cases hx : x ∈ Ioo A C
    · exact χ.contDiff.contDiffAt.mul ((hv x hx).contDiffAt (isOpen_Ioo.mem_nhds hx))
    · have hnb : (tsupport χ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds (fun h => hx (hs h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hnb] with y hy
      exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds _
  · intro x hx
    have hχ := χ.eventuallyEq_one_of_mem_ball (x := x) (by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change -(r+d/4) < x-c ∧ x-c < r+d/4
      dsimp [r,c]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    filter_upwards [hχ] with y hy
    change χ y = 1 at hy
    simp only [g,hy,one_mul]

/-- A compact smooth generator test realizes the Dirichlet resolvent
identity and both zero boundary values on the chosen compact interval. -/
theorem exists_compactSmoothDirichletTest
    {a b f : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A l u C rate : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I) (hf : ContDiffOn ℝ ∞ f I) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ I ∧
      (∀ x ∈ Icc l u, rate*g x - diffusionGenerator a b g x = f x) ∧ g l = 0 ∧ g u = 0 := by
  obtain ⟨v,hv,hEq,hvl,hvu⟩ := exists_smooth_compact_dirichlet_poisson R hAl hlu huC hseg hRate ha hb hf
  obtain ⟨g,hg,hcomp,hs,hLocal⟩ := exists_compactSmoothTest_of_Ioo hAl hlu.le huC hv
  refine ⟨g,hg,hcomp,hs.trans (Ioo_subset_Icc_self.trans hseg),?_,
    (hLocal l ⟨le_rfl,hlu.le⟩).eq_of_nhds.trans hvl,
    (hLocal u ⟨hlu.le,le_rfl⟩).eq_of_nhds.trans hvu⟩
  intro x hx
  have he := hLocal x hx
  unfold diffusionGenerator
  rw [he.eq_of_nhds,he.iteratedDeriv_eq 2,he.deriv_eq,iteratedDeriv_succ,iteratedDeriv_one]
  have h := hEq x ⟨hAl.trans_le hx.1,hx.2.trans_lt huC⟩
  unfold scalarDiffusionGenerator at h
  linarith only [h]

end MatrixBMDrift
