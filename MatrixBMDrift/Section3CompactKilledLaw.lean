module

public import MatrixBMDrift.Section3DirichletLaplace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EdgeScalarCompactKernel
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification

/-! The actual compact killed transition of the supplied scalar martingale problem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

/-- Survival within the open compact stage at every time in the observed prefix. -/
def scalarPathCompactSurvival (l u : ℝ) (t : Time) : Set RealPath :=
  {w | ∀ s ≤ t, w.val s ∈ Ioo l u}

theorem scalarPathCompactSurvival_eq_capped {l u : ℝ} {t T : Time} (ht : t < T) :
    scalarPathCompactSurvival l u t =
      {w | t < scalarInteriorExit (fun s (w : RealPath) => w.val s) l u T w} := by
  ext w
  exact (scalarInteriorExit_survives_iff (fun s (w : RealPath) => w.val s) l u ht w w.property).symm

theorem measurableSet_scalarPathCompactSurvival (l u : ℝ) (t : Time) :
    MeasurableSet (scalarPathCompactSurvival l u t) := by
  rw [scalarPathCompactSurvival_eq_capped (lt_add_one t)]
  exact measurableSet_lt measurable_const (measurable_scalarPath_compactExit l u (t+1))

/-- The observed terminal law of paths surviving the compact killing interval. -/
def scalarPathCompactKilledLaw (P : Measure RealPath) (l u : ℝ) (t : Time) : Measure ℝ :=
  (P.restrict (scalarPathCompactSurvival l u t)).map (fun w => w.val t)

instance (P : Measure RealPath) [IsFiniteMeasure P] (l u : ℝ) (t : Time) :
    IsFiniteMeasure (scalarPathCompactKilledLaw P l u t) :=
  Measure.isFiniteMeasure_map _ _

theorem ae_mem_scalarPathCompactKilledLaw (P : Measure RealPath) (l u : ℝ) (t : Time) :
    ∀ᵐ y ∂scalarPathCompactKilledLaw P l u t, y ∈ Ioo l u := by
  have hm : Measurable (fun w : RealPath => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  unfold scalarPathCompactKilledLaw
  apply (ae_map_iff hm.aemeasurable (show MeasurableSet (Ioo l u) from measurableSet_Ioo)).mpr
  exact (ae_restrict_mem (measurableSet_scalarPathCompactSurvival l u t)).mono fun _ h => h t le_rfl

theorem scalarPathCompactKilledMean_eq_integral (P : Measure RealPath) (l u : ℝ)
    (f : ℝ →ᵇ ℝ) (r : ℝ) :
    scalarPathCompactKilledMean P l u f r =
      ∫ y, f y ∂scalarPathCompactKilledLaw P l u r.toNNReal := by
  classical
  have hm : Measurable (fun w : RealPath => w.val r.toNNReal) :=
    (measurable_pi_apply r.toNNReal).comp measurable_subtype_coe
  rw [scalarPathCompactKilledLaw, integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_indicator (measurableSet_scalarPathCompactSurvival l u r.toNNReal)]
  rfl

/-- Right continuity of strict killed expectations, including a time when
some paths exit. At such a time the path is already excluded. -/
theorem scalarPathCompactKilledMean_rightContinuous (P : Measure RealPath) [IsFiniteMeasure P]
    (l u : ℝ) (f : ℝ →ᵇ ℝ) (r : ℝ) :
    Tendsto (scalarPathCompactKilledMean P l u f) (𝓝[>] r)
      (𝓝 (scalarPathCompactKilledMean P l u f r)) := by
  let T := r.toNNReal+1
  let X (s : Time) (w : RealPath) := w.val s
  let τ := scalarInteriorExit X l u T
  let q (s : ℝ) := ∫ y, f y ∂(P.restrict {w | (s.toNNReal : WithTop Time) < (τ w : WithTop Time)}).map
    (X s.toNNReal)
  have hMeas (s : Time) : MeasurableSet {w | (s : WithTop Time) < (τ w : WithTop Time)} := by
    simpa only [WithTop.coe_lt_coe] using
      measurableSet_lt (measurable_const (a := s)) (measurable_scalarPath_compactExit l u T)
  have hq : Tendsto q (𝓝[>] r) (𝓝 (q r)) := by
    exact integral_killedMeasure_rightContinuous (fun w => (τ w : WithTop Time)) X f hMeas
      (fun s => (measurable_pi_apply s).comp measurable_subtype_coe)
      (Eventually.of_forall fun w s _ => w.property.continuousAt) r
  have he {s : ℝ} (hs : s.toNNReal < T) : scalarPathCompactKilledMean P l u f s = q s := by
    rw [scalarPathCompactKilledMean_eq_integral, scalarPathCompactKilledLaw,
      scalarPathCompactSurvival_eq_capped hs]
    simp only [q, τ, X, WithTop.coe_lt_coe]
  have hr : r.toNNReal < T := lt_add_one _
  rw [he hr]
  apply hq.congr'
  have hn : ∀ᶠ s in 𝓝[>] r, s.toNNReal < T :=
    mem_nhdsWithin_of_mem_nhds ((continuous_real_toNNReal.tendsto r) (gt_mem_nhds hr))
  exact hn.mono fun s hs => (he hs).symm

section Comparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {I : Set ℝ} {a b : ℝ → ℝ} {Q : Measure RealPath} [IsProbabilityMeasure Q]
  {A l u C : ℝ} (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

/-- Smooth compact killed expectations agree at every positive time.
Resolvent uniqueness is applied to the actual supplied and constructed laws. -/
theorem SolvesDiffusionMartingaleProblem.compactKilled_mean_eq_kernel
    (hMP : SolvesDiffusionMartingaleProblem I a b Q)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    (hAl : A < l) (huC : u < C) (hseg : Icc A C ⊆ I)
    (x : Ioo l u) (hInit : ∀ᵐ w ∂Q, w.val 0 = x.val)
    {t : ℝ} (ht : 0 < t) (f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ ∞ f) :
    scalarPathCompactKilledMean Q l u f t = ∫ y, f y ∂F.kernel R hI (x,t.toNNReal) := by
  let p := scalarPathCompactKilledMean Q l u f
  let q (s : ℝ) := ∫ y, f y ∂F.kernel R hI (x,s.toNNReal)
  change p t = q t
  have hp : Measurable p := measurable_scalarPathCompactKilledMean Q l u f.continuous
  have hq : Measurable q :=
    (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := F.kernel R hI)).measurable.comp
      (measurable_const.prodMk continuous_real_toNNReal.measurable)
  have hpB (s : ℝ) : ‖p s‖ ≤ ‖f‖ := by
    rw [show p s = _ from scalarPathCompactKilledMean_eq_integral Q l u f s]
    apply norm_integral_boundedContinuous_le_of_mass_le_one
    have hm : Measurable (fun w : RealPath => w.val s.toNNReal) :=
      (measurable_pi_apply s.toNNReal).comp measurable_subtype_coe
    unfold scalarPathCompactKilledLaw
    rw [Measure.map_apply hm MeasurableSet.univ]
    simpa only [preimage_univ, measure_univ] using
      (Measure.restrict_le_self (μ := Q) (s := scalarPathCompactSurvival l u s.toNNReal)) univ
  have hqB (s : ℝ) : ‖q s‖ ≤ ‖f‖ :=
    norm_integral_boundedContinuous_le_of_mass_le_one _ (F.kernel_mass_le_one R hI _) f
  have hpR := scalarPathCompactKilledMean_rightContinuous Q l u f t
  have hqR : Tendsto q (𝓝[>] t) (𝓝 (q t)) := by
    unfold q
    simp_rw [F.kernel_apply]
    let L := F.horizonFamily x
    exact integral_killedMeasure_rightContinuous L.exitTime L.path f
      (fun s => ℱ.le s _ (L.survival_measurableSet s))
      (fun s => ((L.path_adapted s).mono (ℱ.le s)).measurable)
      ((L.path_continuous R x.prop.1 x.prop.2 hI).mono fun _ hw s _ => hw.continuousAt) t
  apply LifetimeScalarKernelFamily.eq_of_signed_timeIntegral_moments hp hq hpB hqB _ ht hpR hqR
  intro n
  have hRate : 0 < (n : ℝ)+1 := by positivity
  rw [show (∫ s, q s ∂scalarResolventTimeMeasure ((n : ℝ)+1)) = _ from
    F.kernel_timeIntegral_eq_compactDirichletResolvent R hI x hAl huC hseg hRate f,
    integral_scalarResolventTimeMeasure]
  exact hMP.compactKilled_laplace_eq_resolvent R ha hb hf ‖f‖ f.norm_coe_le_norm
    hAl (x.prop.1.trans x.prop.2) huC hseg hRate x.prop hInit

/-- The singleton case of smooth product-test measure identification. -/
theorem scalarMeasure_eq_of_smooth_compact_tests (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set ℝ} (hU : IsOpen U)
    (hμ : ∀ᵐ y ∂μ, y ∈ U) (hν : ∀ᵐ y ∂ν, y ∈ U)
    (hTest : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, f y ∂μ) = ∫ y, f y ∂ν) : μ = ν := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let U' : Set (Fin 1 → ℝ) := (fun y => y 0) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_apply 0)
  have he (y : ℝ) : e y 0 = y := rfl
  have hLift (ρ : Measure ℝ) (hρ : ∀ᵐ y ∂ρ, y ∈ U) : ∀ᵐ z ∂ρ.map e, z ∈ U' :=
    (ae_map_iff e.measurable.aemeasurable hU'.measurableSet).mpr (by simpa only [U', Set.mem_preimage, he] using hρ)
  have heq : μ.map e = ν.map e := by
    apply measure_eq_of_smooth_products_inside_open_infty _ _ hU' (hLift μ hμ) (hLift ν hν)
    intro low high _ _ f hf hSupp
    have hcomp : HasCompactSupport (f 0) := isCompact_Icc.of_isClosed_subset isClosed_closure (hSupp 0)
    have hprod (z : Fin 1 → ℝ) : (∏ i, f i (z i)) = f 0 (z 0) := Fin.prod_univ_one _
    have hm : Measurable (fun z : Fin 1 → ℝ => f 0 (z 0)) :=
      (hf 0).continuous.measurable.comp (measurable_pi_apply 0)
    simp_rw [hprod]
    rw [integral_map e.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable hm.aestronglyMeasurable]
    simpa only [he] using hTest (f 0) (hf 0) hcomp
  have hback (ρ : Measure ℝ) : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  rw [← hback μ, ← hback ν, heq]

/-- The constructed compact kernel is carried by the strict live interval. -/
theorem ae_mem_uncappedCompactKernel (x : Ioo l u) (t : Time) :
    ∀ᵐ y ∂F.kernel R hI (x,t), y ∈ Ioo l u := by
  obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers t
  rw [F.kernel_eq_stage_of_lt R hI x t n hn, CompactScalarKernelFamily.kernel_apply]
  let S := (F n).stopped x
  have hm : Measurable (S.path t) := ((S.adapted t).mono (ℱ.le t)).measurable
  let τ := scalarInteriorExit S.path l u (scalarInteriorHorizon n)
  have hτ := scalarInteriorExit_isStoppingTime ℱ S.path l u (scalarInteriorHorizon n)
    S.adapted S.continuous_path
  have hmτ : MeasurableSet {sample | t < τ sample} := by
    have hle : MeasurableSet {sample | τ sample ≤ t} := (ℱ.le t) _ (by
      simpa only [τ, WithTop.coe_le_coe] using hτ.measurableSet_le t)
    convert hle.compl using 1
    ext sample
    exact not_le.symm
  change ∀ᵐ y ∂(P.restrict {sample | t < τ sample}).map (S.path t), y ∈ Ioo l u
  apply (ae_map_iff hm.aemeasurable (show MeasurableSet (Ioo l u) from measurableSet_Ioo)).mpr
  filter_upwards [ae_restrict_mem hmτ] with sample hsurv
  exact ((scalarInteriorExit_survives_iff S.path l u hn sample (S.continuous_path sample)).mp
    hsurv) t le_rfl

/-- The original supplied compact killed law equals the constructed
compact kernel at every positive time. -/
theorem SolvesDiffusionMartingaleProblem.compactKilledLaw_eq_kernel
    (hMP : SolvesDiffusionMartingaleProblem I a b Q)
    (ha : ContDiffOn ℝ ∞ a I) (hb : ContDiffOn ℝ ∞ b I)
    (hAl : A < l) (huC : u < C) (hseg : Icc A C ⊆ I)
    (x : Ioo l u) (hInit : ∀ᵐ w ∂Q, w.val 0 = x.val)
    {t : Time} (ht : 0 < t) : scalarPathCompactKilledLaw Q l u t = F.kernel R hI (x,t) := by
  let : IsFiniteKernel (F.kernel R hI) := F.kernel_finite R hI
  apply scalarMeasure_eq_of_smooth_compact_tests _ _ isOpen_Ioo
    (ae_mem_scalarPathCompactKilledLaw Q l u t) (ae_mem_uncappedCompactKernel F R hI x t)
  intro f hf hcomp
  let g : C_c(ℝ, ℝ) := ⟨⟨f, hf.continuous⟩,hcomp⟩
  have he := hMP.compactKilled_mean_eq_kernel F R hI ha hb hAl huC hseg x hInit
    (show (0 : ℝ) < t from ht) g.toBoundedContinuousFunction hf
  rwa [scalarPathCompactKilledMean_eq_integral, Real.toNNReal_coe] at he

end Comparison
end MatrixBMDrift
