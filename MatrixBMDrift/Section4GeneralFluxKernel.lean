module

public import MatrixBMDrift.Section4GeneralFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularDensity
public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw

/-! General canonical-density adapters for the actual lifetime-killed scalar
transition. All starts use one checked jointly measurable density. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {E : ScalarInteriorExhaustion (Ioi 0) (1 : ℝ)}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b (Ioi 0))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull zero_lt_one hk

/-- The canonical real killed density, extended by zero outside positive
starts, positive terminal points, and positive time. -/
def section4ActualKilledNN (t : Time) (x y : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ 0 < x ∧ 0 < y then ENNReal.ofReal (p t x y) else 0

local notation "d" => section4ActualKilledNN F R hNull hk

theorem section4ActualKilledNN_of_pos {t : Time} {x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    d t x y = ENNReal.ofReal (p t x y) := ite_eq_left ⟨ht,hx,hy⟩

theorem measurable_section4ActualKilledNN
    (t : Time) : Measurable (Function.uncurry (d t)) := by
  by_cases ht : 0 < t
  · let A : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
    have hA : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioi
    let f (q : A) : (Ioi (0 : ℝ) × {s : Time // 0 < s}) × ℝ :=
      ((⟨q.val.1, q.property.1⟩, ⟨t, ht⟩), q.val.2)
    have hf : Measurable f :=
      (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk measurable_const).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have hp := actualLifetimeRegularDensity_measurable F R hNull zero_lt_one hk
    have hd : Measurable (fun z : A => ENNReal.ofReal
        (p t z.val.1 z.val.2)) := (hp.comp hf).ennreal_ofReal
    have he : Function.uncurry (d t) = fun q =>
        if h : q ∈ A then (fun z : A => ENNReal.ofReal
          (p t z.val.1 z.val.2)) ⟨q, h⟩ else 0 := by
      funext q
      simp only [Function.uncurry, section4ActualKilledNN, ht, true_and, A, mem_prod, mem_Ioi,
        dite_eq_ite]
    rw [he]
    exact hd.dite measurable_const hA
  · have he : Function.uncurry (d t) = fun _ => 0 := by
      funext q
      simp [Function.uncurry, section4ActualKilledNN, ht]
    exact he ▸ measurable_const

theorem continuousOn_section4ActualKilledNN_start {y : ℝ} {t : Time} (ht : 0 < t) (hy : 0 < y) :
    ContinuousOn (fun x => d t x y) (Ioi 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := actualLifetimeRegularDensity_continuous F R hNull zero_lt_one hk
  let f (x : Ioi (0 : ℝ)) : (Ioi (0 : ℝ) × {s : Time // 0 < s}) × Ioi (0 : ℝ) :=
    ((x, ⟨t, ht⟩), ⟨y, hy⟩)
  have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
  refine (ENNReal.continuous_ofReal.comp (h.comp hf)).congr (fun x => ?_)
  exact (section4ActualKilledNN_of_pos F R hNull hk ht x.property hy).symm

theorem section4ActualKilledKernel_small_time (x : Ioi (0 : ℝ))
    {A : Set ℝ} (ho : IsOpen A) (hxA : x.val ∈ A) :
    Tendsto (fun t : Time => F.realTimeKernel R t x.val A) (𝓝 0) (𝓝 1) := by
  let X := F.interior x
  have hK0 (t : Time) : F.realTimeKernel R t x.val = X.killedLaw t :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.property
  simp_rw [hK0]
  let S (s : Time) := {ω | X.path s ω ∈ A ∧ (s : WithTop Time) < X.lifetime ω}
  have hm (s : Time) : MeasurableSet (S s) :=
    (((X.path_adapted s).mono (ℱ.le s)).measurable ho.measurableSet).inter
      (ℱ.le s _ (X.survival_measurableSet s))
  have hK (s : Time) : X.killedLaw s A = P (S s) := by
    have hp := ((X.path_adapted s).mono (ℱ.le s)).measurable
    rw [ScalarInteriorFamily.killedLaw, Measure.map_apply hp ho.measurableSet,
      Measure.restrict_apply (hp ho.measurableSet)]
    rfl
  simp_rw [hK, ← lintegral_indicator_one (hm _)]
  simpa only [lintegral_const, measure_univ, mul_one] using
    (tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝 (0 : Time))
      (F := fun s ω => (S s).indicator (1 : Ω → ℝ≥0∞) ω)
      (f := fun _ => 1) (fun _ => 1)
      (Eventually.of_forall fun s => measurable_const.indicator (hm s))
      (Eventually.of_forall fun s => ae_of_all _ fun ω => by
        by_cases hω : ω ∈ S s <;> simp [hω])
      (by simp)
      (by
        filter_upwards [X.path_continuousAt_before_lifetime] with ω hcont
        have ha : ∀ᶠ s : Time in 𝓝 0, X.path s ω ∈ A :=
          (hcont 0 (by simpa only [WithTop.coe_zero] using X.lifetime_pos ω)).eventually
            (ho.mem_nhds (show X.path 0 ω ∈ A from (X.path_initial ω).symm ▸ hxA))
        have hl : ∀ᶠ s : Time in 𝓝 0, (s : WithTop Time) < X.lifetime ω := by
          by_cases htop : X.lifetime ω = ⊤
          · exact Eventually.of_forall fun _ => htop ▸ WithTop.coe_lt_top _
          · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
            have hrpos : 0 < r := by
              have hp := X.lifetime_pos ω
              rw [← hr, ← WithTop.coe_zero] at hp
              exact WithTop.coe_lt_coe.mp hp
            filter_upwards [Iio_mem_nhds hrpos] with s hs
            rw [← hr]
            exact WithTop.coe_lt_coe.mpr hs
        apply tendsto_const_nhds.congr'
        filter_upwards [ha, hl] with s hs ht
        simp only [indicator_of_mem (show ω ∈ S s from ⟨hs, ht⟩), Pi.one_apply]))


/-- The full canonical lifetime-killed kernel has its exact density on the
positive half-line, with no endpoint mass. -/
theorem section4ActualKilledKernel_density (x : Ioi (0 : ℝ)) {t : Time} (ht : 0 < t) :
    HasDensityOn (F.realTimeKernel R t x.val) volume (Ioi 0) (p t x.val) := by
  have hP := actualLifetimeRegularDensity_properties F R hNull zero_lt_one hk ht
  have hm : Measurable (p t x.val) :=
    (actualLifetimeRegularDensity_measurable F R hNull zero_lt_one hk).comp
      ((measurable_const (a := (x,(⟨t,ht⟩ : {t : Time // 0 < t})))).prodMk measurable_id)
  have hK : F.realTimeKernel R t x.val = F.kernel R (x,t) :=
    F.realStartKernel_apply_of_mem R (x.val,t) x.property
  have hRestr : (F.kernel R (x,t)).restrict (Ioi 0) = F.kernel R (x,t) := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact F.kernel_compl_eq_zero R x t
  refine ⟨hm.aemeasurable,ae_of_all _ (hP.2.1 x),?_⟩
  rw [hK,← hRestr,(hP.1 x).2,restrict_withDensity measurableSet_Ioi]
  rfl

theorem lintegral_section4ActualKilledKernel {x : ℝ} {t : Time} (ht : 0 < t) (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂(F.realTimeKernel R) t x) =
      ∫⁻ y in Ioi 0, d t x y * f y := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let h := section4ActualKilledKernel_density F R hNull hk ⟨x, hx⟩ ht
  have hD : AEMeasurable (fun y => ENNReal.ofReal (p t x y)) μ :=
    h.1.ennreal_ofReal
  rw [h.2.2, densityOn, lintegral_withDensity_eq_lintegral_mul₀' hD hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  simp only [Pi.mul_apply, section4ActualKilledNN_of_pos F R hNull hk ht hx hy, mul_comm]

theorem section4ActualKilledKernel_setLIntegral {x : ℝ} {t : Time} (ht : 0 < t) (hx : 0 < x)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Ioi 0) :
    (F.realTimeKernel R) t x A = ∫⁻ y in A, d t x y := by
  have hi : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, lintegral_section4ActualKilledKernel F R hNull hk ht hx hi]
  have heq : (fun y => d t x y * A.indicator 1 y) =
      A.indicator (d t x) := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [heq, lintegral_indicator hA, Measure.restrict_restrict_of_subset hAI]

include hNull in
theorem section4ActualKilledKernel_bind {x : ℝ} (hx : 0 < x) (s t : Time) :
    (F.realTimeKernel R) (s+t) x = ((F.realTimeKernel R) s x).bind
      ((F.realTimeKernel R) t) := by
  let X : Ioi (0 : ℝ) := ⟨x, hx⟩
  have h (r : Time) : F.realTimeKernel R r x = F.kernel R (X,r) :=
    F.realStartKernel_apply_of_mem R (x,r) hx
  rw [h, h s]
  exact F.chapman_kolmogorov R (fun N _ hN => hNull N hN) X s t

theorem lintegral_section4ActualKilledNN_comp {x : ℝ} (hx : 0 < x) {s t : Time} (hs : 0 < s) (ht : 0 < t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y in Ioi 0, d (s+t) x y * w y) =
      ∫⁻ z in Ioi 0, d s x z *
        (∫⁻ y in Ioi 0, d t z y * w y) := by
  let K := (F.realTimeKernel R)
  have hm := ((F.realTimeKernel R) t).measurable
  rw [← lintegral_section4ActualKilledKernel F R hNull hk (add_pos hs ht) hx hw,
    section4ActualKilledKernel_bind F R hNull hx, Measure.lintegral_bind hm.aemeasurable hw.aemeasurable,
    lintegral_section4ActualKilledKernel F R hNull hk hs hx hw.lintegral_kernel]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
  rw [lintegral_section4ActualKilledKernel F R hNull hk ht hz hw]

theorem section4ActualKilledNN_small_time {x : ℝ} (hx : 0 < x)
    {A : Set ℝ} (ho : IsOpen A) (hxA : x ∈ A) (hAI : A ⊆ Ioi 0) :
    Tendsto (fun s : Time => ∫⁻ y in A, d s x y)
      (𝓝[>] (0 : Time)) (𝓝 1) := by
  let X : Ioi (0 : ℝ) := ⟨x,hx⟩
  have hSmall := (section4ActualKilledKernel_small_time F R X ho hxA).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : Time) ≤ 𝓝 0)
  apply hSmall.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : Time))] with t ht
  exact section4ActualKilledKernel_setLIntegral F R hNull hk ht hx ho.measurableSet hAI

/-- A conservative actual primal lifetime path has the same real closed
lower tail before and after physical absorption. -/
theorem section4ActualAbsorbed_Iic_eq_killed_of_alive (x : Ioi (0 : ℝ))
    (hAlive : ∀ᵐ ω ∂P, (F.interior x).lifetime ω = ⊤) (y : ℝ) (t : Time) :
    (F.interior x).absorbedLaw t (Iic (y : EReal)) = F.kernel R (x,t) (Iic y) := by
  let X := F.interior x
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp (measurable_const.prodMk measurable_id)
  have hp := ((X.path_adapted t).mono (ℱ.le t)).measurable
  rw [ScalarInteriorFamily.absorbedLaw, Measure.map_apply hm measurableSet_Iic,
    F.kernel_apply, ScalarInteriorFamily.killedLaw, Measure.map_apply hp measurableSet_Iic,
    Measure.restrict_apply (hp measurableSet_Iic)]
  apply measure_congr
  filter_upwards [hAlive] with ω hω
  simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
  rw [ScalarInteriorFamily.absorbedPath, hω]
  simp only [WithTop.coe_lt_top, ite_true, EReal.coe_le_coe_iff, and_true]

/-- Above a positive threshold, physical absorption at zero contributes no
mass, so an absorbed upper tail is precisely the killed upper tail. -/
theorem section4ActualAbsorbed_Ici_eq_killed_of_zero_endpoint (x : Ioi (0 : ℝ))
    (hEnd : ∀ᵐ ω ∂P, ∀ L : Time,
      (F.interior x).lifetime ω = (L : WithTop Time) → (F.interior x).endpoint ω = 0)
    {z : ℝ} (hz : 0 < z) (t : Time) :
    (F.interior x).absorbedLaw t (Ici (z : EReal)) = F.kernel R (x,t) (Ici z) := by
  let X := F.interior x
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp (measurable_const.prodMk measurable_id)
  have hp := ((X.path_adapted t).mono (ℱ.le t)).measurable
  rw [ScalarInteriorFamily.absorbedLaw, Measure.map_apply hm measurableSet_Ici,
    F.kernel_apply, ScalarInteriorFamily.killedLaw, Measure.map_apply hp measurableSet_Ici,
    Measure.restrict_apply (hp measurableSet_Ici)]
  apply measure_congr
  filter_upwards [hEnd] with ω he
  apply propext
  change ((z : EReal) ≤ X.absorbedPath t ω) ↔
    z ≤ X.path t ω ∧ (t : WithTop Time) < X.lifetime ω
  by_cases ht : (t : WithTop Time) < X.lifetime ω
  · rw [ScalarInteriorFamily.absorbedPath, ite_eq_left ht, EReal.coe_le_coe_iff, and_iff_left ht]
  · obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
    have hzE : (0 : EReal) < (z : EReal) := by exact_mod_cast hz
    rw [ScalarInteriorFamily.absorbedPath, ite_eq_right ht, he L hL.symm]
    simp only [hzE.not_ge, ht, and_false]

end MatrixBMDrift
