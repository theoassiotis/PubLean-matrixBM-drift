module

public import MatrixBMDrift.BesqPrimalLifetime
public import MatrixBMDrift.DualTailTransfer
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerMixedSiegmund

/-! The scalar killed-dual eigenintegral in Section 4 for the actual
wide-sense squared-Bessel diffusion and its absorbed dual. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift

private theorem lintegral_wideBesq_besselRatio {ν rate θ x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hθ : 0 ≤ θ) (hx : 0 ≤ x) {t : Time} (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (besselPhi ν rate y / besselPhi ν θ y)
      ∂(wideBesqMarkovSemigroup ν θ hν hθ).kernel t x) =
        ENNReal.ofReal (Real.exp ((rate - θ) * (t : ℝ))) *
          ENNReal.ofReal (besselPhi ν rate x / besselPhi ν θ x) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let V := besselPhi ν θ
  let U := besselPhi ν rate
  let q := fun y => U y / V y
  let factor := Real.exp (-θ * (t : ℝ)) / V x
  have hV0 := besselPhi_pos hν hθ hx
  have hf : 0 ≤ factor := div_nonneg (Real.exp_pos _).le hV0.le
  have hq : Measurable q := ((contDiff_besselPhi hν rate).continuous.measurable).div
    (contDiff_besselPhi hν θ).continuous.measurable
  rw [(wideBesqMarkovSemigroup_hasDensity hν hθ hx t ht).2.2, densityOn,
    lintegral_withDensity_eq_lintegral_mul μ (continuous_wideBesqDensity hν θ t x).measurable.ennreal_ofReal
      hq.ennreal_ofReal]
  have hm : Measurable (fun y => ENNReal.ofReal (besqDensity ν t x y) * ENNReal.ofReal (U y)) :=
    (continuous_besqDensity hν t x).measurable.ennreal_ofReal.mul
      (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  calc
    _ = ∫⁻ y, ENNReal.ofReal factor *
        (ENNReal.ofReal (besqDensity ν t x y) * ENNReal.ofReal (U y)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
      have hv0 := besselPhi_pos hν hθ hy.le
      have hp0 := (besqDensity_pos hν hx hy t ht).le
      have hwide := (wideBesqDensity_pos hν hθ hx hy t ht).le
      change ENNReal.ofReal (wideBesqDensity ν θ t x y) * ENNReal.ofReal (q y) = _
      rw [← ENNReal.ofReal_mul hwide, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hf]
      congr 1
      unfold wideBesqDensity q factor V U
      field_simp [hV0.ne', hv0.ne']
    _ = ENNReal.ofReal factor * (∫⁻ y, ENNReal.ofReal (U y) ∂(besqMarkovSemigroup ν hν).kernel t x) := by
      rw [lintegral_const_mul _ hm]
      congr 1
      change _ = ∫⁻ y, ENNReal.ofReal (U y) ∂besqTransition ν t x
      rw [besqTransition_apply_of_nonneg hν hx t ht, densityOn,
        lintegral_withDensity_eq_lintegral_mul μ (continuous_besqDensity hν t x).measurable.ennreal_ofReal
          (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal]
      rfl
    _ = _ := by
      rw [lintegral_besqMarkovSemigroup_besselPhi hν hrate hx t,
        ← ENNReal.ofReal_mul hf, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp [factor, U, V]
      rw [sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
      ring

private theorem killedLaw_tendsto_one_on_open {a b : ℝ → ℝ} {x : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    {A : Set ℝ} (ho : IsOpen A) (hxA : x ∈ A) :
    Tendsto (fun t : Time => X.killedLaw t A) (𝓝 0) (𝓝 1) := by
  let P := constructedScalarMeasure
  let S (s : Time) := {ω | X.path s ω ∈ A ∧ (s : WithTop Time) < X.lifetime ω}
  have hm (s : Time) : MeasurableSet (S s) :=
    (((X.path_adapted s).mono (constructedScalarFiltration.le s)).measurable ho.measurableSet).inter
      (constructedScalarFiltration.le s _ (X.survival_measurableSet s))
  have hK (s : Time) : X.killedLaw s A = P (S s) := by
    have hp := ((X.path_adapted s).mono (constructedScalarFiltration.le s)).measurable
    rw [ScalarInteriorFamily.killedLaw, Measure.map_apply hp ho.measurableSet,
      Measure.restrict_apply (hp ho.measurableSet)]
    rfl
  simp_rw [hK, ← lintegral_indicator_one (hm _)]
  simpa only [lintegral_const, measure_univ, mul_one] using
    (tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝 (0 : Time))
      (F := fun s ω => (S s).indicator (1 : ConstructedScalarSample → ℝ≥0∞) ω)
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

private theorem absorbedLaw_Ici_eq_killedLaw_of_zero_endpoint {a b : ℝ → ℝ} {x z : ℝ}
    {E : ScalarInteriorExhaustion (Ioi 0) x} (X : ConstructedBesqInteriorFamily a b E)
    (hEnd : ∀ᵐ ω ∂constructedScalarMeasure, ∀ L : Time,
      X.lifetime ω = (L : WithTop Time) → X.endpoint ω = 0)
    (hz : 0 < z) (t : Time) :
    X.absorbedLaw t (Ici (z : EReal)) = X.killedLaw t (Ici z) := by
  have hm : Measurable (X.absorbedPath t) :=
    X.absorbedPath_jointlyMeasurable.comp (measurable_const.prodMk measurable_id)
  have hp := ((X.path_adapted t).mono (constructedScalarFiltration.le t)).measurable
  rw [ScalarInteriorFamily.absorbedLaw, Measure.map_apply hm measurableSet_Ici,
    ScalarInteriorFamily.killedLaw, Measure.map_apply hp measurableSet_Ici,
    Measure.restrict_apply (hp measurableSet_Ici)]
  apply measure_congr
  filter_upwards [hEnd] with ω he
  apply propext
  change ((z : EReal) ≤ X.absorbedPath t ω) ↔
    z ≤ X.path t ω ∧ (t : WithTop Time) < X.lifetime ω
  by_cases ht : (t : WithTop Time) < X.lifetime ω
  · rw [ScalarInteriorFamily.absorbedPath, ite_eq_left ht, EReal.coe_le_coe_iff, and_iff_left ht]
  · obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (le_of_not_gt ht))
    have hzE : (0 : EReal) < (z : EReal) := by exact_mod_cast hz
    rw [ScalarInteriorFamily.absorbedPath, ite_eq_right ht, he L hL.symm]
    simp only [hzE.not_ge, ht, and_false]

/-- The pinned absorbed Siegmund identity, expressed using the exact
wide-BESQ transition and the tail of its actual positive killed dual law. -/
theorem wideBesq_siegmund_Iic_eq_killedDual_Ici {ν θ x y : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x) (hy : 0 < y) (t : Time) :
    (wideBesqMarkovSemigroup ν θ hν hθ).kernel t x (Iic y) =
      wideBesqKilledDualKernel hν hθ t y (Ici x) := by
  let G := wideBesqDualFamily hν hθ
  let R := wideBesq_regularOn hν hθ
  have h1 : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
  have hNull (N : Set ConstructedScalarSample) (_ : MeasurableSet N)
      (hN : constructedScalarMeasure N = 0) : MeasurableSet[constructedScalarFiltration 0] N :=
    constructedScalarFiltration_null_initial N hN
  let F := wideBesqPrimalLifetimeFamily hν hθ
  let xx : Ioi (0 : ℝ) := ⟨x, hx⟩
  let yy : Ioi (0 : ℝ) := ⟨y, hy⟩
  let X := F.interior xx
  let Z := G.interior yy
  have hB := entranceZeroNaturalInfinity_wideBessel hν hθ
  have hL := (hB.interlacing_nonregular_bounds R).1
  have hUN := (endpointIntegrals_eq_feller R).2.2.2.trans hB.2.2.2
  have hS := lifetime_absorbed_siegmund_of_lowerSigma_upperN_eq_top F G R h1 hNull
    zero_lt_one h1 hL hUN xx yy t
  have hAlive := wideBesqPrimalLifetimeFamily_alive hν hθ xx
  have hMarkov := hasMarkovLaw_wideBesqInteriorFamily hν hθ X hAlive
  have hMap := hMarkov.map_eq_kernel (ae_of_all _ X.path_initial) t
  have hX : X.absorbedLaw t (Iic (y : EReal)) =
      (wideBesqMarkovSemigroup ν θ hν hθ).kernel t x (Iic y) := by
    have hobs : X.absorbedPath t =ᵐ[constructedScalarMeasure]
        fun ω => (X.path t ω : EReal) := by
      filter_upwards [hAlive] with ω hω
      have hω' : X.lifetime ω = ⊤ := hω
      simp only [ScalarInteriorFamily.absorbedPath, hω', WithTop.coe_lt_top, ite_true]
    have hm := (X.path_adapted t).measurable.mono (constructedScalarFiltration.le t) le_rfl
    have hmE : Measurable (fun ω => (X.path t ω : EReal)) :=
      continuous_coe_real_ereal.measurable.comp hm
    rw [← hMap, ScalarInteriorFamily.absorbedLaw, Measure.map_congr hobs,
      Measure.map_apply hmE measurableSet_Iic,
      Measure.map_apply hm measurableSet_Iic]
    congr 1
    ext ω
    exact EReal.coe_le_coe_iff
  have hZ : Z.absorbedLaw t (Ici (x : EReal)) = wideBesqKilledDualKernel hν hθ t y (Ici x) := by
    rw [absorbedLaw_Ici_eq_killedLaw_of_zero_endpoint Z (wideBesqDual_finite_endpoint hν hθ yy) hx]
    change Z.killedLaw t (Ici x) = G.realStartKernel (wideBesqDual_regularOn hν hθ) (y,t) (Ici x)
    exact congrArg (fun μ : Measure ℝ => μ (Ici x))
      (G.realStartKernel_apply_of_mem _ (y,t) (show (y,t).1 ∈ Ioi (0 : ℝ) from hy)).symm
  have hP : (wideBesqMarkovSemigroup ν θ hν hθ).kernel t x (Iic y) ≠ ∞ := by
    let _ := (wideBesqMarkovSemigroup ν θ hν hθ).isMarkov t
    exact measure_ne_top _ _
  have hK : wideBesqKilledDualKernel hν hθ t y (Ici x) ≠ ∞ := by
    rw [← hZ]
    let _ := Z.absorbedLaw_probability t
    exact measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' hP hK).mp
  change (X.absorbedLaw t).real (Iic (y : EReal)) =
    (Z.absorbedLaw t).real (Ici (x : EReal)) at hS
  simpa only [measureReal_def, hX, hZ] using hS

private def wideBesqKilledDualNN {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (t : Time) (x y : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ 0 < x ∧ 0 < y then ENNReal.ofReal (wideBesqKilledDualDensity hν hθ t x y) else 0

private theorem wideBesqKilledDualNN_of_pos {ν θ x y : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    {t : Time} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    wideBesqKilledDualNN hν hθ t x y = ENNReal.ofReal (wideBesqKilledDualDensity hν hθ t x y) :=
  ite_eq_left ⟨ht, hx, hy⟩

private theorem measurable_wideBesqKilledDualNN {ν θ : ℝ} (hν : 0 ≤ ν) (hθ : 0 ≤ θ)
    (t : Time) : Measurable (Function.uncurry (wideBesqKilledDualNN hν hθ t)) := by
  by_cases ht : 0 < t
  · let A : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
    have hA : MeasurableSet A := measurableSet_Ioi.prod measurableSet_Ioi
    let f (q : A) : (Ioi (0 : ℝ) × {s : Time // 0 < s}) × ℝ :=
      ((⟨q.val.1, q.property.1⟩, ⟨t, ht⟩), q.val.2)
    have hf : Measurable f :=
      (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk measurable_const).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have hp := actualLifetimeRegularDensity_measurable (wideBesqDualFamily hν hθ)
      (wideBesqDual_regularOn hν hθ) constructedScalarFiltration_null_initial
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (by norm_num : (0 : ℝ) < 1/2)
    have hd : Measurable (fun z : A => ENNReal.ofReal
        (wideBesqKilledDualDensity hν hθ t z.val.1 z.val.2)) := (hp.comp hf).ennreal_ofReal
    have he : Function.uncurry (wideBesqKilledDualNN hν hθ t) = fun q =>
        if h : q ∈ A then (fun z : A => ENNReal.ofReal
          (wideBesqKilledDualDensity hν hθ t z.val.1 z.val.2)) ⟨q, h⟩ else 0 := by
      funext q
      simp only [Function.uncurry, wideBesqKilledDualNN, ht, true_and, A, mem_prod, mem_Ioi,
        dite_eq_ite]
    rw [he]
    exact hd.dite measurable_const hA
  · have he : Function.uncurry (wideBesqKilledDualNN hν hθ t) = fun _ => 0 := by
      funext q
      simp [Function.uncurry, wideBesqKilledDualNN, ht]
    exact he ▸ measurable_const

private theorem continuousOn_wideBesqKilledDualNN_start {ν θ y : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) {t : Time} (ht : 0 < t) (hy : 0 < y) :
    ContinuousOn (fun x => wideBesqKilledDualNN hν hθ t x y) (Ioi 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := actualLifetimeRegularDensity_continuous (wideBesqDualFamily hν hθ)
    (wideBesqDual_regularOn hν hθ) constructedScalarFiltration_null_initial
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (by norm_num : (0 : ℝ) < 1/2)
  let f (x : Ioi (0 : ℝ)) : (Ioi (0 : ℝ) × {s : Time // 0 < s}) × Ioi (0 : ℝ) :=
    ((x, ⟨t, ht⟩), ⟨y, hy⟩)
  have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
  refine (ENNReal.continuous_ofReal.comp (h.comp hf)).congr (fun x => ?_)
  exact (wideBesqKilledDualNN_of_pos hν hθ ht x.property hy).symm

private theorem lintegral_wideBesqKilledDualKernel {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) {t : Time} (ht : 0 < t) (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂wideBesqKilledDualKernel hν hθ t x) =
      ∫⁻ y in Ioi 0, wideBesqKilledDualNN hν hθ t x y * f y := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let h := wideBesqKilledDualKernel_density hν hθ ⟨x, hx⟩ ht
  have hD : AEMeasurable (fun y => ENNReal.ofReal (wideBesqKilledDualDensity hν hθ t x y)) μ :=
    h.1.ennreal_ofReal
  rw [h.2.2, densityOn, lintegral_withDensity_eq_lintegral_mul₀' hD hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  simp only [Pi.mul_apply, wideBesqKilledDualNN_of_pos hν hθ ht hx hy, mul_comm]

private theorem wideBesqKilledDualKernel_setLIntegral {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) {t : Time} (ht : 0 < t) (hx : 0 < x)
    {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ Ioi 0) :
    wideBesqKilledDualKernel hν hθ t x A = ∫⁻ y in A, wideBesqKilledDualNN hν hθ t x y := by
  have hi : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, lintegral_wideBesqKilledDualKernel hν hθ ht hx hi]
  have heq : (fun y => wideBesqKilledDualNN hν hθ t x y * A.indicator 1 y) =
      A.indicator (wideBesqKilledDualNN hν hθ t x) := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [heq, lintegral_indicator hA, Measure.restrict_restrict_of_subset hAI]

private theorem wideBesqKilledDualKernel_bind {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x) (s t : Time) :
    wideBesqKilledDualKernel hν hθ (s+t) x = (wideBesqKilledDualKernel hν hθ s x).bind
      (wideBesqKilledDualKernel hν hθ t) := by
  let G := wideBesqDualFamily hν hθ
  let R := wideBesqDual_regularOn hν hθ
  let X : Ioi (0 : ℝ) := ⟨x, hx⟩
  have h (r : Time) : wideBesqKilledDualKernel hν hθ r x = G.kernel R (X,r) :=
    G.realStartKernel_apply_of_mem R (x,r) hx
  rw [h, h s]
  exact G.chapman_kolmogorov R (fun N _ hN => constructedScalarFiltration_null_initial N hN) X s t

private theorem lintegral_wideBesqKilledDualNN_comp {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x) {s t : Time} (hs : 0 < s) (ht : 0 < t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y in Ioi 0, wideBesqKilledDualNN hν hθ (s+t) x y * w y) =
      ∫⁻ z in Ioi 0, wideBesqKilledDualNN hν hθ s x z *
        (∫⁻ y in Ioi 0, wideBesqKilledDualNN hν hθ t z y * w y) := by
  let K := wideBesqKilledDualKernel hν hθ
  have hm := (wideBesqKilledDualKernel hν hθ t).measurable
  rw [← lintegral_wideBesqKilledDualKernel hν hθ (add_pos hs ht) hx hw,
    wideBesqKilledDualKernel_bind hν hθ hx, Measure.lintegral_bind hm.aemeasurable hw.aemeasurable,
    lintegral_wideBesqKilledDualKernel hν hθ hs hx hw.lintegral_kernel]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
  rw [lintegral_wideBesqKilledDualKernel hν hθ ht hz hw]

private theorem wideBesqKilledDualNN_small_time {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x)
    {A : Set ℝ} (ho : IsOpen A) (hxA : x ∈ A) (hAI : A ⊆ Ioi 0) :
    Tendsto (fun s : Time => ∫⁻ y in A, wideBesqKilledDualNN hν hθ s x y)
      (𝓝[>] (0 : Time)) (𝓝 1) := by
  let G := wideBesqDualFamily hν hθ
  let X : Ioi (0 : ℝ) := ⟨x, hx⟩
  have hSmall := (killedLaw_tendsto_one_on_open (G.interior X) ho hxA).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : Time) ≤ 𝓝 0)
  apply hSmall.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : Time))] with t ht
  rw [← wideBesqKilledDualKernel_setLIntegral hν hθ ht hx ho.measurableSet hAI]
  exact (congrArg (fun μ : Measure ℝ => μ A)
    (G.realStartKernel_apply_of_mem (wideBesqDual_regularOn hν hθ) (x,t) hx)).symm

private theorem wideBesqKilledDual_speed_balance {ν θ x y : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x) (hy : 0 < y) {t : Time} (ht : 0 < t) :
    let s := scaleDensity (fun z => 2*z)
      (wideDrift (fun z => 2*z) (fun _ => 2*(ν+1)) (besselPhi ν θ))
    wideBesqKilledDualDensity hν hθ t x y * s x =
      wideBesqKilledDualDensity hν hθ t y x * s y := by
  let a : ℝ → ℝ := fun z => 2*z
  let b := wideDrift a (fun _ => 2*(ν+1)) (besselPhi ν θ)
  let R := wideBesq_regularOn hν hθ
  have hD (z : ℝ) (hz : 0 < z) :
      scalarSpeedDensity a (wideBesqDualDrift ν θ) 1 (1/2) z = scaleDensity a b z := by
    unfold wideBesqDualDrift
    simpa only [a, b, show (1 : ℝ) / ((2*1)*1) = 1/2 by norm_num,
      scalarScaleDensity_one_one] using
      R.dual_speedDensity (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
        (show z ∈ Ioi (0 : ℝ) from hz) (show (0 : ℝ) < 1 from zero_lt_one)
  have h := (actualLifetimeRegularDensity_properties (wideBesqDualFamily hν hθ)
    (wideBesqDual_regularOn hν hθ) constructedScalarFiltration_null_initial
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (by norm_num : (0 : ℝ) < 1/2) ht).2.2.2
      ⟨x, hx⟩ ⟨y, hy⟩
  change scalarSpeedDensity a (wideBesqDualDrift ν θ) 1 (1/2) x *
      wideBesqKilledDualDensity hν hθ t x y =
    scalarSpeedDensity a (wideBesqDualDrift ν θ) 1 (1/2) y *
      wideBesqKilledDualDensity hν hθ t y x at h
  rw [hD x hx, hD y hy] at h
  change wideBesqKilledDualDensity hν hθ t x y * scaleDensity a b x =
    wideBesqKilledDualDensity hν hθ t y x * scaleDensity a b y
  rw [mul_comm _ (scaleDensity a b x), mul_comm _ (scaleDensity a b y)]
  exact h

private theorem deriv_besselRatio_nonpos {ν rate θ x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hθ : 0 ≤ θ) (hrθ : rate ≤ θ) (hx : 0 < x) :
    deriv (fun y => besselPhi ν rate y / besselPhi ν θ y) x ≤ 0 := by
  let a : ℝ → ℝ := fun z => 2*z
  let b : ℝ → ℝ := fun _ => 2*(ν+1)
  let U := besselPhi ν rate
  let V := besselPhi ν θ
  let m := speedDensity a (wideDrift a b V)
  have hm (y : ℝ) (hy : 0 < y) : 0 ≤ m y :=
    inv_nonneg.mpr (mul_nonneg (by dsimp [a]; positivity) (scaleDensity_pos _ _ _).le)
  have hU (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 0 < U y := besselPhi_pos hν hrate hy.le
  have hV (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 0 < V y := besselPhi_pos hν hθ hy.le
  have hFlux := (entrance_eigenfunctionRatio_integral
    (a := a) (b := b) (u := U) (v := V)
    (by dsimp [a]; fun_prop) continuousOn_const
    (fun y hy => mul_pos (by norm_num) hy)
    ((contDiff_besselPhi hν rate).contDiffOn.of_le (by simp))
    ((contDiff_besselPhi hν θ).contDiffOn.of_le (by simp)) hU hV
    ((besselPhi_monotone hν hrate).mono (fun _ hy => hy.le))
    ((besselPhi_monotone hν hθ).mono (fun _ hy => hy.le)) hrate hθ
    (fun y _ => diffusionGenerator_besselPhi hν rate y)
    (fun y _ => diffusionGenerator_besselPhi hν θ y)
    (entranceZeroNaturalInfinity_bessel hν) hx).2.2
  have hInt : 0 ≤ ∫ y in Ioo 0 x, (U y / V y) * m y := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro y hy
    exact mul_nonneg (div_nonneg (hU y hy.1).le (hV y hy.1).le) (hm y hy.1)
  have hnegative : eigenfunctionRatioFlux a b U V x ≤ 0 :=
    hFlux ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrθ) hInt
  have hs := scaleDensity_pos a (wideDrift a b V) x
  rcases div_nonpos_iff.mp hnegative with h | h
  · exact (hs.not_ge h.2).elim
  · exact h.1

/-- The paper's scalar spectral identity for the canonical actual killed
dual of the wide BESQ transition. It holds at every positive start, with the
dual speed normalized as the literal primal scale in the determinant. -/
theorem wideBesqKilledDual_spectral_integral {ν rate θ x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hrθ : rate < θ) (hx : 0 < x) {t : Time} (ht : 0 < t) :
    let hθ := hrate.trans hrθ.le
    let w := dualEigenfunction (fun z => 2*z) (fun _ => 2*(ν+1))
      (besselPhi ν rate) (besselPhi ν θ)
    let f := fun y => wideBesqKilledDualDensity hν hθ t x y * w y
    IntegrableOn f (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), f y) = Real.exp ((rate - θ) * (t : ℝ)) * w x := by
  let I : Set ℝ := Ioi 0
  let μ : Measure ℝ := volume.restrict I
  let hθ := hrate.trans hrθ.le
  let a : ℝ → ℝ := fun z => 2*z
  let b : ℝ → ℝ := fun _ => 2*(ν+1)
  let U := besselPhi ν rate
  let V := besselPhi ν θ
  let q (y : ℝ) := U y / V y
  let scale := scaleDensity a (wideDrift a b V)
  let flux := dualEigenfunction a b U V
  let m (y : ℝ) := ENNReal.ofReal (I.piecewise scale (fun _ => 0) y)
  let w (y : ℝ) := ENNReal.ofReal (I.piecewise flux (fun _ => 0) y)
  let p := wideBesqKilledDualDensity hν hθ
  let d := wideBesqKilledDualNN hν hθ
  let c (s : Time) := ENNReal.ofReal (Real.exp ((rate - θ) * (s : ℝ)))
  let P (s : Time) (z : ℝ) := (wideBesqMarkovSemigroup ν θ hν hθ).kernel s z
  let markovKernel (s : Time) : IsMarkovKernel ((wideBesqMarkovSemigroup ν θ hν hθ).kernel s) :=
    (wideBesqMarkovSemigroup ν θ hν hθ).isMarkov s
  let markovProbability (s : Time) (z : ℝ) : IsProbabilityMeasure (P s z) :=
    (inferInstance : IsProbabilityMeasure (((wideBesqMarkovSemigroup ν θ hν hθ).kernel s) z))
  have hU := contDiff_besselPhi hν rate
  have hV := contDiff_besselPhi hν θ
  have hqMeas : Measurable q := hU.continuous.measurable.div hV.continuous.measurable
  have hq0 (y : ℝ) (hy : y ∈ I) : 0 ≤ q y :=
    div_nonneg (besselPhi_pos hν hrate hy.le).le (besselPhi_pos hν hθ hy.le).le
  have hqDiff : ContDiffOn ℝ 1 q I :=
    (hU.contDiffOn.of_le (by simp)).div (hV.contDiffOn.of_le (by simp))
      (fun y hy => (besselPhi_pos hν hθ hy.le).ne')
  have hqd (y : ℝ) (hy : y ∈ I) : HasDerivAt q (deriv q y) y :=
    ((hqDiff.differentiableOn one_ne_zero y hy).differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have hqd0 (y : ℝ) (hy : y ∈ I) : deriv q y ≤ 0 := deriv_besselRatio_nonpos hν hrate hθ hrθ.le hy
  have hmC : ContinuousOn scale I := by
    have R := wideBesq_regularOn hν hθ
    exact scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi zero_lt_one
      R.diffusion.continuousOn R.drift (fun y hy => (R.positive y hy).ne')
  have hflux (y : ℝ) : flux y = (-deriv q y) / scale y := by
    simp only [flux, dualEigenfunction, eigenfunctionRatioFlux, scale, q, neg_div]
  have hflux0 (y : ℝ) (hy : y ∈ I) : 0 ≤ flux y := by
    rw [hflux]
    exact div_nonneg (neg_nonneg.mpr (hqd0 y hy)) (scaleDensity_pos _ _ _).le
  have hfluxC : ContinuousOn flux I := by
    apply ((hqDiff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).neg.div hmC
      (fun y _ => scaleDensity_ne_zero _ _ _)).congr
    exact fun y _ => hflux y
  have hmMeas : Measurable m := (hmC.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal
  have hwMeas : Measurable w :=
    (hfluxC.measurable_piecewise continuousOn_const measurableSet_Ioi).ennreal_ofReal
  have hmIn (y : ℝ) (hy : y ∈ I) : m y = ENNReal.ofReal (scale y) := by
    change ENNReal.ofReal (I.piecewise scale (fun _ => 0) y) = _
    rw [piecewise_eq_of_mem _ _ _ hy]
  have hwIn (y : ℝ) (hy : y ∈ I) : w y = ENNReal.ofReal (flux y) := by
    change ENNReal.ofReal (I.piecewise flux (fun _ => 0) y) = _
    rw [piecewise_eq_of_mem _ _ _ hy]
  have hP (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) : P s z Iᶜ = 0 := by
    change ((wideBesqMarkovSemigroup ν θ hν hθ).kernel s z) (Ioi (0 : ℝ))ᶜ = 0
    rw [(wideBesqMarkovSemigroup_hasDensity hν hθ hz.le s hs).2.2, densityOn,
      withDensity_apply _ measurableSet_Ioi.compl, Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hSpec (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) :
      (∫⁻ y, ENNReal.ofReal (q y) ∂P s z) = c s * ENNReal.ofReal (q z) :=
    lintegral_wideBesq_besselRatio hν hrate hθ hz.le hs
  have hLim : Tendsto q atTop (𝓝 0) := by
    have hone : (0 : Time) < 1 := zero_lt_one
    refine tendsto_atTop_zero_of_antitone_eigenfunction (P := P 1) (c := Real.exp (rate - θ))
      (antitoneOn_of_deriv_nonpos (convex_Ioi _) hqDiff.continuousOn
        ((hqDiff.differentiableOn one_ne_zero).mono interior_subset)
        (fun y hy => hqd0 y (interior_subset hy)))
      hq0 (Real.exp_lt_one_iff.mpr (sub_neg.mpr hrθ)) (hP 1 hone) ?_
    intro z hz
    have h0 : 0 ≤ᵐ[P 1 z] q := by
      filter_upwards [ae_iff.mpr (hP 1 hone z hz)] with y hy
      exact hq0 y (by simpa using hy)
    have he := hSpec 1 hone z hz
    have hqAE : AEStronglyMeasurable q (P 1 z) := hqMeas.aestronglyMeasurable
    refine ⟨(lintegral_ofReal_ne_top_iff_integrable hqAE h0).mp ?_, ?_⟩
    · rw [he]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · rw [integral_eq_lintegral_of_nonneg_ae h0 hqAE, he, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hq0 z hz)]
      simp [c, (Real.exp_pos _).le]
  have hTail (z : ℝ) (hz : z ∈ I) :
      ENNReal.ofReal (q z) = ∫⁻ y in Ici z, w y * m y ∂μ := by
    have hA : Ici z ⊆ I := fun y hy => hz.trans_le hy
    rw [Measure.restrict_restrict_of_subset hA,
      ← lintegral_Ici_of_deriv_of_tendsto_zero (fun y hy => hqd y (hA hy))
        (fun y hy => hqd0 y (hA hy.le)) hLim]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with y hy
    rw [hwIn y (hA hy), hmIn y (hA hy), ← ENNReal.ofReal_mul (hflux0 y (hA hy)), hflux,
      div_mul_cancel₀ _ (scaleDensity_ne_zero _ _ _)]
  have hD (s : Time) (hs : 0 < s) (z : ℝ) (hz : z ∈ I) (y : ℝ) :
      P s z (Iic y) = ∫⁻ v in Ici z, d s y v ∂μ := by
    have hA : Ici z ⊆ I := fun _ hy => hz.trans_le hy
    rw [Measure.restrict_restrict_of_subset hA]
    by_cases hy : y ∈ I
    · exact (wideBesq_siegmund_Iic_eq_killedDual_Ici hν hθ hz hy s).trans
        (wideBesqKilledDualKernel_setLIntegral hν hθ hs hy measurableSet_Ici hA)
    · have h0 : P s z (Iic y) = 0 := measure_mono_null (t := Iᶜ)
        (fun v hv hvI => hy ((show 0 < v from hvI).trans_le hv)) (hP s hs z hz)
      simp [h0, d, wideBesqKilledDualNN, show ¬ 0 < y from hy]
  have hp0 (s : Time) (hs : 0 < s) (y : ℝ) (hy : 0 < y) (z : ℝ) : 0 ≤ p s y z :=
    (actualLifetimeRegularDensity_properties (wideBesqDualFamily hν hθ)
      (wideBesqDual_regularOn hν hθ) constructedScalarFiltration_null_initial
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (by norm_num : (0 : ℝ) < 1/2) hs).2.1 ⟨y, hy⟩ z
  have hSymm (s : Time) (hs : 0 < s) (y z : ℝ) : d s y z * m y = d s z y * m z := by
    change wideBesqKilledDualNN hν hθ s y z * m y = wideBesqKilledDualNN hν hθ s z y * m z
    by_cases hy : 0 < y <;> by_cases hz : 0 < z
    · rw [hmIn y hy, hmIn z hz, wideBesqKilledDualNN_of_pos hν hθ hs hy hz,
        wideBesqKilledDualNN_of_pos hν hθ hs hz hy,
        ← ENNReal.ofReal_mul (hp0 s hs y hy z), ← ENNReal.ofReal_mul (hp0 s hs z hz y)]
      exact congrArg ENNReal.ofReal (wideBesqKilledDual_speed_balance hν hθ hy hz hs)
    · simp [wideBesqKilledDualNN, hz]
    · simp [wideBesqKilledDualNN, hy]
    · simp [wideBesqKilledDualNN, hy]
  have hAe (s : Time) (hs : 0 < s) :
      (fun z => ∫⁻ y in Ioi 0, d s z y * w y) =ᵐ[μ] fun z => c s * w z :=
    killedDual_eigenfunction_ae hmMeas hwMeas (measurable_wideBesqKilledDualNN hν hθ s)
      ENNReal.ofReal_ne_top (fun z hz => (hmIn z hz).symm ▸ (ENNReal.ofReal_pos.mpr (scaleDensity_pos _ _ _)).ne')
      (fun z hz => (hmIn z hz).symm ▸ ENNReal.ofReal_ne_top) (fun _ _ => ENNReal.ofReal_ne_top)
      (hP s hs) hTail (hSpec s hs) (hD s hs) (hSymm s hs)
  have hAt : (∫⁻ y in Ioi 0, d t x y * w y) = c t * w x := by
    have hwC : ContinuousOn w I :=
      (ENNReal.continuous_ofReal.comp_continuousOn hfluxC).congr (fun y hy => hwIn y hy)
    have hcC : Continuous c := ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
    exact killedDual_eigenfunction_of_ae (measurable_wideBesqKilledDualNN hν hθ) hwMeas
      (fun _ hs _ hy => continuousOn_wideBesqKilledDualNN_start hν hθ hs hy) hwC
      (fun y hy => (hwIn y hy).symm ▸ ENNReal.ofReal_ne_top) hcC
      (fun s _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (fun _ => ENNReal.ofReal_ne_top)
      (fun _ hs _ ht _ hz => lintegral_wideBesqKilledDualNN_comp hν hθ hz hs ht hwMeas)
      (fun _ hz _ ho hzA hAI => wideBesqKilledDualNN_small_time hν hθ hz ho hzA hAI)
      hAe ht hx
  change Integrable (fun y => p t x y * flux y) μ ∧
    (∫ y, p t x y * flux y ∂μ) = Real.exp ((rate - θ) * (t : ℝ)) * flux x
  have hp := wideBesqKilledDualKernel_density hν hθ ⟨x, hx⟩ ht
  have hfluxMeas : AEMeasurable flux μ := by
    have hme : Measurable (I.piecewise flux (fun _ : ℝ => 0)) :=
      hfluxC.measurable_piecewise continuousOn_const measurableSet_Ioi
    apply hme.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  have hmProd : AEStronglyMeasurable (fun y => p t x y * flux y) μ :=
    (hp.1.mul hfluxMeas).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[μ] (fun y => p t x y * flux y) := by
    filter_upwards [hp.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hp' hy
    exact mul_nonneg hp' (hflux0 y hy)
  have hnn : (∫⁻ y, ENNReal.ofReal (p t x y * flux y) ∂μ) = c t * w x := by
    refine (lintegral_congr_ae ?_).trans hAt
    filter_upwards [hp.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hp' hy
    change ENNReal.ofReal (p t x y * flux y) = wideBesqKilledDualNN hν hθ t x y * w y
    rw [ENNReal.ofReal_mul hp', wideBesqKilledDualNN_of_pos hν hθ ht hx hy, hwIn y hy]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmProd h0).mp ?_, ?_⟩
  · rw [hnn, hwIn x hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hmProd, hnn, hwIn x hx, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hflux0 x hx), ENNReal.toReal_ofReal (Real.exp_pos _).le]

end MatrixBMDrift
