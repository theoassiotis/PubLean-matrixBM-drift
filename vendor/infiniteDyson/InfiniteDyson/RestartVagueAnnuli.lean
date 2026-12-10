module

public import InfiniteDyson.RestartCoupledReciprocalConvergence
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Local vague-convergence inputs to Assiotis–Li v1 Lemmas 6.16–6.17.
No boundary atom is replaced by an unproved count-continuity premise. -/

@[expose] public section
open Filter Set MeasureTheory Topology ProbabilityTheory
open scoped Topology ENNReal NNReal CompactlySupported
namespace InfiniteDyson
noncomputable section

private def pointTaper (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (thickenedIndicator (show 0 < 1/((n:ℝ)+1) by positivity) {x} y : ℝ)

private theorem continuous_pointTaper (x : ℝ) (n : ℕ) : Continuous (pointTaper x n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (show 0 < 1/((n:ℝ)+1) by positivity) {x}).continuous

private theorem pointTaper_support (x : ℝ) (n : ℕ) : HasCompactSupport (pointTaper x n) := by
  apply HasCompactSupport.of_support_subset_isCompact ((isCompact_singleton : IsCompact {x}).cthickening (r := 1))
  intro y hy
  by_contra hn
  apply hy
  apply NNReal.coe_eq_zero.mpr
  apply thickenedIndicator_zero _ _
  intro h
  exact hn (Metric.thickening_subset_cthickening_of_le
    (show 1/((n:ℝ)+1) ≤ 1 from (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) {x} h)

private theorem integral_pointTaper_tendsto (ξ : Configuration) (x : ℝ) :
    Tendsto (fun n => ∫ y, pointTaper x n y ∂ξ.mass) atTop (𝓝 (ξ.mass {x}).toReal) := by
  let : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
  let D := Metric.cthickening 1 ({x} : Set ℝ)
  have hDc : IsCompact D := isCompact_singleton.cthickening
  have hDm : MeasurableSet D := hDc.measurableSet
  have hi : Integrable (D.indicator (fun _ : ℝ => (1:ℝ))) ξ.mass :=
    (integrableOn_const hDc.measure_ne_top).integrable_indicator hDm
  have hpt (y : ℝ) : Tendsto (fun n => pointTaper x n y) atTop
      (𝓝 (({x} : Set ℝ).indicator (fun _ => (1:ℝ)) y)) := by
    have h := tendsto_pi_nhds.mp
      (thickenedIndicator_tendsto_indicator_closure
        (fun n : ℕ => show 0 < 1/((n:ℝ)+1) by positivity)
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0)) ({x} : Set ℝ)) y
    simpa [pointTaper, Function.comp_def, NNReal.coe_indicator] using
      NNReal.continuous_coe.continuousAt.tendsto.comp h
  have h := tendsto_integral_of_dominated_convergence (D.indicator (fun _ : ℝ => (1:ℝ)))
    (fun n => (continuous_pointTaper x n).measurable.aestronglyMeasurable) hi
    (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ hpt)
  · simpa only [integral_indicator (measurableSet_singleton x), integral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ] using h
  · by_cases hy : y ∈ D
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ pointTaper x n y from NNReal.coe_nonneg _)]
      unfold pointTaper
      exact_mod_cast thickenedIndicator_le_one (show 0 < 1/((n:ℝ)+1) by positivity) {x} y
    · rw [indicator_of_notMem hy]
      have hz : pointTaper x n y = 0 := by
        apply NNReal.coe_eq_zero.mpr
        apply thickenedIndicator_zero _ _
        intro h
        exact hy (Metric.thickening_subset_cthickening_of_le
          (show 1/((n:ℝ)+1) ≤ 1 from (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) {x} h)
      rw [hz, norm_zero]

/-- Integer local mass upgrades the absence of one limiting atom to a
whole common empty neighborhood, eventually along a vaguely converging
sequence. This is the local root-stability input to Lemma 6.16. -/
theorem exists_eventually_empty_closedBall_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {x : ℝ} (hx : ξ.mass {x} = 0) :
    ∃ r : ℝ, 0 < r ∧ ξ.mass (Metric.closedBall x r) = 0 ∧
      ∀ᶠ n in atTop, (ξn n).mass (Metric.closedBall x r) = 0 := by
  have ht : Tendsto (fun n => ∫ y, pointTaper x n y ∂ξ.mass) atTop (𝓝 0) := by
    simpa only [hx, ENNReal.toReal_zero] using integral_pointTaper_tendsto ξ x
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  let f : C_c(ℝ, ℝ) := ⟨⟨pointTaper x k, continuous_pointTaper x k⟩, pointTaper_support x k⟩
  have hfx : f x = 1 := by
    change (thickenedIndicator _ {x} x : ℝ) = 1
    rw [thickenedIndicator_one _ _ (mem_singleton x)]
    rfl
  have hn : {y : ℝ | 1/2 < f y} ∈ 𝓝 x :=
    f.continuous.continuousAt (Ioi_mem_nhds (by change (1/2:ℝ) < f x; rw [hfx]; norm_num))
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have hzero (ζ : Configuration) (hζ : ∫ y, f y ∂ζ.mass < 1/2) :
      ζ.mass (Metric.closedBall x r) = 0 := by
    let : IsLocallyFiniteMeasure ζ.mass := ζ.locallyFinite
    obtain ⟨m, hm⟩ := ζ.naturalMass (Metric.closedBall x r) (isCompact_closedBall x r).measurableSet
      (Metric.isBounded_closedBall)
    have hib : Integrable ((Metric.closedBall x r).indicator (fun _ : ℝ => (1/2:ℝ))) ζ.mass :=
      (integrableOn_const (isCompact_closedBall x r).measure_ne_top).integrable_indicator
        (isCompact_closedBall x r).measurableSet
    have hle : (Metric.closedBall x r).indicator (fun _ : ℝ => (1/2:ℝ)) ≤ f := by
      intro y
      by_cases hy : y ∈ Metric.closedBall x r
      · rw [indicator_of_mem hy]
        exact (hrsub hy).le
      · rw [indicator_of_notMem hy]
        exact NNReal.coe_nonneg _
    have hb := integral_mono hib (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) hle
    rw [integral_indicator (isCompact_closedBall x r).measurableSet, integral_const,
      smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, hm] at hb
    change (m:ℝ)*(1/2) ≤ ∫ y, f y ∂ζ.mass at hb
    have hm0 : m = 0 := by
      have hmreal : (m:ℝ) < 1 := by
        nlinarith
      have hmnat : m < 1 := by exact_mod_cast hmreal
      omega
    simp [hm, hm0]
  refine ⟨r, hr, hzero ξ hk, ?_⟩
  have hv := ((continuous_vagueTest f).tendsto ξ).comp h
  filter_upwards [hv.eventually (gt_mem_nhds hk)] with n hn
  exact hzero (ξn n) hn


private def intervalRamp (a b r x : ℝ) : ℝ :=
  min 1 (max 0 ((x-a)/r)) * min 1 (max 0 ((b-x)/r))

private theorem continuous_intervalRamp (a b r : ℝ) : Continuous (intervalRamp a b r) := by
  unfold intervalRamp
  fun_prop

private theorem intervalRamp_zero {a b r x : ℝ} (hr : 0 < r)
    (hx : x ≤ a ∨ b ≤ x) : intervalRamp a b r x = 0 := by
  rcases hx with hx | hx
  · have hq : (x-a)/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le
    simp [intervalRamp, max_eq_left hq]
  · have hq : (b-x)/r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le
    simp [intervalRamp, max_eq_left hq]

private theorem intervalRamp_one {a b r x : ℝ} (hr : 0 < r)
    (ha : a+r ≤ x) (hb : x ≤ b-r) : intervalRamp a b r x = 1 := by
  have hqa : 1 ≤ (x-a)/r := (le_div_iff₀ hr).mpr (by linarith)
  have hqb : 1 ≤ (b-x)/r := (le_div_iff₀ hr).mpr (by linarith)
  simp [intervalRamp, max_eq_right (zero_le_one.trans hqa),
    max_eq_right (zero_le_one.trans hqb), min_eq_left hqa, min_eq_left hqb]

/-- Vague convergence integrates continuous weights over every bounded
interval with atom-free limiting endpoints, for all endpoint conventions.
The proof uses actual eventual empty neighborhoods and compact continuous
tests, rather than assuming a Portmanteau theorem for configurations. -/
theorem tendsto_setIntegral_interval_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {a b : ℝ}
    (ha : ξ.mass {a} = 0) (hb : ξ.mass {b} = 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hinner : Ioo a b ⊆ S) (houter : S ⊆ Icc a b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x in S, f x ∂(ξn n).mass) atTop (𝓝 (∫ x in S, f x ∂ξ.mass)) := by
  obtain ⟨ra, hra, hξa, hna⟩ := exists_eventually_empty_closedBall_of_vague h ha
  obtain ⟨rb, hrb, hξb, hnb⟩ := exists_eventually_empty_closedBall_of_vague h hb
  let r := min ra rb
  have hr : 0 < r := lt_min hra hrb
  let g : C_c(ℝ, ℝ) := ⟨⟨fun x => intervalRamp a b r x * f x,
    (continuous_intervalRamp a b r).mul hf⟩, by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      intro x hx
      by_contra hn
      have hh : x ≤ a ∨ b ≤ x := by
        simp only [mem_Icc, not_and_or, not_le] at hn
        exact hn.imp le_of_lt le_of_lt
      exact hx (by change intervalRamp a b r x * f x = 0; rw [intervalRamp_zero hr hh, zero_mul])⟩
  have he (ζ : Configuration) (hζa : ζ.mass (Metric.closedBall a ra) = 0)
      (hζb : ζ.mass (Metric.closedBall b rb) = 0) :
      vagueTest g ζ = ∫ x in S, f x ∂ζ.mass := by
    have hae : ∀ᵐ x ∂ζ.mass, x ∉ Metric.closedBall a ra := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hζa
    have hbe : ∀ᵐ x ∂ζ.mass, x ∉ Metric.closedBall b rb := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hζb
    rw [vagueTest, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hae, hbe] with x hxa hxb
    change intervalRamp a b r x * f x = S.indicator f x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      obtain ⟨hax, hxb'⟩ := houter hx
      have hda : ra < |x-a| := by simpa only [Metric.mem_closedBall, Real.dist_eq, not_le] using hxa
      have hdb : rb < |x-b| := by simpa only [Metric.mem_closedBall, Real.dist_eq, not_le] using hxb
      rw [abs_of_nonneg (sub_nonneg.mpr hax)] at hda
      rw [abs_of_nonpos (sub_nonpos.mpr hxb')] at hdb
      rw [intervalRamp_one hr (by dsimp [r]; have := min_le_left ra rb; linarith)
        (by dsimp [r]; have := min_le_right ra rb; linarith), one_mul]
    · rw [indicator_of_notMem hx]
      have hh : x ≤ a ∨ b ≤ x := by
        have hn : x ∉ Ioo a b := fun hx' => hx (hinner hx')
        simpa only [mem_Ioo, not_and_or, not_lt] using hn
      rw [intervalRamp_zero hr hh, zero_mul]
  have hv := ((continuous_vagueTest g).tendsto ξ).comp h
  rw [he ξ hξa hξb] at hv
  apply hv.congr'
  filter_upwards [hna, hnb] with n hna hnb
  exact he (ξn n) hna hnb


/-- The defining compact-test characterization of configuration convergence. -/
theorem Configuration.tendsto_iff_vagueTest
    {ι : Type*} {l : Filter ι} {ξn : ι → Configuration} {ξ : Configuration} :
    Tendsto ξn l (𝓝 ξ) ↔ ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun n => vagueTest f (ξn n)) l (𝓝 (vagueTest f ξ)) := by
  change Tendsto ξn l (@nhds Configuration
    (⨅ f : C_c(ℝ, ℝ), TopologicalSpace.induced (vagueTest f) inferInstance) ξ) ↔ _
  rw [nhds_iInf, Filter.tendsto_iInf]
  simp only [nhds_induced, Filter.tendsto_comap_iff, Function.comp_def]

/-- Restriction to a bounded interval is continuous along a vaguely
convergent sequence when its limiting endpoints carry no atoms. -/
theorem tendsto_restrict_interval_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {a b : ℝ}
    (ha : ξ.mass {a} = 0) (hb : ξ.mass {b} = 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hinner : Ioo a b ⊆ S) (houter : S ⊆ Icc a b) :
    Tendsto (fun n => (ξn n).restrict S hS) atTop (𝓝 (ξ.restrict S hS)) := by
  rw [Configuration.tendsto_iff_vagueTest]
  intro f
  exact tendsto_setIntegral_interval_of_vague h ha hb hS hinner houter f.continuous

/-- The actual integer count of a bounded interval stabilizes under
vague convergence at atom-free limiting endpoints. -/
theorem eventually_interval_mass_eq_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {a b : ℝ}
    (ha : ξ.mass {a} = 0) (hb : ξ.mass {b} = 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hinner : Ioo a b ⊆ S) (houter : S ⊆ Icc a b) :
    ∀ᶠ n in atTop, (ξn n).mass S = ξ.mass S := by
  have hbounded : Bornology.IsBounded S := (Metric.isBounded_Icc a b).subset houter
  have ht : Tendsto (fun n => ((ξn n).mass S).toReal) atTop (𝓝 (ξ.mass S).toReal) := by
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ] using tendsto_setIntegral_interval_of_vague h ha hb hS
        hinner houter (f := fun _ => (1:ℝ)) continuous_const
  obtain ⟨m, hm⟩ := ξ.naturalMass S hS hbounded
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
  obtain ⟨k, hk⟩ := (ξn n).naturalMass S hS hbounded
  change dist ((ξn n).mass S).toReal (ξ.mass S).toReal < 1 at hn
  rw [hk, hm, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Real.dist_eq] at hn
  have habs := abs_lt.mp hn
  have hkm : k < m+1 := by exact_mod_cast (show (k:ℝ) < (m:ℝ)+1 by linarith [habs.2])
  have hmk : m < k+1 := by exact_mod_cast (show (m:ℝ) < (k:ℝ)+1 by linarith [habs.1])
  have hEq : k = m := by omega
  rw [hk, hm, hEq]

/-- Continuous weights on the exact symmetric half-open annulus converge
under vague convergence, provided its four boundary points are atom-free. -/
theorem tendsto_setIntegral_annulus_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {b L : ℝ} (hb : 0 < b)
    (hbp : ξ.mass {b} = 0) (hbn : ξ.mass {-b} = 0)
    (hLp : ξ.mass {L} = 0) (hLn : ξ.mass {-L} = 0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, f x ∂(ξn n).mass) atTop
      (𝓝 (∫ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, f x ∂ξ.mass)) := by
  have hp := tendsto_setIntegral_interval_of_vague h hbp hLp
    (S := Ioc b L) measurableSet_Ioc Ioo_subset_Ioc_self Ioc_subset_Icc_self hf
  have hn := tendsto_setIntegral_interval_of_vague h hLn hbn
    (S := Ico (-L) (-b)) measurableSet_Ico Ioo_subset_Ico_self Ico_subset_Icc_self hf
  have hs : {x : ℝ | b < |x| ∧ |x| ≤ L} = Ioc b L ∪ Ico (-L) (-b) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · linarith [h.2]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      constructor
      · rintro ⟨h1,h2⟩; right; constructor <;> linarith
      · rintro (h | h)
        · linarith [h.1]
        · constructor <;> linarith [h.1,h.2]
  have hd : Disjoint (Ioc b L) (Ico (-L) (-b)) := by
    rw [disjoint_left]
    intro x hx hy
    linarith [hx.1, hy.2]
  have he (ζ : Configuration) :
      (∫ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, f x ∂ζ.mass) =
      (∫ x in Ioc b L, f x ∂ζ.mass) + (∫ x in Ico (-L) (-b), f x ∂ζ.mass) := by
    let : IsLocallyFiniteMeasure ζ.mass := ζ.locallyFinite
    rw [hs, setIntegral_union hd measurableSet_Ico]
    · exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  simpa only [he] using hp.add hn

private def regularizedReciprocal (b x : ℝ) : ℝ := x / max (x^2) ((b/2)^2)

private theorem continuous_regularizedReciprocal {b : ℝ} (hb : 0 < b) :
    Continuous (regularizedReciprocal b) := by
  unfold regularizedReciprocal
  apply continuous_id.div ((continuous_id.pow 2).max continuous_const)
  intro x
  exact ne_of_gt ((sq_pos_of_pos (half_pos hb)).trans_le (le_max_right _ _))

private theorem regularizedReciprocal_eq_inv {b x : ℝ} (hb : 0 < b) (hx : b < |x|) :
    regularizedReciprocal b x = x⁻¹ := by
  have hm : (b/2)^2 ≤ x^2 := by nlinarith [sq_abs x]
  have hx0 : x ≠ 0 := abs_pos.mp (hb.trans hx)
  unfold regularizedReciprocal
  rw [max_eq_left hm]
  field_simp

/-- The literal compact reciprocal statistic from Definition 6.10 is
continuous at every configuration without its boundary atoms. -/
theorem tendsto_reciprocalPartial_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {b : ℝ} (hb : 0 < b) (L : ℕ)
    (hbp : ξ.mass {b} = 0) (hbn : ξ.mass {-b} = 0)
    (hLp : ξ.mass {(L:ℝ)} = 0) (hLn : ξ.mass {-(L:ℝ)} = 0) :
    Tendsto (fun n => reciprocalPartial (ξn n) b L) atTop (𝓝 (reciprocalPartial ξ b L)) := by
  have he (ζ : Configuration) : reciprocalPartial ζ b L =
      ∫ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, regularizedReciprocal b x ∂ζ.mass := by
    unfold reciprocalPartial
    apply setIntegral_congr_fun
    · exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    · exact fun x hx => (regularizedReciprocal_eq_inv hb hx.1).symm
  simpa only [he] using tendsto_setIntegral_annulus_of_vague h hb hbp hbn hLp hLn
    (continuous_regularizedReciprocal hb)


/-- Reciprocal-square annular integrals converge at atom-free boundaries.
This conclusion concerns the actual annulus and needs no finiteness of
the full square-tail statistic. -/
theorem tendsto_squareAnnulus_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {b L : ℝ} (hb : 0 < b)
    (hbp : ξ.mass {b} = 0) (hbn : ξ.mass {-b} = 0)
    (hLp : ξ.mass {L} = 0) (hLn : ξ.mass {-L} = 0) :
    Tendsto (fun n => (∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L},
      ENNReal.ofReal (x^2)⁻¹ ∂(ξn n).mass).toReal) atTop
      (𝓝 (∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, ENNReal.ofReal (x^2)⁻¹ ∂ξ.mass).toReal) := by
  have hA : MeasurableSet {x : ℝ | b < |x| ∧ |x| ≤ L} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have he (ζ : Configuration) :
      (∫ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, (regularizedReciprocal b x)^2 ∂ζ.mass) =
      (∫⁻ x in {x : ℝ | b < |x| ∧ |x| ≤ L}, ENNReal.ofReal (x^2)⁻¹ ∂ζ.mass).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((continuous_regularizedReciprocal hb).pow 2).aestronglyMeasurable]
    congr 1
    apply setLIntegral_congr_fun hA
    intro x hx
    change ENNReal.ofReal ((regularizedReciprocal b x)^2) = ENNReal.ofReal (x^2)⁻¹
    rw [regularizedReciprocal_eq_inv hb hx.1, inv_pow]
  have hv := tendsto_setIntegral_annulus_of_vague h hb hbp hbn hLp hLn
    (f := fun x => (regularizedReciprocal b x)^2) ((continuous_regularizedReciprocal hb).pow 2)
  simpa only [he] using hv

/-- The exact square truncation used in the coupled restart assembly
converges under vague convergence and finite full square statistics. -/
theorem tendsto_restartSquareTruncation_of_vague
    {ξn : ℕ → Configuration} {ξ : Configuration}
    (h : Tendsto ξn atTop (𝓝 ξ)) {b L : ℝ} (hb : 0 < b) (hbL : b ≤ L)
    (hbp : ξ.mass {b} = 0) (hbn : ξ.mass {-b} = 0)
    (hLp : ξ.mass {L} = 0) (hLn : ξ.mass {-L} = 0)
    (hfn : ∀ n, squareTail (ξn n) b ≠ ⊤) (hf : squareTail ξ b ≠ ⊤) :
    Tendsto (fun n => restartSquareTruncation (ξn n) b L) atTop
      (𝓝 (restartSquareTruncation ξ b L)) := by
  simpa only [restartSquareTruncation_eq_annulus _ hbL (hfn _),
    restartSquareTruncation_eq_annulus _ hbL hf] using
      tendsto_squareAnnulus_of_vague h hb hbp hbn hLp hLn

/-- Determinantal one-time laws have no atom at a fixed deterministic
spatial point, as used when choosing the restart annuli. -/
theorem Determinantal.ae_no_fixed_atom
    {S : Set ℝ} {P : ConfigurationLaw} {K : CorrelationKernel}
    (h : Determinantal S P K) {t : ℝ} (ht : t ∈ S) (a : ℝ) :
    ∀ᵐ x ∂P, (x t).mass {a} = 0 := by
  have hi := h.expected_mass_eq_first_intensity ht (measurableSet_singleton a)
    Bornology.isBounded_singleton
  have hz : (∫⁻ x, (x t).mass {a} ∂P) = 0 := by simpa using hi
  exact (lintegral_eq_zero_iff
    ((measurable_configuration_mass_apply (measurableSet_singleton a)).comp
      (measurable_pi_apply t))).mp hz


/-- Both families of compact caps in Lemma 6.17 follow from the actual
vague coupling and determinantal laws; there is no additional continuity
assumption on those discontinuous statistics. -/
theorem coupled_vague_annuli_converge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ j, ProbabilityTheory.HasLaw (Z j) (P j) μ)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω t) atTop (𝓝 (Z none ω t))) :
    (∀ L : ℝ, max 1 b ≤ L → ∀ᵐ ω ∂μ,
      Tendsto (fun n => restartSquareTruncation (Z (some n) ω t) b L) atTop
        (𝓝 (restartSquareTruncation (Z none ω t) b L))) ∧
    (∀ L : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n => reciprocalPartial (Z (some n) ω t) b L) atTop
        (𝓝 (reciprocalPartial (Z none ω t) b L))) := by
  have hno (a : ℝ) : ∀ᵐ ω ∂μ, (Z none ω t).mass {a} = 0 := by
    have hm : MeasurableSet {x : ℝ → Configuration | (x t).mass {a} = 0} :=
      measurableSet_eq_fun ((measurable_configuration_mass_apply (measurableSet_singleton a)).comp
        (measurable_pi_apply t)) measurable_const
    exact ((hZ none).ae_iff (measurableSet_setOfPred.mp hm)).mpr ((h none).ae_no_fixed_atom ht a)
  have hfinite : ∀ᵐ ω ∂μ, ∀ j, squareTail (Z j ω t) b < ⊤ := by
    apply ae_all_iff.mpr
    intro j
    have hm : MeasurableSet {x : ℝ → Configuration | squareTail (x t) b < ⊤} :=
      measurableSet_lt ((measurable_squareTail b).comp (measurable_pi_apply t)) measurable_const
    exact ((hZ j).ae_iff (measurableSet_setOfPred.mp hm)).mpr
      (((h j).ae_squareTail_finite ht hα hα1 hC (hρ j)).mono (fun x hx => hx b hb))
  constructor
  · intro L hL
    filter_upwards [hvague, hno b, hno (-b), hno L, hno (-L), hfinite]
      with ω hv hb' hbn hL' hLn hf
    exact tendsto_restartSquareTruncation_of_vague hv hb ((le_max_right 1 b).trans hL)
      hb' hbn hL' hLn (fun n => (hf (some n)).ne) (hf none).ne
  · intro L
    filter_upwards [hvague, hno b, hno (-b), hno (L:ℝ), hno (-(L:ℝ))]
      with ω hv hb' hbn hL' hLn
    exact tendsto_reciprocalPartial_of_vague hv hb L hb' hbn hL' hLn


/-- Complete stochastic input to Lemma 6.16 in the proof of Lemma 6.17:
one common subsequence has vague, genuine principal-value, and square-mass
convergence. Only the original vague coupling, density hypotheses and
explicit concentration/count-event input remain; compact-annulus
continuity is proved here. This does not assert Skorokhod representation
or recovery of the extended parameters. -/
theorem exists_subsequence_coupled_reciprocal_square_of_vague
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Set ℝ} (P : Option ℕ → ConfigurationLaw) (K : Option ℕ → CorrelationKernel)
    (h : ∀ j, Determinantal S (P j) (K j)) {t : ℝ} (ht : t ∈ S)
    {α C b : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 < C) (hb : 0 < b)
    (hρ : ∀ j x, (K j t x t x).re ≤ C * (1 + |x| ^ α))
    (Z : Option ℕ → Ω → ℝ → Configuration) (hZ : ∀ j, HasLaw (Z j) (P j) μ)
    (density : Option ℕ → ℝ → ℝ)
    (hdensity : ∀ j, LocallyIntegrable (density j) volume) (hpos : ∀ j x, 0 ≤ density j x)
    {δ ν C₂ Lref : ℝ} (hδ : δ < 1) (hν : 0 < ν)
    (hbar : ∀ j L, Lref ≤ L → ∃ q : ℝ,
      Tendsto (densityReciprocalPartial (density j) L) atTop (𝓝 q) ∧ |q| ≤ C₂*L^(-ν))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ j,
      μ.real {ω | ¬RestartCountDiscrepancies (Z j ω t) (density j) δ A L} ≤ η)
    (hvague : ∀ᵐ ω ∂μ, Tendsto (fun n => Z (some n) ω t) atTop (𝓝 (Z none ω t))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun n => Z (some (ns n)) ω t) atTop (𝓝 (Z none ω t)) ∧
      (∀ j, Tendsto (reciprocalPartial (Z j ω t) b) atTop
        (𝓝 (restartPrincipalValue (Z j ω t) b))) ∧
      Tendsto (fun n => restartPrincipalValue (Z (some (ns n)) ω t) b) atTop
        (𝓝 (restartPrincipalValue (Z none ω t) b)) ∧
      Tendsto (fun n => (squareTail (Z (some (ns n)) ω t) b).toReal) atTop
        (𝓝 (squareTail (Z none ω t) b).toReal) := by
  obtain ⟨hsquare, hrecip⟩ := coupled_vague_annuli_converge μ P K h ht hα hα1 hC hb hρ Z hZ hvague
  obtain ⟨ns, hns, hlimits⟩ := exists_subsequence_coupled_principalValue_square_of_count_events
    μ P K h ht hα hα1 hC hb hρ Z hZ density hdensity hpos hδ hν hbar hcount hsquare hrecip
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hvague, hlimits] with ω hv hl
  exact ⟨hv.comp hns.tendsto_atTop, hl⟩

end
end InfiniteDyson
