module

public import MatrixBMDrift.DualEigenfunction
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Semicontinuity.Basic

/-! Siegmund duality transfers a primal tail eigenfunction to the
speed-normalized density for the killed dual transition. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MatrixBMDrift

/-- Integrate a tail representation first against the primal transition,
then exchange the order of integration using the Siegmund identity and
reversibility of the killed dual transition with respect to speed. The
restriction in the dual integral discards absorption at the left endpoint. -/
theorem lintegral_tail_siegmund {μ P : Measure ℝ} [SFinite μ] [SFinite P]
    {d : ℝ → ℝ → ℝ≥0∞} {m w : ℝ → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) (hm : Measurable m) (hw : Measurable w)
    {x : ℝ}
    (hSiegmund : ∀ y, P (Iic y) = ∫⁻ z in Ici x, d y z ∂μ)
    (hSymm : ∀ y z, d y z * m y = d z y * m z) :
    (∫⁻ z, ∫⁻ y in Ici z, w y * m y ∂μ ∂P) =
      ∫⁻ z in Ici x, (∫⁻ y, d z y * w y ∂μ) * m z ∂μ := by
  classical
  let F (z y : ℝ) := if z ≤ y then w y * m y else 0
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hw.comp measurable_snd).mul (hm.comp measurable_snd)) measurable_const
  have hleft (z : ℝ) : (∫⁻ y, F z y ∂μ) = ∫⁻ y in Ici z, w y * m y ∂μ := by
    change (∫⁻ y, (Ici z).indicator (fun y => w y * m y) y ∂μ) = _
    rw [lintegral_indicator measurableSet_Ici]
  have hright (y : ℝ) : (∫⁻ z, F z y ∂P) = P (Iic y) * (w y * m y) := by
    change (∫⁻ z, (Iic y).indicator (fun _ => w y * m y) z ∂P) = _
    rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  simp_rw [← hleft, lintegral_lintegral_swap hF.aemeasurable, hright, hSiegmund]
  have hmul (y : ℝ) :
      (∫⁻ z in Ici x, d y z ∂μ) * (w y * m y) =
        ∫⁻ z in Ici x, (d z y * w y) * m z ∂μ := by
    have hdy : Measurable (d y) := hd.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ hdy]
    apply lintegral_congr
    intro z
    calc
      d y z * (w y * m y) = (d y z * m y) * w y := by ac_rfl
      _ = (d z y * w y) * m z := by rw [hSymm]; ac_rfl
  simp_rw [hmul]
  have hG : Measurable (fun yz : ℝ × ℝ => (d yz.2 yz.1 * w yz.1) * m yz.2) :=
    (((hd.comp measurable_swap).mul (hw.comp measurable_fst)).mul (hm.comp measurable_snd))
  rw [lintegral_lintegral_swap hG.aemeasurable]
  apply lintegral_congr
  intro z
  have hdz : Measurable (d z) := hd.comp (measurable_const.prodMk measurable_id)
  exact lintegral_mul_const _ (hdz.mul hw)

/-- Finite masses on all positive closed tails determine the density on
the positive half-line. The full density may have infinite mass near zero. -/
theorem ae_eq_of_positive_tail_lintegral_eq {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfin : ∀ x > 0, (∫⁻ y in Ici x, g y) ≠ ∞)
    (heq : ∀ x > 0, (∫⁻ y in Ici x, f y) = ∫⁻ y in Ici x, g y) :
    f =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] g := by
  have hlocal (a : ℝ) (ha : 0 < a) : f =ᵐ[(volume : Measure ℝ).restrict (Ici a)] g := by
    let μ := (volume : Measure ℝ).restrict (Ici a)
    let ν := μ.withDensity f
    let η := μ.withDensity g
    have hν : ν univ ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, heq a ha]
      exact hfin a ha
    let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
    have htail (x : ℝ) : ν (Ici x) = η (Ici x) := by
      change μ.withDensity f (Ici x) = μ.withDensity g (Ici x)
      simp only [μ, withDensity_apply _ measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, Ici_inter_Ici]
      exact heq (max x a) (ha.trans_le (le_max_right ..))
    exact (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).mp
      (Measure.ext_of_Ici ν η htail)
  have hseq : ∀ᵐ y ∂(volume : Measure ℝ), ∀ k : ℕ,
      y ∈ Ici (1 / ((k : ℝ) + 1)) → f y = g y := by
    rw [ae_all_iff]
    intro k
    exact (ae_restrict_iff' measurableSet_Ici).mp (hlocal _ (by positivity))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [hseq] with y hy hypos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < y from hypos)
  exact hy k hk.le

/-- A primal eigenfunction written as the speed-weighted tail of `w`
transfers its eigenvalue to `w` for almost every positive dual start. -/
theorem killedDual_eigenfunction_ae {P : ℝ → Measure ℝ} [∀ x, IsProbabilityMeasure (P x)]
    {q m w : ℝ → ℝ≥0∞} {d : ℝ → ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : Measurable m) (hw : Measurable w)
    (hd : Measurable (Function.uncurry d)) (hc : c ≠ ∞)
    (hmPos : ∀ y > 0, m y ≠ 0) (hmFin : ∀ y > 0, m y ≠ ∞)
    (hfin : ∀ y > 0, q y ≠ ∞) (hP : ∀ x > 0, P x (Ioi 0)ᶜ = 0)
    (hTail : ∀ x > 0, q x = ∫⁻ y in Ici x, w y * m y ∂(volume.restrict (Ioi 0)))
    (hSpectral : ∀ x > 0, (∫⁻ z, q z ∂P x) = c * q x)
    (hSiegmund : ∀ x > 0, ∀ y, P x (Iic y) =
      ∫⁻ z in Ici x, d y z ∂(volume.restrict (Ioi 0)))
    (hSymm : ∀ y z, d y z * m y = d z y * m z) :
    (fun x => ∫⁻ y, d x y * w y ∂(volume.restrict (Ioi 0)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun x => c * w x := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (x : ℝ) := (∫⁻ y, d x y * w y ∂μ) * m x
  let g (x : ℝ) := c * (w x * m x)
  have hfd : Measurable (Function.uncurry fun x y => d x y * w y) :=
    hd.mul (hw.comp measurable_snd)
  have hf : Measurable f := hfd.lintegral_prod_right'.mul hm
  have hg : Measurable g := measurable_const.mul (hw.mul hm)
  have hgTail (x : ℝ) (hx : 0 < x) : (∫⁻ y in Ici x, g y) = c * q x := by
    have hs : Ici x ⊆ Ioi (0 : ℝ) := fun y hy => hx.trans_le hy
    change (∫⁻ y in Ici x, c * (w y * m y)) = c * q x
    have hwm : Measurable (fun y => w y * m y) := hw.mul hm
    rw [lintegral_const_mul _ hwm, hTail x hx, Measure.restrict_restrict_of_subset hs]
  have hfTail (x : ℝ) (hx : 0 < x) : (∫⁻ y in Ici x, f y) = c * q x := by
    have hs : Ici x ⊆ Ioi (0 : ℝ) := fun _ hy => hx.trans_le hy
    have he := (lintegral_tail_siegmund (μ := μ) (P := P x) hd hm hw
      (hSiegmund x hx) hSymm).symm
    rw [show μ.restrict (Ici x) = (volume : Measure ℝ).restrict (Ici x) from
      Measure.restrict_restrict_of_subset hs] at he
    refine he.trans ((lintegral_congr_ae ?_).trans (hSpectral x hx))
    filter_upwards [ae_iff.mpr (hP x hx)] with z hz
    exact (hTail z (by simpa using hz)).symm
  have ha := ae_eq_of_positive_tail_lintegral_eq hf hg
    (fun x hx => (hgTail x hx).symm ▸ ENNReal.mul_ne_top hc (hfin x hx))
    (fun x hx => (hfTail x hx).trans (hgTail x hx).symm)
  filter_upwards [ha, ae_restrict_mem measurableSet_Ioi] with x he hx
  exact (ENNReal.mul_left_inj (hmPos x hx) (hmFin x hx)).mp
    (he.trans (mul_assoc c (w x) (m x)).symm)

/-- A nonnegative antitone eigenfunction of a conservative transition
with factor strictly less than one has limit zero at the right endpoint.
The transition is supported in the open positive half-line. -/
theorem tendsto_atTop_zero_of_antitone_eigenfunction
    {P : ℝ → Measure ℝ} [∀ x, IsProbabilityMeasure (P x)]
    {q : ℝ → ℝ} {c : ℝ}
    (hq : AntitoneOn q (Ioi 0)) (hqNonneg : ∀ x > 0, 0 ≤ q x)
    (hc : c < 1) (hP : ∀ x > 0, P x (Ioi 0)ᶜ = 0)
    (hSpectral : ∀ x > 0, Integrable q (P x) ∧ (∫ y, q y ∂P x) = c * q x) :
    Tendsto q atTop (𝓝 0) := by
  let f (x : ℝ) := q (max x 1)
  have hf : Antitone f := fun x y hxy =>
    hq (zero_lt_one.trans_le (le_max_right ..)) (zero_lt_one.trans_le (le_max_right ..))
      (max_le_max_right 1 hxy)
  have hf0 (x : ℝ) : 0 ≤ f x := hqNonneg _ (zero_lt_one.trans_le (le_max_right ..))
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf0 x⟩
  let l : ℝ := ⨅ x, f x
  have hlf : Tendsto f atTop (𝓝 l) := tendsto_atTop_ciInf hf hbdd
  have hlq : Tendsto q atTop (𝓝 l) := by
    apply hlf.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp [f, max_eq_left hx]
  have hl0 : 0 ≤ l := le_ciInf hf0
  have hl_le (x : ℝ) (hx : 0 < x) : l ≤ q x :=
    (ciInf_le hbdd x).trans (hq hx (zero_lt_one.trans_le (le_max_right ..)) (le_max_left ..))
  have hl_spectral (x : ℝ) (hx : 0 < x) : l ≤ c * q x := by
    rw [← (hSpectral x hx).2]
    convert integral_mono_ae (integrable_const l) (hSpectral x hx).1
      (show (fun _ => l) ≤ᵐ[P x] q from ?_) using 1
    · simp
    · filter_upwards [ae_iff.mpr (hP x hx)] with y hy
      exact hl_le y (by simpa using hy)
  have hle : l ≤ c * l := ge_of_tendsto (tendsto_const_nhds.mul hlq) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hl_spectral x hx)
  have hzero : l = 0 := by
    by_contra! hn
    have hp : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hn)
    exact ((mul_lt_mul_of_pos_right hc hp).trans_le' (by simpa using hle)).false
  simpa only [hzero] using hlq

/-- The tail representation of a differentiable decreasing eigenfunction
whose right-hand limit is zero. Closed and open tails agree for Lebesgue
measure. -/
theorem lintegral_Ici_of_deriv_of_tendsto_zero {q q' : ℝ → ℝ} {x : ℝ}
    (hD : ∀ y ∈ Ici x, HasDerivAt q (q' y) y)
    (hD0 : ∀ y ∈ Ioi x, q' y ≤ 0) (hlim : Tendsto q atTop (𝓝 0)) :
    (∫⁻ y in Ici x, ENNReal.ofReal (-q' y)) = ENNReal.ofReal (q x) := by
  have hInt : IntegrableOn (fun y => -q' y) (Ioi x) :=
    (integrableOn_Ioi_deriv_of_nonpos' hD hD0 hlim).neg
  have hEq : (∫ y in Ioi x, -q' y) = q x := by
    rw [integral_neg, integral_Ioi_of_hasDerivAt_of_nonpos' hD hD0 hlim, zero_sub, neg_neg]
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← hEq,
    ofReal_integral_eq_lintegral_ofReal hInt]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact neg_nonneg.mpr (hD0 y hy)

/-- A continuous positive-time density gives a lower semicontinuous
weighted transition by Fatou, even for an unbounded nonnegative weight. -/
theorem lowerSemicontinuousOn_lintegral_killedDensity {d : ℝ → ℝ → ℝ≥0∞}
    {w : ℝ → ℝ≥0∞} (hd : Measurable (Function.uncurry d)) (hw : Measurable w)
    (hc : ∀ y > 0, ContinuousOn (fun x => d x y) (Ioi 0))
    (hwFin : ∀ y > 0, w y ≠ ∞) :
    LowerSemicontinuousOn (fun x => ∫⁻ y in Ioi 0, d x y * w y) (Ioi 0) := by
  intro x hx
  apply lowerSemicontinuousWithinAt_iff_le_liminf.mpr
  have hmeas (z : ℝ) : Measurable (fun y => d z y * w y) :=
    (hd.comp (measurable_const.prodMk measurable_id)).mul hw
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hmeas)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  let : NeBot (𝓝[Ioi (0 : ℝ)] x) := nhdsWithin_neBot_of_mem hx
  exact le_of_eq (ENNReal.Tendsto.mul_const (hc y hy x hx)
    (Or.inr (hwFin y hy))).liminf_eq.symm

/-- On the positive half-line a lower semicontinuous weighted transition
is bounded above by any continuous version with which it agrees a.e. -/
private theorem le_of_ae_eq_of_lowerSemicontinuousOn {f g : ℝ → ℝ≥0∞}
    (hf : LowerSemicontinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (ha : f =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] g) {x : ℝ} (hx : 0 < x) :
    f x ≤ g x := by
  by_contra! h
  obtain ⟨r, hgr, hrf⟩ := exists_between h
  have hnhds : 𝓝[Ioi (0 : ℝ)] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx)
  have hlow := lowerSemicontinuousWithinAt_iff.mp (hf x hx) r hrf
  have hhigh := (hg x hx).eventually (Iio_mem_nhds hgr)
  rw [hnhds] at hlow hhigh
  have hmem : ∀ᶠ y : ℝ in 𝓝 x, 0 < y ∧ r < f y ∧ g y < r :=
    (show ∀ᶠ y : ℝ in 𝓝 x, 0 < y from Ioi_mem_nhds hx).and (hlow.and hhigh)
  have hImp : ∀ᵐ y ∂(volume : Measure ℝ), 0 < y → f y = g y :=
    (ae_restrict_iff' measurableSet_Ioi).mp ha
  have hn : volume {y : ℝ | 0 < y ∧ r < f y ∧ g y < r} = 0 := by
    refine measure_mono_null (t := {y | ¬(0 < y → f y = g y)}) ?_ (ae_iff.mp hImp)
    intro y hy hEq
    exact (hy.2.2.trans hy.2.1).ne' (hEq hy.1)
  exact (Measure.measure_pos_of_mem_nhds (volume : Measure ℝ) hmem).ne' hn

/-- The killed semigroup and its continuous-path short-time limit upgrade
the dual eigenrelation from almost every start to every interior start. -/
theorem killedDual_eigenfunction_of_ae
    {d : Time → ℝ → ℝ → ℝ≥0∞} {w : ℝ → ℝ≥0∞} {c : Time → ℝ≥0∞}
    (hd : ∀ t, Measurable (Function.uncurry (d t))) (hw : Measurable w)
    (hcont : ∀ t > 0, ∀ y > 0, ContinuousOn (fun x => d t x y) (Ioi 0))
    (hwCont : ContinuousOn w (Ioi 0)) (hwFin : ∀ y > 0, w y ≠ ∞)
    (hc : Continuous c) (hcPos : ∀ t > 0, c t ≠ 0) (hcFin : ∀ t, c t ≠ ∞)
    (hck : ∀ s > 0, ∀ t > 0, ∀ x > 0,
      (∫⁻ y in Ioi 0, d (s + t) x y * w y) =
        ∫⁻ z in Ioi 0, d s x z * (∫⁻ y in Ioi 0, d t z y * w y))
    (hsmall : ∀ x > 0, ∀ A : Set ℝ, IsOpen A → x ∈ A → A ⊆ Ioi 0 →
      Tendsto (fun s : Time => ∫⁻ y in A, d s x y) (𝓝[>] (0 : Time)) (𝓝 1))
    (ha : ∀ t > 0, (fun x => ∫⁻ y in Ioi 0, d t x y * w y)
      =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun x => c t * w x)
    {t : Time} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    (∫⁻ y in Ioi 0, d t x y * w y) = c t * w x := by
  let V (s : Time) (z : ℝ) := ∫⁻ y in Ioi 0, d s z y * w y
  change V t x = c t * w x
  have hVle : V t x ≤ c t * w x := le_of_ae_eq_of_lowerSemicontinuousOn
    (lowerSemicontinuousOn_lintegral_killedDensity (hd t) hw (hcont t ht) hwFin)
    (continuousOn_const.ennreal_mul hwCont (fun _ hy => Or.inr (hwFin _ hy))
      (fun _ _ => Or.inr (hcFin t))) (ha t ht) hx
  have hCompose (s : Time) (hs : 0 < s) (hst : s < t) :
      V t x = c (t - s) * V s x := by
    have hst' : 0 < t - s := tsub_pos_of_lt hst
    have hsplit : s + (t - s) = t := add_tsub_cancel_of_le hst.le
    calc
      V t x = V (s + (t - s)) x := congrArg (fun u => V u x) hsplit.symm
      _ = ∫⁻ z in Ioi 0, d s x z * V (t - s) z :=
        hck s hs (t - s) hst' x hx
      _ = ∫⁻ z in Ioi 0, c (t - s) * (d s x z * w z) := by
        apply lintegral_congr_ae
        filter_upwards [ha (t - s) hst'] with z hz
        rw [show V (t - s) z = c (t - s) * w z from hz]
        ac_rfl
      _ = c (t - s) * V s x :=
        lintegral_const_mul _ (show Measurable (fun z => d s x z * w z) from
          ((hd s).comp (measurable_const.prodMk measurable_id)).mul hw)
  refine le_antisymm hVle ?_
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (hcPos t ht)) (Or.inl (hcFin t))]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hn : {y : ℝ | 0 < y ∧ r < w y} ∈ 𝓝 x := by
    have hwo := ((hwCont x hx).continuousAt (Ioi_mem_nhds hx)).eventually (Ioi_mem_nhds hr)
    exact (show ∀ᶠ y : ℝ in 𝓝 x, 0 < y from Ioi_mem_nhds hx).and hwo
  obtain ⟨A, hA, ho, hxA⟩ := mem_nhds_iff.mp hn
  have hsub : A ⊆ Ioi (0 : ℝ) := fun _ hy => (hA hy).1
  have hlower (s : Time) : r * (∫⁻ y in A, d s x y) ≤ V s x := by
    have hdx : Measurable (d s x) := (hd s).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hdx]
    calc
      (∫⁻ y in A, r * d s x y) ≤ ∫⁻ y in A, d s x y * w y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) ho.measurableSet] with y hy
        rw [mul_comm r]
        gcongr
        exact (hA hy).2.le
      _ ≤ V s x := lintegral_mono_set hsub
  have hfactor : Tendsto (fun s : Time => c (t - s)) (𝓝[>] (0 : Time)) (𝓝 (c t)) := by
    have h : Continuous (fun s : Time => c (t - s)) :=
      hc.comp (continuous_const.sub continuous_id : Continuous (fun s : Time => t - s))
    have hs : Tendsto (fun s : Time => c (t - s)) (𝓝[>] (0 : Time)) (𝓝 (c (t - 0))) :=
      h.continuousAt.continuousWithinAt
    simpa only [tsub_zero] using hs
  have hm := ENNReal.Tendsto.const_mul (hsmall x hx A ho hxA hsub) (Or.inl one_ne_zero :
    (1 : ℝ≥0∞) ≠ 0 ∨ r ≠ ∞)
  have hlim := ENNReal.Tendsto.mul hfactor (Or.inl (hcPos t ht)) hm (Or.inr (hcFin t))
  have hlt : ∀ᶠ s : Time in 𝓝[>] (0 : Time), s < t :=
    nhdsWithin_le_nhds (Iio_mem_nhds ht)
  have hbound : c t * r ≤ V t x := by
    apply le_of_tendsto (by simpa only [mul_one] using hlim)
    filter_upwards [self_mem_nhdsWithin, hlt] with s hs hst
    rw [hCompose s hs hst]
    gcongr
    exact hlower s
  exact (ENNReal.le_div_iff_mul_le (Or.inl (hcPos t ht)) (Or.inl (hcFin t))).mpr
    (by simpa only [mul_comm] using hbound)

end MatrixBMDrift
