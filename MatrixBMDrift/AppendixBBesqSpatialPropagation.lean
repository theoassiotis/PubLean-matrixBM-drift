module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-! Absolute terminal pairings imply backward integrability for positive
physical threshold transfers. All integrals use the positive scalar carrier.
The terminal function is arbitrary and may change sign. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- The positive part of one physical scalar threshold link. -/
def positiveThresholdTransfer (w : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x ≤ y then w x else 0

/-- Positive forward accumulation of a weighted physical source. -/
def positiveThresholdForward (f w : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Ioo (0:ℝ) y, f x * w x

/-- The physical positive-carrier integral of the weak threshold link equals
its open-interval forward formula; the endpoint is Lebesgue null. -/
theorem positiveThresholdTransfer_forward_eq (f w : ℝ → ℝ) (y : ℝ) :
    (∫ x in Ioi (0:ℝ), f x * positiveThresholdTransfer w x y) =
      positiveThresholdForward f w y := by
  have he : (fun x => f x * positiveThresholdTransfer w x y) =
      (Iic y).indicator (fun x => f x * w x) := by
    ext x
    by_cases hxy : x ≤ y <;> simp [positiveThresholdTransfer, hxy]
  rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic y ∩ Ioi (0:ℝ) = Ioc 0 y := by ext x; simp [and_comm]
  rw [hs, integral_Ioc_eq_integral_Ioo]
  rfl

/-- Local forward L1 is precisely the L1 needed for the physical threshold
column on the positive carrier. -/
theorem positiveThresholdTransfer_forward_integrable {f w : ℝ → ℝ} {y : ℝ}
    (hi : IntegrableOn (fun x => f x * w x) (Ioo (0:ℝ) y)) :
    IntegrableOn (fun x => f x * positiveThresholdTransfer w x y) (Ioi (0:ℝ)) := by
  have he : (fun x => f x * positiveThresholdTransfer w x y) =
      (Iic y).indicator (fun x => f x * w x) := by
    ext x
    by_cases hxy : x ≤ y <;> simp [positiveThresholdTransfer, hxy]
  rw [he, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet]
  have hs : Iic y ∩ Ioi (0:ℝ) = Ioc 0 y := by ext x; simp [and_comm]
  rw [hs]
  exact hi.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Positive forward threshold accumulation is measurable without any
global source integrability assumption. -/
theorem positiveThresholdForward_measurable {f w : ℝ → ℝ}
    (hf : Measurable f) (hw : Measurable w) :
    Measurable (positiveThresholdForward f w) := by
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 * positiveThresholdTransfer w p.1 p.2) := by
    apply Measurable.mul (hf.comp measurable_fst)
    exact (hw.comp measurable_fst).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  have H : Measurable (fun y => ∫ x in Ioi (0:ℝ), f x * positiveThresholdTransfer w x y) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  simpa only [positiveThresholdTransfer_forward_eq] using H

/-- Fubini with the absolute terminal pairing as its only global L1 input.
This applies to cumulative physical kernels as well as adjacent links. -/
theorem nonnegativeForward_absoluteTerminal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f) (hg : Measurable g)
    (hK0 : ∀ y, ∀ᵐ x ∂μ, 0 ≤ K x y) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hcol : ∀ y, Integrable (fun x => f x * K x y) μ)
    (hterminal : Integrable (fun y => (∫ x, f x * K x y ∂μ) * |g y|) ν) :
    Integrable (fun p : X × Y => f p.1 * K p.1 p.2 * g p.2) (μ.prod ν) ∧
    Integrable (fun x => f x * (∫ y, K x y * g y ∂ν)) μ ∧
    (∫ x, f x * (∫ y, K x y * g y ∂ν) ∂μ) =
      ∫ y, (∫ x, f x * K x y ∂μ) * g y ∂ν := by
  have hm : Measurable (fun p : X × Y => f p.1 * K p.1 p.2 * g p.2) :=
    ((hf.comp measurable_fst).mul hK).mul (hg.comp measurable_snd)
  have he (y : Y) :
      (∫ x, ‖f x * K x y * g y‖ ∂μ) = (∫ x, f x * K x y ∂μ) * |g y| := by
    calc
      _ = ∫ x, (f x * K x y) * |g y| ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf0, hK0 y] with x hfx hkx
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfx, abs_of_nonneg hkx]
      _ = _ := integral_mul_const _ _
  have hi : Integrable (fun p : X × Y => f p.1 * K p.1 p.2 * g p.2) (μ.prod ν) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun y => (hcol y).mul_const (g y)), ?_⟩
    simpa only [he] using hterminal
  have heleft (x : X) :
      (∫ y, f x * K x y * g y ∂ν) = f x * (∫ y, K x y * g y ∂ν) := by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  refine ⟨hi, ?_, ?_⟩
  · simpa only [heleft] using hi.integral_prod_left
  · calc
      _ = ∫ x, ∫ y, f x * K x y * g y ∂ν ∂μ := by simp only [heleft]
      _ = ∫ y, ∫ x, f x * K x y * g y ∂μ ∂ν :=
        integral_integral_swap (f := fun x y => f x * K x y * g y) hi
      _ = _ := by simp only [integral_mul_const]

/-- The finite absolute forward pairing gives almost-everywhere actual
backward absolute L1, provided the source is strictly positive. -/
theorem nonnegativeForward_backward_ae
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f) (hg : Measurable g)
    (hK0 : ∀ x y, 0 ≤ K x y) (hf0 : ∀ x, 0 < f x)
    (hcol : ∀ y, Integrable (fun x => f x * K x y) μ)
    (hterminal : Integrable (fun y => (∫ x, f x * K x y ∂μ) * |g y|) ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * g y) ν := by
  have hi := (nonnegativeForward_absoluteTerminal μ ν K f g hK hf hg
    (fun y => Filter.Eventually.of_forall (fun x => hK0 x y))
    (Filter.Eventually.of_forall (fun x => (hf0 x).le)) hcol hterminal).1
  filter_upwards [hi.prod_right_ae] with x hx
  convert hx.const_mul (f x)⁻¹ using 1
  ext y
  field_simp [(hf0 x).ne']

/-- Every positive forward cumulative source is nonnegative. -/
theorem positiveThresholdForward_nonneg {f w : ℝ → ℝ}
    (hf : ∀ x > 0, 0 ≤ f x) (hw : ∀ x > 0, 0 ≤ w x) (y : ℝ) :
    0 ≤ positiveThresholdForward f w y := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg (hf x hx.1) (hw x hx.1)

/-- Strict positivity of the source and weight gives a positive accumulated
mass at every strictly positive physical coordinate. -/
theorem positiveThresholdForward_pos {f w : ℝ → ℝ}
    (hf : ∀ x > 0, 0 < f x) (hw : ∀ x > 0, 0 < w x)
    {y : ℝ} (hy : 0 < y)
    (hi : IntegrableOn (fun x => f x * w x) (Ioo (0:ℝ) y)) :
    0 < positiveThresholdForward f w y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).2
  · have he : Function.support (fun x => f x * w x) ∩ Ioo (0:ℝ) y = Ioo 0 y := by
      apply inter_eq_right.mpr
      intro x hx
      exact (mul_pos (hf x hx.1) (hw x hx.1)).ne'
    rw [he, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (mul_pos (hf x hx.1) (hw x hx.1)).le

/-- Increasing the terminal threshold increases the nonnegative forward mass. -/
theorem positiveThresholdForward_mono {f w : ℝ → ℝ}
    (hf : ∀ x > 0, 0 ≤ f x) (hw : ∀ x > 0, 0 ≤ w x)
    {x y : ℝ} (hxy : x ≤ y)
    (hi : IntegrableOn (fun z => f z * w z) (Ioo (0:ℝ) y)) :
    positiveThresholdForward f w x ≤ positiveThresholdForward f w y := by
  apply setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hxy))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact mul_nonneg (hf z hz.1) (hw z hz.1)

/-- A pointwise section bound turns finite absolute forward mass into actual
backward L1 at that section, with a quantitative bound. -/
theorem nonnegativeKernel_backward_of_forward_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (K A g : Y → ℝ) (hK : Measurable K) (hg : Measurable g)
    (hK0 : ∀ y, 0 ≤ K y)
    {C : ℝ} (hbound : ∀ y, K y ≤ C * A y)
    (hterminal : Integrable (fun y => A y * |g y|) μ) :
    Integrable (fun y => K y * g y) μ ∧
    Integrable (fun y => K y * |g y|) μ ∧
    (∫ y, K y * |g y| ∂μ) ≤ C * (∫ y, A y * |g y| ∂μ) := by
  have hb : ∀ y, ‖K y * g y‖ ≤ C * (A y * |g y|) := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 y)]
    calc
      _ ≤ C * A y * |g y| := mul_le_mul_of_nonneg_right (hbound y) (abs_nonneg _)
      _ = _ := by ring
  have hi : Integrable (fun y => K y * g y) μ :=
    (hterminal.const_mul C).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall hb)
  have ha : Integrable (fun y => K y * |g y|) μ := by
    simpa only [abs_mul, abs_of_nonneg (hK0 _)] using hi.abs
  refine ⟨hi, ha, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono ha (hterminal.const_mul C)
  intro y
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 _)] using hb y

/-- The absolute terminal pairing with a strictly positive physical forward
source controls the backward threshold integral at *every* positive start.
This upgrades the almost-everywhere conclusion of Fubini without assuming
integrability of the terminal column at zero. -/
theorem positiveThresholdTransfer_backward_integrable
    {f w g : ℝ → ℝ}
    (hf : ∀ z > 0, 0 < f z) (hw : ∀ z > 0, 0 < w z)
    (hg : Measurable g)
    (hlocal : ∀ y > 0, IntegrableOn (fun z => f z * w z) (Ioo (0:ℝ) y))
    (hterminal : IntegrableOn (fun y => positiveThresholdForward f w y * |g y|)
      (Ioi (0:ℝ))) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => positiveThresholdTransfer w x y * g y) (Ioi (0:ℝ)) ∧
    IntegrableOn (fun y => positiveThresholdTransfer w x y * |g y|) (Ioi (0:ℝ)) := by
  have hA := positiveThresholdForward_pos hf hw hx (hlocal x hx)
  have hm : Measurable (positiveThresholdTransfer w x) := by
    change Measurable (fun y => if x ≤ y then w x else 0)
    exact measurable_const.ite measurableSet_Ici measurable_const
  have hbound (y : ℝ) : positiveThresholdTransfer w x y ≤
      (w x / positiveThresholdForward f w x) * positiveThresholdForward f w y := by
    unfold positiveThresholdTransfer
    split_ifs with hxy
    · have hmono := positiveThresholdForward_mono (fun z hz => (hf z hz).le)
        (fun z hz => (hw z hz).le) hxy (hlocal y (hx.trans_le hxy))
      calc
        w x = (w x / positiveThresholdForward f w x) * positiveThresholdForward f w x := by
          field_simp [hA.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (div_nonneg (hw x hx).le hA.le)
    · exact mul_nonneg (div_nonneg (hw x hx).le hA.le)
        (positiveThresholdForward_nonneg (fun z hz => (hf z hz).le)
          (fun z hz => (hw z hz).le) y)
  have hK0 (y : ℝ) : 0 ≤ positiveThresholdTransfer w x y := by
    unfold positiveThresholdTransfer
    split_ifs
    · exact (hw x hx).le
    · exact le_rfl
  have H := nonnegativeKernel_backward_of_forward_bound (volume.restrict (Ioi (0:ℝ)))
    (positiveThresholdTransfer w x) (positiveThresholdForward f w) g hm hg hK0
    hbound hterminal
  exact ⟨H.1, H.2.1⟩

/-- Exact signed forward/backward duality for one physical link. Its only
global integrability hypothesis is the absolute terminal forward pairing. -/
theorem positiveThresholdTransfer_backward_pairing
    {f w g : ℝ → ℝ} (hfm : Measurable f) (hwm : Measurable w) (hgm : Measurable g)
    (hf : ∀ z > 0, 0 ≤ f z) (hw : ∀ z > 0, 0 ≤ w z)
    (hlocal : ∀ y > 0, IntegrableOn (fun z => f z * w z) (Ioo (0:ℝ) y))
    (hterminal : IntegrableOn (fun y => positiveThresholdForward f w y * |g y|)
      (Ioi (0:ℝ))) :
    IntegrableOn (fun x => f x *
      (∫ y in Ioi (0:ℝ), positiveThresholdTransfer w x y * g y)) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), f x *
      (∫ y in Ioi (0:ℝ), positiveThresholdTransfer w x y * g y)) =
        ∫ y in Ioi (0:ℝ), positiveThresholdForward f w y * g y := by
  have hKm : Measurable (Function.uncurry (positiveThresholdTransfer w)) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then w p.1 else 0)
    exact (hwm.comp measurable_fst).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hK0 (y : ℝ) : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      0 ≤ positiveThresholdTransfer w x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold positiveThresholdTransfer
    split_ifs
    · exact hw x hx
    · exact le_rfl
  have hf0 : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hf x hx
  have hcol (y : ℝ) : IntegrableOn
      (fun x => f x * positiveThresholdTransfer w x y) (Ioi (0:ℝ)) := by
    apply positiveThresholdTransfer_forward_integrable
    by_cases hy : 0 < y
    · exact hlocal y hy
    · have he : Ioo (0:ℝ) y = ∅ := Ioo_eq_empty hy
      simp [he]
  have ht : Integrable (fun y =>
      (∫ x in Ioi (0:ℝ), f x * positiveThresholdTransfer w x y) * |g y|)
      (volume.restrict (Ioi (0:ℝ))) := by
    simpa only [IntegrableOn, positiveThresholdTransfer_forward_eq] using hterminal
  have H := nonnegativeForward_absoluteTerminal
    (volume.restrict (Ioi (0:ℝ))) (volume.restrict (Ioi (0:ℝ)))
    (positiveThresholdTransfer w) f g hKm hfm hgm hK0 hf0 hcol ht
  exact ⟨H.2.1, by simpa only [positiveThresholdTransfer_forward_eq] using H.2.2⟩

/-- Absolute forward mass equals the positive backward absolute mass. This is
the receiving induction step for finitely many positive physical links. -/
theorem positiveThresholdTransfer_backward_absolute_pairing
    {f w g : ℝ → ℝ} (hfm : Measurable f) (hwm : Measurable w) (hgm : Measurable g)
    (hf : ∀ z > 0, 0 ≤ f z) (hw : ∀ z > 0, 0 ≤ w z)
    (hlocal : ∀ y > 0, IntegrableOn (fun z => f z * w z) (Ioo (0:ℝ) y))
    (hterminal : IntegrableOn (fun y => positiveThresholdForward f w y * |g y|)
      (Ioi (0:ℝ))) :
    IntegrableOn (fun x => f x *
      (∫ y in Ioi (0:ℝ), positiveThresholdTransfer w x y * |g y|)) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), f x *
      (∫ y in Ioi (0:ℝ), positiveThresholdTransfer w x y * |g y|)) =
        ∫ y in Ioi (0:ℝ), positiveThresholdForward f w y * |g y| := by
  apply positiveThresholdTransfer_backward_pairing hfm hwm (by simpa only [Real.norm_eq_abs] using hgm.norm) hf hw hlocal
  simpa only [abs_abs] using hterminal

/-- Backward application of one positive physical threshold link. -/
def positiveThresholdBackward (w g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), positiveThresholdTransfer w x y * g y

/-- Backward physical propagation is measurable, even before L1 is known. -/
theorem positiveThresholdBackward_measurable {w g : ℝ → ℝ}
    (hw : Measurable w) (hg : Measurable g) :
    Measurable (positiveThresholdBackward w g) := by
  have hm : Measurable (fun p : ℝ × ℝ => positiveThresholdTransfer w p.1 p.2 * g p.2) := by
    apply Measurable.mul ?_ (hg.comp measurable_snd)
    exact (hw.comp measurable_fst).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Norm domination retains the actual absolute terminal pairing when a
signed terminal column is propagated backward. -/
theorem positiveThresholdBackward_absolute_integrable
    {f w g : ℝ → ℝ} (hfm : Measurable f) (hwm : Measurable w) (hgm : Measurable g)
    (hf : ∀ z > 0, 0 ≤ f z) (hw : ∀ z > 0, 0 ≤ w z)
    (hlocal : ∀ y > 0, IntegrableOn (fun z => f z * w z) (Ioo (0:ℝ) y))
    (hterminal : IntegrableOn (fun y => positiveThresholdForward f w y * |g y|)
      (Ioi (0:ℝ))) :
    IntegrableOn (fun x => f x * |positiveThresholdBackward w g x|) (Ioi (0:ℝ)) := by
  have HA := (positiveThresholdTransfer_backward_absolute_pairing hfm hwm hgm hf hw
    hlocal hterminal).1
  have hm : AEStronglyMeasurable (fun x => f x * |positiveThresholdBackward w g x|)
      (volume.restrict (Ioi (0:ℝ))) :=
    hfm.aestronglyMeasurable.mul
      (by simpa only [Real.norm_eq_abs] using
        (positiveThresholdBackward_measurable hwm hgm).aestronglyMeasurable.norm)
  apply HA.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf x hx), abs_abs]
  apply mul_le_mul_of_nonneg_left ?_ (hf x hx)
  calc
    |positiveThresholdBackward w g x| ≤
        ∫ y in Ioi (0:ℝ), ‖positiveThresholdTransfer w x y * g y‖ := by
      exact norm_integral_le_integral_norm (fun y => positiveThresholdTransfer w x y * g y)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hk : 0 ≤ positiveThresholdTransfer w x y := by
        unfold positiveThresholdTransfer
        split_ifs
        · exact hw x hx
        · exact le_rfl
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]

end MatrixBMDrift.AppendixB
