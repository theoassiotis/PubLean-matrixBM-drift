module

public import InfiniteDyson.DenseSaddleAmplitudeBounds
public import InfiniteDyson.DenseSaddleVerticalShiftIntegrated

/-! The source's optional-origin subtraction removes the crossing pole
on each actual chart, including charts that meet the vertical line. -/

@[expose] public section

open Filter Set MeasureTheory

namespace InfiniteDyson

theorem denseVerticalSourceKernel_false_eq (a : ℕ → ℝ) (N : ℕ) (t x : ℝ) (z w : ℂ) :
    denseVerticalSourceKernel a N false t x z w = denseSaddleQuotient a N t x z w / (w - z) := by
  simp [denseVerticalSourceKernel, denseVerticalShiftNumerator, denseSaddleQuotient]

theorem denseVerticalSourceKernel_true_eq_add (a : ℕ → ℝ) (N : ℕ) (t x : ℝ)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ z) :
    denseVerticalSourceKernel a N true t x z w = denseVerticalSourceKernel a N false t x z w +
      denseSaddleQuotient a N t x z w / z := by
  rw [denseVerticalSourceKernel_false_eq]
  simp only [denseVerticalSourceKernel, denseVerticalShiftNumerator, Bool.true_eq, ↓reduceIte, pow_one]
  change denseSaddleQuotient a N t x z w * (w / z) / (w - z) = _
  field_simp [sub_ne_zero.mpr hw]
  ring

theorem ae_denseVerticalLinePoint_ne_chart (A : Set ℝ) {Z : ℝ → ℂ}
    (hZ : Measurable Z) (u : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (A ×ˢ (univ : Set ℝ)),
      denseVerticalLinePoint u p.2 ≠ Z p.1 := by
  have hSet : MeasurableSet {p : ℝ × ℝ | denseVerticalLinePoint u p.2 ≠ Z p.1} := by
    have hw : Measurable (fun p : ℝ × ℝ => denseVerticalLinePoint u p.2) := by
      unfold denseVerticalLinePoint
      fun_prop
    exact (measurableSet_eq_fun hw (hZ.comp measurable_fst)).compl
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  exact Eventually.of_forall (fun r => by
    have hAE : ∀ᵐ s : ℝ, s ≠ (Z r).im := Measure.ae_ne volume _
    filter_upwards [hAE] with s hs
    intro he
    exact hs (by simpa [denseVerticalLinePoint, Complex.mul_im] using congrArg Complex.im he))

/-- The genuine, jointly integrable origin correction agrees almost
everywhere with subtracting the two rational source amplitudes. -/
theorem denseVerticalChart_true_integrable_and_norm_integral_le
    (a : ℕ → ℝ) (N : ℕ) (t x u : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    {Z g : ℝ → ℂ} (hZ : Measurable Z) (hz : ∀ r ∈ A, Z r ≠ 0)
    (hBase : IntegrableOn (denseVerticalChartIntegrand a N false t x Z g u)
      (A ×ˢ (univ : Set ℝ)))
    (hCorrection : IntegrableOn (fun p : ℝ × ℝ =>
      g p.1 * (denseSaddleQuotient a N t x (Z p.1) (denseVerticalLinePoint u p.2) / Z p.1))
        (A ×ˢ (univ : Set ℝ))) :
    IntegrableOn (denseVerticalChartIntegrand a N true t x Z g u) (A ×ˢ (univ : Set ℝ)) ∧
      (∫ p in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N true t x Z g u p‖) ≤
        (∫ p in A ×ˢ (univ : Set ℝ), ‖denseVerticalChartIntegrand a N false t x Z g u p‖) +
        (∫ p in A ×ˢ (univ : Set ℝ),
          ‖g p.1 * (denseSaddleQuotient a N t x (Z p.1) (denseVerticalLinePoint u p.2) / Z p.1)‖) := by
  let f := denseVerticalChartIntegrand a N false t x Z g u
  let h := fun p : ℝ × ℝ => g p.1 *
    (denseSaddleQuotient a N t x (Z p.1) (denseVerticalLinePoint u p.2) / Z p.1)
  have he : denseVerticalChartIntegrand a N true t x Z g u =ᵐ[volume.restrict (A ×ˢ (univ : Set ℝ))]
      fun p => f p + h p := by
    filter_upwards [ae_denseVerticalLinePoint_ne_chart A hZ u,
      ae_restrict_mem (hA.prod MeasurableSet.univ)] with p hPole hmem
    unfold denseVerticalChartIntegrand f h
    rw [denseVerticalSourceKernel_true_eq_add a N t x (hz p.1 hmem.1) hPole, mul_add]
    rfl
  have hi : IntegrableOn (denseVerticalChartIntegrand a N true t x Z g u) (A ×ˢ (univ : Set ℝ)) :=
    (hBase.add hCorrection).congr he.symm
  refine ⟨hi, ?_⟩
  rw [← integral_add hBase.norm hCorrection.norm]
  exact integral_mono_ae hi.norm (hBase.norm.add hCorrection.norm)
    (he.mono fun p hp => by
      change ‖denseVerticalChartIntegrand a N true t x Z g u p‖ ≤ ‖f p‖ + ‖h p‖
      rw [hp]
      exact norm_add_le _ _)

end InfiniteDyson
