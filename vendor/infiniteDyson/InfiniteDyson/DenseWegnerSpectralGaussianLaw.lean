module

public import InfiniteDyson.DenseWegnerAngularDensity
public import InfiniteDyson.FiniteNaturalRestartAgreement
public import InfiniteDyson.DenseWegnerSpectralGaussianRadial
public import InfiniteDyson.DenseWegnerSpectralMeasConfiguration
public import InfiniteDyson.DenseWegnerSourceWeylComplete

/-! A strict diagonal-source Gaussian matrix law is identified using the
exact finite chamber density. The reference matrix measure is the
literal Lebesgue measure on independent Hermitian entries. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory CauchyMoments InterlacingDiffusions
open scoped ENNReal NNReal BigOperators

namespace InfiniteDyson

noncomputable section

private theorem denseWegnerAngularWeight_eq_weyl_weight {n : ℕ}
    {t : Time} (ht : t ≠ 0) (x y : StrictY n) :
    denseWegnerAngularWeight t x y =
      ENNReal.ofReal (eigenvalueVandermonde (fun i => x.val i / (t : ℝ))) *
        (denseWegnerGaussianRadial (t : ℝ) (hermitianDiagonal y.val) *
          denseSourceWeylWeight (fun i => x.val i / (t : ℝ)) y.val) := by
  let b : Fin n → ℝ := fun i => x.val i / (t : ℝ)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hb : StrictMono b := fun i j hij => div_lt_div_of_pos_right (x.property hij) htR
  have hV := eigenvalueVandermonde_pos_of_strictMono b hb
  rw [denseWegnerGaussianRadial_diagonal _ _ y.property.monotone,
    denseSourceWeylWeight_factor _ _ y.property]
  unfold denseWegnerAngularWeight chamberVandermonde
  rw [vandermonde, Matrix.det_vandermonde]
  change _ = ENNReal.ofReal (eigenvalueVandermonde b) *
    (_ * (ENNReal.ofReal (eigenvalueVandermonde y.val) *
      ENNReal.ofReal (exponentialDet b y.val / eigenvalueVandermonde b)))
  have hCancel : ENNReal.ofReal (eigenvalueVandermonde b) *
      ENNReal.ofReal (exponentialDet b y.val / eigenvalueVandermonde b) =
      ENNReal.ofReal (exponentialDet b y.val) := by
    rw [← ENNReal.ofReal_mul hV.le]
    congr 1
    exact mul_div_cancel₀ _ hV.ne'
  rw [← hCancel]
  simp only [eigenvalueVandermonde]
  ac_rfl

/-- Identification of the true configuration image from the exact
diagonal-source angular integration formula and the entry density. -/
theorem denseWegnerSpectralImage_eq_gaussianDyson_of_source_density {n : ℕ}
    {t : Time} (ht : t ≠ 0) (x : StrictY n)
    (μ : Measure (HermitianMatrix n)) [IsProbabilityMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hDensity : μ = (hermitianEntryMeasure n).withDensity (fun H =>
      c * denseWegnerGaussianRadial (t : ℝ) H *
        denseSourceTilt (fun i => x.val i / (t : ℝ)) H)) :
    denseWegnerSpectralImage μ =
      (gaussianDyson n t x).map strictChamberConfiguration := by
  let b : Fin n → ℝ := fun i => x.val i / (t : ℝ)
  let d := ENNReal.ofReal (denseSourceWeylConstant n)
  let v := ENNReal.ofReal (eigenvalueVandermonde b)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hb : StrictMono b := fun i j hij => div_lt_div_of_pos_right (x.property hij) htR
  have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (eigenvalueVandermonde_pos_of_strictMono b hb)).ne'
  have hv' : v ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν := (chamberVolume n).withDensity (fun y => (c * d / v) * denseWegnerAngularWeight t x y)
  have hSpectral : denseWegnerSpectralImage μ = ν.map strictChamberConfiguration := by
    ext s hs
    let f : Configuration → ℝ≥0∞ := s.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hs
    let F : HermitianMatrix n → ℝ≥0∞ := fun H =>
      denseWegnerGaussianRadial (t : ℝ) H * f (denseWegnerSpectralConfiguration H)
    have hF : Measurable F := (measurable_denseWegnerGaussianRadial _).mul
      (hf.comp (measurable_denseWegnerSpectralConfiguration n))
    have hFclass : HermitianClassFunction F := by
      intro U H
      simp only [F, denseWegnerGaussianRadial_classFunction _ U H,
        denseWegnerSpectralConfiguration_classFunction n U H]
    unfold denseWegnerSpectralImage
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change (∫⁻ y, f y ∂μ.map denseWegnerSpectralConfiguration) =
      (∫⁻ y, f y ∂ν.map strictChamberConfiguration)
    rw [lintegral_map hf (measurable_denseWegnerSpectralConfiguration n),
      lintegral_map hf (continuous_strictChamberConfiguration n).measurable, hDensity]
    change (∫⁻ H, f (denseWegnerSpectralConfiguration H) ∂
      (hermitianEntryMeasure n).withDensity (fun H => c * denseWegnerGaussianRadial (t : ℝ) H *
        denseSourceTilt b H)) = _
    have hm : Measurable (fun H : HermitianMatrix n => c *
        denseWegnerGaussianRadial (t : ℝ) H * denseSourceTilt b H) :=
      (measurable_const.mul (measurable_denseWegnerGaussianRadial _)).mul
        (measurable_denseSourceTilt b)
    have hg : Measurable (fun H => f (denseWegnerSpectralConfiguration (N := n) H)) :=
      hf.comp (measurable_denseWegnerSpectralConfiguration n)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
    calc
      _ = c * (∫⁻ H, denseSourceTilt b H * F H ∂hermitianEntryMeasure n) := by
        have hprod : Measurable (fun H => denseSourceTilt b H * F H) :=
          (measurable_denseSourceTilt b).mul hF
        rw [← lintegral_const_mul c hprod]
        apply lintegral_congr
        intro H
        change (c * denseWegnerGaussianRadial (t : ℝ) H * denseSourceTilt b H) *
          f (denseWegnerSpectralConfiguration H) = _
        dsimp only [F]
        ac_rfl
      _ = c * (d * ∫⁻ y : StrictY n, denseSourceWeylWeight b y.val *
          F (hermitianDiagonal y.val) ∂chamberVolume n) := by
        rw [lintegral_chamberVolume n fun y => denseSourceWeylWeight b y * F (hermitianDiagonal y)]
        exact congrArg (fun r => c * r) (lintegral_denseSourceTilt_eq_ordered_spectral n b hb F hF hFclass)
      _ = _ := by
        dsimp only [ν]
        have hmν : Measurable (fun y => (c * d / v) * denseWegnerAngularWeight t x y) :=
          measurable_const.mul (measurable_denseWegnerAngularWeight t x)
        have hgf : Measurable (fun y : StrictY n => f (strictChamberConfiguration y)) :=
          hf.comp (continuous_strictChamberConfiguration n).measurable
        rw [lintegral_withDensity_eq_lintegral_mul _ hmν hgf]
        rw [← mul_assoc, ← lintegral_const_mul' (c * d)]
        · apply lintegral_congr
          intro y
          have hWeight := denseWegnerAngularWeight_eq_weyl_weight ht x y
          change _ = ((c * d / v) * denseWegnerAngularWeight t x y) *
            f (strictChamberConfiguration y)
          rw [hWeight]
          have hCancel : c * d / v * v = c * d := ENNReal.div_mul_cancel hv hv'
          change _ = (c * d / v *
            (v * (denseWegnerGaussianRadial (t : ℝ) (hermitianDiagonal y.val) *
              denseSourceWeylWeight b y.val))) * f (strictChamberConfiguration y)
          rw [← mul_assoc (c * d / v) v, hCancel]
          dsimp only [F, Pi.mul_apply]
          rw [denseWegnerSpectralConfiguration_diagonal]
          change _ = _ * f (Configuration.ofTuple y.val)
          ac_rfl
        · exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have hMapped : IsProbabilityMeasure (denseWegnerSpectralImage μ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_denseWegnerSpectralConfiguration n).aemeasurable).mpr
      inferInstance
  rw [hSpectral] at hMapped
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (continuous_strictChamberConfiguration n).measurable.aemeasurable).mp
      hMapped
  rw [hSpectral, eq_gaussianDyson_of_angular_density ht x ν rfl]

end

end InfiniteDyson
