module

public import InfiniteDyson.DenseSaddleVerticalShiftIntegrated

/-! Actual joint integrability on a vertical line strictly to the right
of a finite compact outer chart, for the finite polynomial kernel. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- Exact factorization through any genuine reference point. -/
theorem denseVerticalShiftNumerator_factor
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) {z z₀ : ℂ}
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0)
    (hQ₀ : denseSaddlePairedPolynomial a N z₀ ≠ 0)
    (hz : ε = true → z ≠ 0) (hz₀ : ε = true → z₀ ≠ 0) (w : ℂ) :
    denseVerticalShiftNumerator a N ε t x z w =
      denseVerticalShiftNumerator a N ε t x z₀ w * denseVerticalShiftNumerator a N ε t x z z₀ := by
  have he : Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z₀) *
      Complex.exp (denseSaddleQuadraticPhase t x z₀ - denseSaddleQuadraticPhase t x z) =
        Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hp : (w / z₀) ^ (if ε then 1 else 0 : ℕ) * (z₀ / z) ^ (if ε then 1 else 0 : ℕ) =
      (w / z) ^ (if ε then 1 else 0 : ℕ) := by
    cases ε
    · simp
    · simp only [↓reduceIte, pow_one]
      field_simp [hz rfl, hz₀ rfl]
  have hratio : (denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z₀) *
      (denseSaddlePairedPolynomial a N z₀ / denseSaddlePairedPolynomial a N z) =
        denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z := by field_simp
  symm
  unfold denseVerticalShiftNumerator
  calc
    _ = (Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z₀) *
        Complex.exp (denseSaddleQuadraticPhase t x z₀ - denseSaddleQuadraticPhase t x z)) *
      ((denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z₀) *
        (denseSaddlePairedPolynomial a N z₀ / denseSaddlePairedPolynomial a N z)) *
      ((w / z₀) ^ (if ε then 1 else 0 : ℕ) * (z₀ / z) ^ (if ε then 1 else 0 : ℕ)) := by ring
    _ = _ := by rw [he, hratio, hp]

/-- Continuity of the coefficient in the reference-point factorization
only requires the literal polynomial and origin exclusions on the chart. -/
theorem continuousOn_denseVerticalShiftCoefficient
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) (z₀ : ℂ)
    {Z : ℝ → ℂ} {A B₀ : ℝ} (hZ : ContinuousOn Z (Icc A B₀))
    (hQ : ∀ r ∈ Icc A B₀, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hz : ∀ r ∈ Icc A B₀, ε = true → Z r ≠ 0) :
    ContinuousOn (fun r => denseVerticalShiftNumerator a N ε t x (Z r) z₀) (Icc A B₀) := by
  have hQuad : Continuous (denseSaddleQuadraticPhase t x) := by unfold denseSaddleQuadraticPhase; fun_prop
  have hPoly : Continuous (denseSaddlePairedPolynomial a N) := by unfold denseSaddlePairedPolynomial; fun_prop
  have hE : ContinuousOn (fun r => Complex.exp (denseSaddleQuadraticPhase t x z₀ - denseSaddleQuadraticPhase t x (Z r)))
      (Icc A B₀) := (continuousOn_const.sub (hQuad.comp_continuousOn hZ)).cexp
  have hR : ContinuousOn (fun r => denseSaddlePairedPolynomial a N z₀ / denseSaddlePairedPolynomial a N (Z r))
      (Icc A B₀) := continuousOn_const.div (hPoly.comp_continuousOn hZ) hQ
  cases ε
  · simpa only [denseVerticalShiftNumerator, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, Pi.mul_def] using hE.mul hR
  · have hO : ContinuousOn (fun r => z₀ / Z r) (Icc A B₀) :=
      continuousOn_const.div hZ (fun r hr => hz r hr rfl)
    simpa only [denseVerticalShiftNumerator, ↓reduceIte, pow_one, Pi.mul_def] using (hE.mul hR).mul hO

/-- A compact finite chart and an integrable tangent have an actual
jointly absolutely integrable right-line contour amplitude. The uniform
pole gap and coefficient bounds are proved from compactness. -/
theorem integrableOn_denseVerticalChartIntegrand_right
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {Z g : ℝ → ℂ} {A B₀ B : ℝ} (hZ : ContinuousOn Z (Icc A B₀))
    (hg : IntegrableOn g (Icc A B₀))
    (hQ : ∀ r ∈ Icc A B₀, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hz : ∀ r ∈ Icc A B₀, ε = true → Z r ≠ 0)
    (hRight : ∀ r ∈ Icc A B₀, (Z r).re < B) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g B) (Icc A B₀ ×ˢ (univ : Set ℝ)) := by
  by_cases hab : A ≤ B₀
  · let z₀ := Z A
    have hA : A ∈ Icc A B₀ := ⟨le_rfl, hab⟩
    have hQ₀ := hQ A hA
    have hz₀ := hz A hA
    obtain ⟨K, κ, hK, hκ, hG⟩ := exists_denseVerticalShiftNumerator_gaussian_strip
      a N ε ht x z₀ hQ₀ (abs_nonneg B)
    let coeff := fun r => denseVerticalShiftNumerator a N ε t x (Z r) z₀
    have hc := continuousOn_denseVerticalShiftCoefficient a N ε t x z₀ hZ hQ hz
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hsep : ContinuousOn (fun r => (B - (Z r).re)⁻¹) (Icc A B₀) :=
      (continuousOn_const.sub (Complex.continuous_re.comp_continuousOn hZ)).inv₀
        (fun r hr => (sub_pos.mpr (hRight r hr)).ne')
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hsep
    let C := |M| * |D| * K
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hμ : (volume : Measure (ℝ × ℝ)).restrict (Icc A B₀ ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Icc A B₀)).prod volume := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    have hmajor : Integrable (fun p : ℝ × ℝ => (‖g p.1‖ * C) * Real.exp (-κ * p.2 ^ 2))
        ((volume.restrict (Icc A B₀)).prod volume) :=
      (hg.norm.mul_const C).mul_prod (integrable_exp_neg_mul_sq hκ)
    have hZm : AEStronglyMeasurable (fun p : ℝ × ℝ => Z p.1)
        ((volume.restrict (Icc A B₀)).prod volume) := (hZ.aestronglyMeasurable measurableSet_Icc).comp_fst
    have hCm : AEStronglyMeasurable (fun p : ℝ × ℝ => coeff p.1)
        ((volume.restrict (Icc A B₀)).prod volume) := (hc.aestronglyMeasurable measurableSet_Icc).comp_fst
    have hWm : AEStronglyMeasurable (fun p : ℝ × ℝ => denseVerticalLinePoint B p.2)
        ((volume.restrict (Icc A B₀)).prod volume) := by unfold denseVerticalLinePoint; fun_prop
    have hFm : AEStronglyMeasurable (fun p : ℝ × ℝ => denseVerticalShiftNumerator a N ε t x z₀
        (denseVerticalLinePoint B p.2)) ((volume.restrict (Icc A B₀)).prod volume) :=
      (differentiable_denseVerticalShiftNumerator a N ε t x z₀).continuous.comp_aestronglyMeasurable hWm
    have hfactMeas := (((hg.aestronglyMeasurable.comp_fst.mul hFm).mul hCm).mul (hWm.sub hZm).inv₀)
    have hfact : (fun p : ℝ × ℝ => g p.1 * denseVerticalShiftNumerator a N ε t x z₀ (denseVerticalLinePoint B p.2) *
        coeff p.1 * (denseVerticalLinePoint B p.2 - Z p.1)⁻¹) =ᵐ[(volume.restrict (Icc A B₀)).prod volume]
        denseVerticalChartIntegrand a N ε t x Z g B := by
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc A B₀)).prod volume, p.1 ∈ Icc A B₀ := by
        rw [← hμ]
        exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono (fun p hp => hp.1)
      filter_upwards [hmem] with p hp
      unfold denseVerticalChartIntegrand denseVerticalSourceKernel
      rw [denseVerticalShiftNumerator_factor a N ε t x (hQ p.1 hp) hQ₀ (hz p.1 hp) hz₀]
      dsimp only [coeff]
      ring
    rw [IntegrableOn, hμ]
    apply hmajor.mono' (hfactMeas.congr hfact)
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc A B₀)).prod volume, p.1 ∈ Icc A B₀ := by
      rw [← hμ]
      exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono (fun p hp => hp.1)
    filter_upwards [hmem, hfact] with p hp hEq
    rw [← hEq, norm_mul, norm_mul, norm_mul, norm_inv]
    have hCoeff : ‖coeff p.1‖ ≤ |M| := (hM p.1 hp).trans (le_abs_self M)
    have hF := hG B p.2 le_rfl
    have hgap : 0 < B - (Z p.1).re := sub_pos.mpr (hRight p.1 hp)
    have hden : B - (Z p.1).re ≤ ‖denseVerticalLinePoint B p.2 - Z p.1‖ := by
      have hh := Complex.abs_re_le_norm (denseVerticalLinePoint B p.2 - Z p.1)
      have hr : (denseVerticalLinePoint B p.2 - Z p.1).re = B - (Z p.1).re := by
        simp [denseVerticalLinePoint, Complex.sub_re, Complex.mul_re]
      rw [hr] at hh
      exact (le_abs_self _).trans hh
    have hInv : ‖denseVerticalLinePoint B p.2 - Z p.1‖⁻¹ ≤ |D| := by
      calc
        _ ≤ (B - (Z p.1).re)⁻¹ := inv_anti₀ hgap hden
        _ = ‖(B - (Z p.1).re)⁻¹‖ := (Real.norm_of_nonneg (by positivity)).symm
        _ ≤ |D| := (hD p.1 hp).trans (le_abs_self D)
    dsimp only [C]
    calc
      _ ≤ ‖g p.1‖ * (K * Real.exp (-κ * p.2 ^ 2)) * |M| * |D| := by
        gcongr
      _ = _ := by ring
  · have hempty : Icc A B₀ = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    simp [hempty]

/-- The equivalent interval-integrable tangent interface, including an
empty or oppositely ordered chart window. -/
theorem integrableOn_denseVerticalChartIntegrand_right_of_intervalIntegrable
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {Z g : ℝ → ℂ} {A B₀ B : ℝ} (hZ : ContinuousOn Z (Icc A B₀))
    (hg : IntervalIntegrable g volume A B₀)
    (hQ : ∀ r ∈ Icc A B₀, denseSaddlePairedPolynomial a N (Z r) ≠ 0)
    (hz : ∀ r ∈ Icc A B₀, ε = true → Z r ≠ 0)
    (hRight : ∀ r ∈ Icc A B₀, (Z r).re < B) :
    IntegrableOn (denseVerticalChartIntegrand a N ε t x Z g B) (Icc A B₀ ×ˢ (univ : Set ℝ)) := by
  apply integrableOn_denseVerticalChartIntegrand_right a N ε ht x hZ _ hQ hz hRight
  by_cases hab : A ≤ B₀
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

end InfiniteDyson
