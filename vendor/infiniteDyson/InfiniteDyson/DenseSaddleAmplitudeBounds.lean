module

public import InfiniteDyson.DenseSaddleOuterPhase
public import InfiniteDyson.DenseSaddleVerticalShiftBounds

/-! Absolute product estimates for separated contour pieces in (5.35),
(5.38), (5.40) and the optional origin comparison of §5.8. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

/-- The exact entire-polynomial amplitude before division by the
crossing pole or multiplication by the optional origin factor. -/
noncomputable def denseSaddleQuotient (a : ℕ → ℝ) (N : ℕ) (t x : ℝ) (z w : ℂ) : ℂ :=
  Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z) *
    (denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z)

theorem norm_denseSaddleQuotient_le (a : ℕ → ℝ) (N : ℕ) (t x : ℝ) (z w : ℂ)
    (hz : denseSaddlePairedPolynomial a N z ≠ 0) :
    ‖denseSaddleQuotient a N t x z w‖ ≤
      Real.exp (denseSaddleRealPhase a N t x w - denseSaddleRealPhase a N t x z) := by
  unfold denseSaddleQuotient denseSaddleRealPhase
  by_cases hw : denseSaddlePairedPolynomial a N w = 0
  · simp only [hw, zero_div, mul_zero, norm_zero]
    exact (Real.exp_pos _).le
  · let A := (denseSaddleQuadraticPhase t x w).re
    let B := (denseSaddleQuadraticPhase t x z).re
    let P := ‖denseSaddlePairedPolynomial a N w‖
    let Q := ‖denseSaddlePairedPolynomial a N z‖
    have hP : 0 < P := norm_pos_iff.mpr hw
    have hQ : 0 < Q := norm_pos_iff.mpr hz
    rw [norm_mul, Complex.norm_exp, norm_div, Complex.sub_re]
    change Real.exp (A - B) * (P / Q) ≤ Real.exp ((A + Real.log P) - (B + Real.log Q))
    rw [show (A + Real.log P) - (B + Real.log Q) = (A - B) + Real.log P - Real.log Q by ring]
    simp only [Real.exp_sub, Real.exp_add, Real.exp_log hP, Real.exp_log hQ]
    exact le_of_eq (by ring)

/-- A horizontal phase gain and separated pole factor multiply the
literal one-dimensional vertical Gaussian integral. Both absolute
integrability and the norm integral are retained for the contour shift. -/
theorem integrableOn_and_denseSaddleQuotient_norm_integral_le
    {a : ℕ → ℝ} {N : ℕ} (ha : ∀ j < N, a (j + 1) ≠ 0)
    {t x u v c d : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) (hd : 0 ≤ d)
    (hcritical : t * denseSaddleResolvent a N 2 u v = 1)
    (hcount : c * v ^ 2 ≤ (densePairRoots a N (Icc (u - v) (u + v))).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) {z g : ℝ → ℂ} {p : ℝ → ℝ}
    (hz : Measurable z) (hg : Measurable g) (hp : Measurable p)
    (hQ : ∀ r ∈ A, denseSaddlePairedPolynomial a N (z r) ≠ 0)
    (hgap : ∀ r ∈ A, p r ≤ denseSaddleRealPhase a N t x (z r) -
      denseSaddleVerticalPhase a N t u x v)
    (hweight : IntegrableOn (fun r => ‖g r‖ * Real.exp (-p r)) A)
    {factor : ℝ × ℝ → ℂ} (hFactor : Measurable factor)
    (hFactorBound : ∀ r ∈ A, ∀ s : ℝ, ‖factor (r,s)‖ ≤ d) :
    let f := fun y : ℝ × ℝ => denseSaddleQuotient a N t x (z y.1) (denseVerticalLinePoint u y.2) *
      factor y * g y.1
    IntegrableOn f (A ×ˢ (univ : Set ℝ)) ∧
      (∫ y in A ×ˢ (univ : Set ℝ), ‖f y‖) ≤
        (d * (∫ r in A, ‖g r‖ * Real.exp (-p r))) * (2 * Real.sqrt (Real.pi / (c / 24))) := by
  dsimp only
  let f := fun y : ℝ × ℝ => denseSaddleQuotient a N t x (z y.1) (denseVerticalLinePoint u y.2) *
    factor y * g y.1
  let V := fun s => Real.exp (denseSaddleVerticalPhase a N t u x s - denseSaddleVerticalPhase a N t u x v)
  let W := fun r => d * (‖g r‖ * Real.exp (-p r))
  have hV := integrable_and_integral_exp_denseSaddleVerticalPhase_le ha (x := x) ht hv hc hcritical hcount
  change Integrable V ∧ (∫ s, V s) ≤ _ at hV
  have hW : IntegrableOn W A := hweight.const_mul d
  have hProd : volume.restrict (A ×ˢ (univ : Set ℝ)) = (volume.restrict A).prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hMajor : IntegrableOn (fun y : ℝ × ℝ => W y.1 * V y.2) (A ×ˢ (univ : Set ℝ)) := by
    rw [IntegrableOn, hProd]
    exact hW.mul_prod hV.1
  have hQP : Measurable (denseSaddlePairedPolynomial a N) := by
    unfold denseSaddlePairedPolynomial
    fun_prop
  have hMeas : Measurable f := by
    unfold f denseSaddleQuotient denseSaddleQuadraticPhase denseVerticalLinePoint
    fun_prop
  have hDom : ∀ᵐ y : ℝ × ℝ ∂volume.restrict (A ×ˢ (univ : Set ℝ)), ‖f y‖ ≤ W y.1 * V y.2 := by
    filter_upwards [ae_restrict_mem (hA.prod MeasurableSet.univ)] with y hy
    have hGain : Real.exp (denseSaddleRealPhase a N t x (denseVerticalLinePoint u y.2) -
        denseSaddleRealPhase a N t x (z y.1)) ≤ V y.2 * Real.exp (-p y.1) := by
      unfold V denseVerticalLinePoint
      rw [denseSaddleRealPhase_vertical, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hgap y.1 hy.1]
    have hBase := (norm_denseSaddleQuotient_le a N t x (z y.1) (denseVerticalLinePoint u y.2)
      (hQ y.1 hy.1)).trans hGain
    have hFactorBound' := hFactorBound y.1 hy.1 y.2
    dsimp only [f, W]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (V y.2 * Real.exp (-p y.1)) * d * ‖g y.1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hBase hFactorBound' (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = _ := by ring
  have hFin : IntegrableOn f (A ×ˢ (univ : Set ℝ)) :=
    hMajor.mono' hMeas.aestronglyMeasurable hDom
  refine ⟨hFin, (integral_mono_ae hFin.norm hMajor hDom).trans ?_⟩
  rw [hProd, integral_prod_mul]
  have hS : 0 ≤ ∫ r in A, W r := integral_nonneg (fun r => by dsimp only [W]; positivity)
  have hProdBound := mul_le_mul_of_nonneg_left hV.2 hS
  simpa only [W, integral_const_mul] using hProdBound

end InfiniteDyson
