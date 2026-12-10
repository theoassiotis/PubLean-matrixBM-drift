module

public import MatrixBMDrift.WishartSchurDensityStep
public import MatrixBMDrift.WishartDensityNormalization

/-! The normalized density identity in Schur coordinates. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift

attribute [local instance] Classical.propDecidable

/-- The concrete determinant-trace density has the proved factorial
normalizer, in the same entry convention as the block chart. -/
theorem complexWishartMatrixDensity_eq_coefficient {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (X : Hermitian n) :
    complexWishartMatrixDensity k n t X =
      if X.val.PosDef then
        complexWishartMatrixCoefficient (k-n) n t * X.val.det.re^(k-n) *
          Real.exp (-X.val.trace.re/(2*(t : ℝ))) else 0 := by
  unfold complexWishartMatrixDensity complexWishartMatrixCoefficient
  simp only [Nat.sub_add_cancel hkn, Real.Gamma_nat_eq_factorial, Nat.mul_comm n k]

theorem wishartSchur_det_re_pos {n : ℕ} (X : Hermitian n) (hX : X.val.PosDef) :
    0 < X.val.det.re := by
  rw [det_re_eq_prod_ascendingHermitianSpectrum]
  exact Finset.prod_pos fun i _ => (ascendingHermitianSpectrum_pos_iff_posDef X).mpr hX i

/-- Inside the positive cone, the Gaussian and Gamma factors give exactly
the new determinant-trace density. -/
theorem complexWishartMatrixDensity_schur_pos {k n : ℕ} (hnk : n < k)
    {t : Time} (ht : 0 < t) (X : Hermitian n) (hX : X.val.PosDef)
    (b : CMatrix n 1) (s : ℝ) (hs : 0 < s) :
    complexWishartMatrixDensity k n t X *
      (((((2 * Real.pi * (t : ℝ))⁻¹)^n / X.val.det.re) *
        Real.exp (-wishartSchurQuadratic X b / (2 * (t : ℝ)))) *
          gammaPDFReal ((k-n : ℕ) : ℝ) ((2 * (t : ℝ))⁻¹) s) =
      complexWishartMatrixDensity k (n+1) t (wishartSchurBlock X b s) := by
  let : Invertible X.val := hX.isUnit.invertible
  have hnew := (wishartSchurBlock_posDef_iff X hX b s).mpr hs
  rw [complexWishartMatrixDensity_eq_coefficient (Nat.le_of_lt hnk),
    ite_eq_left hX, complexWishartMatrixDensity_eq_coefficient (by omega), ite_eq_left hnew,
    complexWishartMatrixCoefficient_column_step hnk t ht,
    wishartSchurBlock_det_re, wishartSchurBlock_trace_re]
  have he : k-n = k-(n+1)+1 := by omega
  have heReal : ((k-n : ℕ) : ℝ) - 1 = ((k-(n+1) : ℕ) : ℝ) := by
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  rw [gammaPDFReal, ite_eq_left hs.le, heReal, Real.rpow_natCast]
  have hexp : Real.exp (-X.val.trace.re/(2*(t : ℝ))) *
      Real.exp (-wishartSchurQuadratic X b/(2*(t : ℝ))) *
        Real.exp (-((2*(t : ℝ))⁻¹*s)) =
      Real.exp (-(X.val.trace.re+s+wishartSchurQuadratic X b)/(2*(t : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hd : X.val.det.re ≠ 0 := (wishartSchur_det_re_pos X hX).ne'
  rw [← hexp]
  simp only [Real.rpow_natCast, he, pow_succ, mul_pow, inv_pow]
  field_simp [hd]

@[fun_prop] theorem measurable_complexWishartMatrixDensity {k n : ℕ} (hkn : n ≤ k)
    (t : Time) : Measurable (complexWishartMatrixDensity k n t) := by
  have he : complexWishartMatrixDensity k n t =
      complexWishartMatrixSpectralBody (k-n) n t ∘ ascendingHermitianSpectrum := by
    funext X
    exact complexWishartMatrixDensity_eq_spectralBody hkn t X
  rw [he]
  exact (measurable_complexWishartMatrixSpectralBody (k-n) n t).comp
    (measurable_ascendingHermitianSpectrum n)

theorem complexWishartMatrixDensity_nonneg {k n : ℕ} (hkn : n ≤ k)
    {t : Time} (ht : 0 < t) (X : Hermitian n) :
    0 ≤ complexWishartMatrixDensity k n t X := by
  rw [complexWishartMatrixDensity_eq_coefficient hkn]
  split_ifs with hX
  · have hc := (complexWishartMatrixCoefficient_pos (k-n) n t ht).le
    have hd := (wishartSchur_det_re_pos X hX).le
    positivity
  · exact le_rfl

/-- The product density identity away from the null residual-pivot boundary. -/
theorem complexWishartMatrixDensity_schur_product {k n : ℕ} (hnk : n < k)
    {t : Time} (ht : 0 < t) (X : Hermitian n) (b : CMatrix n 1) (s : ℝ) (hs : s ≠ 0) :
    ENNReal.ofReal (complexWishartMatrixDensity k n t X) *
      (wishartOffDiagonalPDF t X.val b *
        gammaPDF ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹) s) =
      ENNReal.ofReal (complexWishartMatrixDensity k (n+1) t (wishartSchurBlock X b s)) := by
  by_cases hX : X.val.PosDef
  · by_cases hspos : 0 < s
    · have hold := complexWishartMatrixDensity_nonneg (Nat.le_of_lt hnk) ht X
      have hoff : 0 ≤ ((((2*Real.pi*(t : ℝ))⁻¹)^n / X.val.det.re) *
          Real.exp (-wishartSchurQuadratic X b/(2*(t : ℝ)))) := by
        have hd := (wishartSchur_det_re_pos X hX).le
        positivity
      rw [wishartOffDiagonalPDF, ← wishartSchurQuadratic_eq_trace, gammaPDF,
        ← ENNReal.ofReal_mul hoff, ← ENNReal.ofReal_mul hold]
      exact congrArg ENNReal.ofReal (complexWishartMatrixDensity_schur_pos hnk ht X hX b s hspos)
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs
      have hnew : ¬ (wishartSchurBlock X b s).val.PosDef := by
        rw [wishartSchurBlock_posDef_iff X hX b s]
        exact hspos
      rw [gammaPDF_of_neg hsneg, mul_zero, mul_zero,
        complexWishartMatrixDensity_eq_coefficient (by omega), ite_eq_right hnew,
        ENNReal.ofReal_zero]
  · have hnew : ¬ (wishartSchurBlock X b s).val.PosDef := by
      intro h
      exact hX (wishartSchurBlock_posDef_old X b s h)
    rw [complexWishartMatrixDensity_eq_coefficient (Nat.le_of_lt hnk), ite_eq_right hX,
      ENNReal.ofReal_zero, zero_mul, complexWishartMatrixDensity_eq_coefficient (by omega),
      ite_eq_right hnew, ENNReal.ofReal_zero]

/-- The residual boundary is null in the product coordinate reference. -/
theorem wishartSchurCoordinate_pivot_ne_zero_ae (n : ℕ) :
    ∀ᵐ p : Hermitian n × (CMatrix n 1 × ℝ)
      ∂(hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ)),
      p.2.2 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (by fun_prop) measurable_const).compl)).mpr
  exact Filter.Eventually.of_forall fun _ =>
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (by fun_prop) measurable_const).compl)).mpr
      (Filter.Eventually.of_forall fun _ => (volume : Measure ℝ).ae_ne 0)

/-- The normalized Schur product is the next density almost everywhere in
the literal entry-Lebesgue product reference. -/
theorem complexWishartMatrixDensity_schur_product_ae {k n : ℕ} (hnk : n < k)
    {t : Time} (ht : 0 < t) :
    (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      ENNReal.ofReal (complexWishartMatrixDensity k n t p.1) *
        (wishartOffDiagonalPDF t p.1.val p.2.1 *
          gammaPDF ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹) p.2.2)) =ᵐ[
      (hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ))]
    (fun p => ENNReal.ofReal
      (complexWishartMatrixDensity k (n+1) t (wishartSchurBlockEquiv n p))) := by
  filter_upwards [wishartSchurCoordinate_pivot_ne_zero_ae n] with p hp
  exact complexWishartMatrixDensity_schur_product hnk ht p.1 p.2.1 p.2.2 hp

/-- The complete normalized one-column density step: the old Wishart
density, off-diagonal Gaussian PDF, and independent residual Gamma PDF push
through the Schur chart to the next Wishart determinant-trace density. -/
theorem complexWishartMatrixDensity_schur_step {k n : ℕ} (hnk : n < k)
    {t : Time} (ht : 0 < t) :
    (((hermitianLebesgue n).prod
      ((complexColumnLebesgue n).prod (volume : Measure ℝ))).withDensity
        (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
          ENNReal.ofReal (complexWishartMatrixDensity k n t p.1) *
            (wishartOffDiagonalPDF t p.1.val p.2.1 *
              gammaPDF ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹) p.2.2))).map
        (wishartSchurBlockEquiv n) =
      (hermitianLebesgue (n+1)).withDensity
        (fun X => ENNReal.ofReal (complexWishartMatrixDensity k (n+1) t X)) := by
  rw [withDensity_congr_ae (complexWishartMatrixDensity_schur_product_ae hnk ht)]
  have hm : Measurable (fun X : Hermitian (n+1) =>
      ENNReal.ofReal (complexWishartMatrixDensity k (n+1) t X)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_complexWishartMatrixDensity (k := k) (n := n+1) (by omega) t)
  rw [map_withDensity_comp _ _ (wishartSchurBlockEquiv n).measurable
    (fun X : Hermitian (n+1) => ENNReal.ofReal (complexWishartMatrixDensity k (n+1) t X)) hm,
    (wishartSchurBlockEquiv_measurePreserving n).map_eq]

end MatrixBMDrift
