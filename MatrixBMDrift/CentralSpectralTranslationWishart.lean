module

public import MatrixBMDrift.CentralSpectralTranslationScaling
import MatrixBMDrift.ConditionedLimit

/-!
# The exact complex-Wishart zero-start coefficient

This is only the algebraic identification of the zero-start formula. The
Gaussian Gram-law density and the ordered Hermitian Weyl formula are still
analytic inputs, not consequences of normalization.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

theorem doubleBesselZeroCoefficient_nat (m j : ℕ) :
    doubleBesselZeroCoefficient (m : ℝ) j =
      1 / ((2 : ℝ)^(m+2*j) * (j.factorial : ℝ) * ((m+j).factorial : ℝ)) := by
  unfold doubleBesselZeroCoefficient
  rw [show (m : ℝ) + (j : ℝ) = ((m+j : ℕ) : ℝ) by push_cast; rfl,
    besselSeries_nat_zero]
  have hp : (2 : ℝ)^(m+2*j) = (2 : ℝ)^(m+j) * (2 : ℝ)^j := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  field_simp

private theorem sum_wishart_degrees (m n : ℕ) :
    (∑ j : Fin n, (m+2*j.val+1)) = n*(m+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- The familiar ordered complex-Wishart coefficient, in the Brownian variance
convention where each real matrix coordinate has variance `t`. -/
def centralWishartSpectralDensity (m n : ℕ) (t : Time) (y : Row n) : ℝ :=
  Real.exp (-(∑ i, y i) / (2*(t : ℝ))) * (∏ i, y i^m) *
    crossBlockVandermonde y ^ 2 /
      ((2*(t : ℝ))^(n*(m+n)) *
        ∏ j : Fin n, (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ))

/-- At rectangular dimensions the exponent is exactly `KN`, and the factorial
product is the paper's complex-Wishart Gamma product. -/
theorem centralWishartSpectralDensity_rectangular {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (y : Row n) :
    centralWishartSpectralDensity (k-n) n t y =
      Real.exp (-(∑ i, y i) / (2*(t : ℝ))) * (∏ i, y i^(k-n)) *
        crossBlockVandermonde y ^ 2 /
          ((2*(t : ℝ))^(k*n) * ∏ j : Fin n, (j.val.factorial : ℝ) *
            Real.Gamma (((k-n+j.val : ℕ) : ℝ)+1)) := by
  simp only [centralWishartSpectralDensity, Nat.sub_add_cancel hkn,
    Real.Gamma_nat_eq_factorial, Nat.mul_comm n k]

/-- The zero-start confluent BESQ determinant has exactly the ordered complex
Wishart coefficient. This is a pointwise formula, not an assertion of a law. -/
theorem centralSpectralDensity_zero_eq_wishart (m n : ℕ) (t : Time) (ht : 0 < t)
    {y : Row n} (hy : StrictMono y) :
    centralSpectralDensity (m : ℝ) t (0 : Row n) y =
      centralWishartSpectralDensity m n t y := by
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hfactor (j : Fin n) :
      (doubleBesselZeroCoefficient (m : ℝ) j.val / ((t : ℝ)^2)^j.val) *
        ((2*(t : ℝ))⁻¹ * (y j/(t : ℝ))^(m : ℝ) * Real.exp (-y j/(2*(t : ℝ)))) =
      (y j^m * Real.exp (-y j/(2*(t : ℝ)))) /
        ((2*(t : ℝ))^(m+2*j.val+1) *
          (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ)) := by
    rw [doubleBesselZeroCoefficient_nat, Real.rpow_natCast, div_pow,
      pow_add, pow_succ, mul_pow, pow_mul]
    field_simp
    simp only [pow_add, pow_succ, mul_pow, ← pow_mul]
    ring
  rw [centralSpectralDensity_zero (Nat.cast_nonneg _) t hy,
    ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have he : (∑ j : Fin n, -y j/(2*(t : ℝ))) = -(∑ j, y j)/(2*(t : ℝ)) := by
    simp only [Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  rw [he]
  have hden : (∏ j : Fin n, (2*(t : ℝ))^(m+2*j.val+1) *
      (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ)) =
        (2*(t : ℝ))^(n*(m+n)) *
          ∏ j : Fin n, (j.val.factorial : ℝ) * ((m+j.val).factorial : ℝ) := by
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_wishart_degrees]
  rw [hden]
  unfold centralWishartSpectralDensity
  ring

/-- The origin central spectral kernel is the actual centered Gaussian
ordered Gram-spectrum law. -/
theorem centralSpectralSemigroup_kernel_origin {k n : ℕ} (hkn : n ≤ k) (t : Time) :
    (centralSpectralSemigroup hkn).kernel t
      (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n)) =
      (matrixGaussian k n t).map (fun Z => ascendingEigenvalues (gram Z)) := by
  have hz : gram (0 : CMatrix k n) =
      (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) := by
    apply Subtype.ext
    simp [gram]
  rw [← hz, centralSpectralSemigroup_kernel, centralGramKernel_apply]
  have hm : Measurable (fun Z : CMatrix k n => gram (0 + Z)) :=
    measurable_gram.comp (measurable_const.add measurable_id)
  rw [Measure.map_map (measurable_ascendingEigenvalues n) hm]
  simp only [Function.comp_def, zero_add]

/-- An exact density for the zero-start Gaussian Gram spectrum is precisely
the missing origin input for the all-start central spectral formula. -/
theorem centralSpectralSemigroup_hasDensityOn_of_wishart_and_orbit
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hzero : HasDensityOn
      ((matrixGaussian k n t).map (fun Z => (ascendingEigenvalues (gram Z)).val))
      volume (positiveChamber n) (centralWishartSpectralDensity (k-n) n t))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) := by
  have hz : HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralWishartSpectralDensity (k-n) n t) := by
    have hm : Measurable (fun Z : CMatrix k n => ascendingEigenvalues (gram Z)) :=
      (measurable_ascendingEigenvalues n).comp measurable_gram
    rw [centralSpectralSemigroup_kernel_origin, Measure.map_map measurable_subtype_coe hm]
    exact hzero
  apply centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit_evaluations
    hkn t ht x (hz.congr_ae ?_) horbit
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  exact (centralSpectralDensity_zero_eq_wishart (k-n) n t ht hy.2).symm

end
end MatrixBMDrift
