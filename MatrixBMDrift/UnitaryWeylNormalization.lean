module
public import MatrixBMDrift.UnitaryWeylIntegration

/-! # Exact reciprocal-factorial unitary Weyl normalization -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

lemma cayleyGapConstant_succ (n : ℕ) :
    cayleyGapConstant (n+1) = 4^n * cayleyGapConstant n := by
  unfold cayleyGapConstant
  simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]
  simp

lemma baseNormalizer_succ (n : ℕ) :
    printedCauchyMatrixNormalizer 0 (n+1) =
      printedCauchyMatrixNormalizer 0 n *
        (Real.pi^(n+1) / (4^n * (n.factorial : ℝ))) := by
  unfold printedCauchyMatrixNormalizer
  rw [Finset.prod_range_succ]
  congr 1
  simp only [mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
  simp only [Real.Gamma_nat_eq_factorial]
  have hexp : (2 : ℝ) * ((n : ℝ) + 1) - 2 = (2*n : ℕ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, pow_mul]
  norm_num
  field_simp

lemma baseNormalizer_one : printedCauchyMatrixNormalizer 0 1 = Real.pi := by
  have h := baseNormalizer_succ 0
  simp [printedCauchyMatrixNormalizer]

lemma labeledAngular_succ (n : ℕ) :
    cauchyWeylAngularConstant (n+1) =
      cauchyWeylAngularConstant n * Real.pi^n / ((n+1).factorial : ℝ) := by
  have h := cauchyOrderedAngularConstant_succ n
  rw [cauchyOrderedAngularConstant_eq_factorial_mul_labeled,
    cauchyOrderedAngularConstant_eq_factorial_mul_labeled] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  field_simp at h ⊢
  nlinarith [h]

/-- The printed matrix normalizer, gap Jacobian and Hermitian angular factor
combine to the exact reciprocal factorial of normalized unitary Weyl integration. -/
theorem angular_mul_cayleyWeylFactor (n : ℕ) :
    cauchyWeylAngularConstant n * cayleyWeylFactor n = 1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [cauchyWeylAngularConstant, cayleyWeylFactor,
      printedCauchyMatrixNormalizer, cayleyGapConstant]
  | succ n ih =>
    rw [cayleyWeylFactor, baseNormalizer_one, baseNormalizer_succ,
      cayleyGapConstant_succ, labeledAngular_succ]
    rw [cayleyWeylFactor, baseNormalizer_one] at ih
    have hZ := (printedCauchyMatrixNormalizer_zero_pos n).ne'
    have hG := (cayleyGapConstant_pos n).ne'
    have hpi := Real.pi_pos.ne'
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hs : ((n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
    field_simp at ih ⊢
    nlinarith [ih]

/-- Normalized unitary Weyl integration on actual unitary matrices and actual
independent scalar Haar variables, including the zero-dimensional case. -/
theorem lintegral_eq_torus (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ≥0∞) (hf : Measurable f)
    (hclass : IsClassFunction f) :
    (∫⁻ U, f U ∂unitaryHaar n) =
      ENNReal.ofReal (1 / (n.factorial : ℝ)) *
        ∫⁻ z, ENNReal.ofReal (torusVandermondeSq z) * f (diagonalUnitaryHom n z)
          ∂torusHaar n := by
  rw [lintegral_eq_torus_unnormalized n f hf hclass, angular_mul_cayleyWeylFactor]

end MatrixBMDrift.UnitaryWeyl
