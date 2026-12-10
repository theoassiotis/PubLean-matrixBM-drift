module

public import MatrixBMDrift.CentralSpectralTranslationWeylWishart
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Exact constants in the one-column complex Wishart Schur step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixBMDrift

/-- Every factor in the matrix normalization is strictly positive at
positive Brownian time, including in dimension zero. -/
theorem complexWishartMatrixCoefficient_pos (m n : ℕ) (t : Time) (ht : 0 < t) :
    0 < complexWishartMatrixCoefficient m n t := by
  unfold complexWishartMatrixCoefficient
  apply inv_pos.mpr
  have hProd : 0 < ∏ j : Fin n, ((m+j.val).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (m+j.val)
  exact mul_pos (mul_pos (pow_pos (by positivity) _) (pow_pos Real.pi_pos _)) hProd

private theorem wishart_factorial_product_step (m n : ℕ) :
    (∏ j : Fin (n+1), ((m+j.val).factorial : ℝ)) =
      (m.factorial : ℝ) * ∏ j : Fin n, ((m+1+j.val).factorial : ℝ) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,add_zero,Fin.val_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  omega

/-- Increasing the column dimension reduces the rectangular excess by
one. This form uses only integer powers and factorials. -/
theorem complexWishartMatrixCoefficient_step_nat
    (m n : ℕ) (t : Time) (_ht : 0 < t) :
    complexWishartMatrixCoefficient m (n+1) t =
      complexWishartMatrixCoefficient (m+1) n t *
        ((2*Real.pi*(t : ℝ))^n)⁻¹ * ((2*(t : ℝ))^(m+1))⁻¹ *
          (m.factorial : ℝ)⁻¹ := by
  have hExp : (n+1)*(m+(n+1)) = n*((m+1)+n)+n+(m+1) := by ring
  have hScale : 2*Real.pi*(t : ℝ) = (2*(t : ℝ))*Real.pi := by ring
  unfold complexWishartMatrixCoefficient
  rw [wishart_factorial_product_step,Nat.triangle_succ,hExp,hScale]
  simp only [pow_add,mul_pow,mul_inv_rev]
  ring

/-- The same step with the Gamma shape and rate appearing in the actual
Gamma PDF. The Gaussian complex-coordinate contribution is `(2πt)^(-n)`. -/
theorem complexWishartMatrixCoefficient_step_gamma
    (m n : ℕ) (t : Time) (ht : 0 < t) :
    complexWishartMatrixCoefficient m (n+1) t =
      complexWishartMatrixCoefficient (m+1) n t *
        ((2*Real.pi*(t : ℝ))^n)⁻¹ *
          (((2*(t : ℝ))⁻¹)^((m+1 : ℕ) : ℝ) / Real.Gamma ((m+1 : ℕ) : ℝ)) := by
  rw [complexWishartMatrixCoefficient_step_nat m n t ht]
  rw [Real.rpow_natCast,inv_pow]
  have hGamma : Real.Gamma ((m+1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  rw [hGamma]
  ring

/-- Fixed ambient row dimension: the coefficient for the next column is
the old one times the Gaussian and Gamma normalizers of the Schur step. -/
theorem complexWishartMatrixCoefficient_column_step
    {k n : ℕ} (hnk : n < k) (t : Time) (ht : 0 < t) :
    complexWishartMatrixCoefficient (k-(n+1)) (n+1) t =
      complexWishartMatrixCoefficient (k-n) n t *
        ((2*Real.pi*(t : ℝ))^n)⁻¹ *
          (((2*(t : ℝ))⁻¹)^((k-n : ℕ) : ℝ) / Real.Gamma ((k-n : ℕ) : ℝ)) := by
  have hExcess : k-(n+1)+1 = k-n := by omega
  simpa only [hExcess] using
    complexWishartMatrixCoefficient_step_gamma (k-(n+1)) n t ht

/-- Real-exponent notation for the standard planar Gaussian factor. -/
theorem complexWishartMatrixCoefficient_column_step_rpow
    {k n : ℕ} (hnk : n < k) (t : Time) (ht : 0 < t) :
    complexWishartMatrixCoefficient (k-(n+1)) (n+1) t =
      complexWishartMatrixCoefficient (k-n) n t *
        (2*Real.pi*(t : ℝ))^(-(n : ℝ)) *
          (((2*(t : ℝ))⁻¹)^((k-n : ℕ) : ℝ) / Real.Gamma ((k-n : ℕ) : ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  exact complexWishartMatrixCoefficient_column_step hnk t ht

/-- The integer-shape Gamma factors are exactly the factorial factors
already present in the matrix coefficient. -/
theorem complexWishartGammaProduct_eq_factorial (k n : ℕ) :
    (∏ j : Fin n, Real.Gamma (((k-n+j.val : ℕ) : ℝ)+1)) =
      ∏ j : Fin n, ((k-n+j.val).factorial : ℝ) := by
  simp only [Real.Gamma_nat_eq_factorial]

theorem complexWishartGammaProduct_pos (k n : ℕ) :
    0 < ∏ j : Fin n, Real.Gamma (((k-n+j.val : ℕ) : ℝ)+1) := by
  exact Finset.prod_pos fun j _ => Real.Gamma_pos_of_pos (by positivity)

end MatrixBMDrift
