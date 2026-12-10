module
public import MatrixBMDrift.UnitaryWeylNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The squared-character-norm bridge for actual normalized unitary Haar -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

/-- Continuous nonnegative class observables satisfy normalized unitary Weyl
integration for ordinary real Bochner integrals. -/
theorem integral_nonneg_eq_torus (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ) (hf : Continuous f)
    (hclass : IsClassFunction f) (hnonneg : ∀ U, 0 ≤ f U) :
    (∫ U, f U ∂unitaryHaar n) =
      (1 / (n.factorial : ℝ)) *
        ∫ z, torusVandermondeSq z * f (diagonalUnitaryHom n z) ∂torusHaar n := by
  have hfi := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := unitaryHaar n)
  have hgcont := (continuous_torusVandermondeSq n).mul (hf.comp (continuous_diagonalUnitary n))
  have hgi : Integrable (fun z => torusVandermondeSq z * f (diagonalUnitaryHom n z))
      (torusHaar n) := hgcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := torusHaar n)
  have hgpos (z : Fin n → unitary ℂ) :
      0 ≤ torusVandermondeSq z * f (diagonalUnitaryHom n z) :=
    mul_nonneg (Complex.normSq_nonneg _) (hnonneg _)
  have hw := lintegral_eq_torus n (fun U => ENNReal.ofReal (f U)) hf.measurable.ennreal_ofReal
    (fun U V => congrArg ENNReal.ofReal (hclass U V))
  have he : (fun z : Fin n → unitary ℂ =>
      ENNReal.ofReal (torusVandermondeSq z) * ENNReal.ofReal (f (diagonalUnitaryHom n z))) =
      (fun z => ENNReal.ofReal (torusVandermondeSq z * f (diagonalUnitaryHom n z))) := by
    funext z
    exact (ENNReal.ofReal_mul (show 0 ≤ torusVandermondeSq z from Complex.normSq_nonneg _)).symm
  rw [he] at hw
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hnonneg),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgpos)] at hw
  rw [← ENNReal.ofReal_mul (by positivity)] at hw
  have hL := integral_nonneg_of_ae (f := f) (ae_of_all (unitaryHaar n) hnonneg)
  have hR : 0 ≤ (1 / (n.factorial : ℝ)) *
      ∫ z, torusVandermondeSq z * f (diagonalUnitaryHom n z) ∂torusHaar n :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_of_all _ hgpos))
  simpa only [ENNReal.toReal_ofReal hL, ENNReal.toReal_ofReal hR] using
    congrArg ENNReal.toReal hw

/-- Continuous complex class functions: the squared character norm is the
reciprocal factorial times its Vandermonde-weighted scalar Haar norm. -/
theorem integral_normSq_eq_torus (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (hf : Continuous f)
    (hclass : IsClassFunction f) :
    (∫ U, Complex.normSq (f U) ∂unitaryHaar n) =
      (1 / (n.factorial : ℝ)) *
        ∫ z, torusVandermondeSq z * Complex.normSq (f (diagonalUnitaryHom n z))
          ∂torusHaar n :=
  integral_nonneg_eq_torus n _ (Complex.continuous_normSq.comp hf)
    (fun U V => congrArg Complex.normSq (hclass U V)) (fun _ => Complex.normSq_nonneg _)

lemma coe_normSq_eq_mul_star (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
  exact (Complex.mul_conj z).symm

/-- The same squared norm bridge in the complex multiplicative convention used
by character orthogonality and the integral-lattice Parseval theorem. -/
theorem integral_mul_star_eq_torus (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (hf : Continuous f)
    (hclass : IsClassFunction f) :
    (∫ U, f U * star (f U) ∂unitaryHaar n) =
      (1 / (n.factorial : ℂ)) *
        ∫ z, (torusVandermondeSq z : ℂ) *
          (f (diagonalUnitaryHom n z) * star (f (diagonalUnitaryHom n z)))
          ∂torusHaar n := by
  have h := congrArg Complex.ofReal (integral_normSq_eq_torus n f hf hclass)
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    ← integral_complex_ofReal, coe_normSq_eq_mul_star] using h

/-- Multiplication by the Vandermonde converts a unitary class function into a
torus function whose squared norm is n! times the original Haar norm. -/
theorem integral_vandermonde_mul_classFunction_mul_star (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (hf : Continuous f)
    (hclass : IsClassFunction f) :
    (∫ z, ((Matrix.vandermonde (fun i => (z i : ℂ))).det * f (diagonalUnitaryHom n z)) *
        star ((Matrix.vandermonde (fun i => (z i : ℂ))).det * f (diagonalUnitaryHom n z))
        ∂torusHaar n) =
      (n.factorial : ℂ) * (∫ U, f U * star (f U) ∂unitaryHaar n) := by
  have h := integral_mul_star_eq_torus n f hf hclass
  have he (z : Fin n → unitary ℂ) :
      (torusVandermondeSq z : ℂ) *
          (f (diagonalUnitaryHom n z) * star (f (diagonalUnitaryHom n z))) =
        ((Matrix.vandermonde (fun i => (z i : ℂ))).det * f (diagonalUnitaryHom n z)) *
          star ((Matrix.vandermonde (fun i => (z i : ℂ))).det * f (diagonalUnitaryHom n z)) := by
    rw [torusVandermondeSq, coe_normSq_eq_mul_star, star_mul]
    ring
  simp_rw [he] at h
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [one_div] at h
  have hmul := congrArg (fun w : ℂ => (n.factorial : ℂ) * w) h
  simpa only [← mul_assoc, mul_inv_cancel₀ hn, one_mul] using hmul.symm

end MatrixBMDrift.UnitaryWeyl
