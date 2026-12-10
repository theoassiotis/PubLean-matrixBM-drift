module

public import MatrixBMDrift.UnitarySchurOrthogonalityMoments
public import MatrixBMDrift.UnitaryWeylTorus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Averaging the central circle leaves only equal holomorphic and
antiholomorphic powers in the real trace moments. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators Matrix
open MatrixBMDrift.UnitaryWeyl

namespace MatrixBMDrift.CompactHaarSchur

/-- The central scalar subgroup in the actual `U(d)`. -/
def phaseUnitary (d : ℕ) (z : unitary ℂ) : Matrix.unitaryGroup (Fin d) ℂ :=
  CauchyMoments.diagonalUnitaryHom d (fun _ => z)

@[simp] theorem phaseUnitary_val (d : ℕ) (z : unitary ℂ) :
    (phaseUnitary d z : CMatrix d d) = (z : ℂ) • (1 : CMatrix d d) := by
  ext i j
  simp [phaseUnitary, CauchyMoments.diagonalUnitaryHom, Matrix.diagonal_apply, Matrix.one_apply,
    smul_eq_mul]

/-- Haar integration kills every unbalanced complex moment of an actual
phase-equivariant scalar function. -/
theorem integral_unitaryHaar_unbalanced (d : ℕ)
    (Z : Matrix.unitaryGroup (Fin d) ℂ → ℂ)
    (hZ : ∀ z U, Z (phaseUnitary d z * U) = (z : ℂ) * Z U)
    {a b : ℕ} (hab : a ≠ b) :
    (∫ U, Z U ^ a * star (Z U ^ b) ∂unitaryHaar d) = 0 := by
  let I := ∫ U, Z U ^ a * star (Z U ^ b) ∂unitaryHaar d
  change I = 0
  by_contra hn
  have hPhase (z : unitary ℂ) : (z : ℂ)^a * star ((z : ℂ)^b) = 1 := by
    have h := integral_unitaryHaar_mul_left d (phaseUnitary d z) (fun U => Z U ^ a * star (Z U ^ b))
    have he (U : Matrix.unitaryGroup (Fin d) ℂ) :
        Z (phaseUnitary d z * U) ^ a * star (Z (phaseUnitary d z * U) ^ b) =
        ((z : ℂ)^a * star ((z : ℂ)^b)) * (Z U ^ a * star (Z U ^ b)) := by
      rw [hZ, mul_pow, mul_pow, star_mul]
      ring
    simp_rw [he] at h
    rw [integral_const_mul] at h
    change _ * I = I at h
    exact mul_right_cancel₀ hn (h.trans (one_mul I).symm)
  have h := integral_scalar_pow_mul_star_pow a b
  simp only [hPhase, integral_const, probReal_univ, one_smul, ite_eq_right hab] at h
  exact one_ne_zero h

/-- The exact surviving coefficient in the binomial expansion of the
real-part moment. It multiplies the balanced complex power without a phase. -/
theorem integral_unitaryHaar_real_moment (d r : ℕ)
    (Z : Matrix.unitaryGroup (Fin d) ℂ → ℂ) (hc : Continuous Z)
    (hZ : ∀ z U, Z (phaseUnitary d z * U) = (z : ℂ) * Z U) :
    (↑((∫ U, (Z U).re ^ (2*r) ∂unitaryHaar d) : ℝ) : ℂ) =
      ((Nat.choose (2*r) r : ℂ) / (2 : ℂ)^(2*r)) *
      ∫ U, Z U ^ r * star (Z U ^ r) ∂unitaryHaar d := by
  have hRe (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    change (↑z.re : ℂ) * 2 = z + (starRingEnd ℂ) z
    rw [mul_comm]
    exact (Complex.ofReal_mul 2 z.re ▸ (Complex.add_conj z)).symm
  rw [← integral_complex_ofReal (μ := unitaryHaar d) (f := fun U => (Z U).re ^ (2*r))]
  simp_rw [Complex.ofReal_pow, hRe, div_pow]
  rw [integral_div]
  simp_rw [add_pow, star_pow]
  rw [integral_finsetSum _ (fun a _ => ?_)]
  · rw [Finset.sum_eq_single r]
    · simp only [show 2*r-r = r by omega, ← star_pow, integral_mul_const]
      ring
    · intro a ha har
      have hzero := integral_unitaryHaar_unbalanced d Z hZ
        (a := a) (b := 2*r-a) (by have := Finset.mem_range.mp ha; omega)
      simp_rw [← star_pow]
      rw [integral_mul_const, hzero, zero_mul]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · exact ((((hc.pow a).mul (hc.star.pow (2*r-a))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- The balanced coefficient after division by the Taylor factorial. -/
theorem integral_unitaryHaar_real_moment_div_factorial (d r : ℕ)
    (Z : Matrix.unitaryGroup (Fin d) ℂ → ℂ) (hc : Continuous Z)
    (hZ : ∀ z U, Z (phaseUnitary d z * U) = (z : ℂ) * Z U) :
    (↑((∫ U, (Z U).re ^ (2*r) ∂unitaryHaar d) : ℝ) : ℂ) / ((2*r).factorial : ℂ) =
      (∫ U, Z U ^ r * star (Z U ^ r) ∂unitaryHaar d) /
        ((2 : ℂ)^(2*r) * (r.factorial : ℂ)^2) := by
  rw [integral_unitaryHaar_real_moment d r Z hc hZ]
  have h : (Nat.choose (2*r) r : ℂ) * (r.factorial : ℂ) * (r.factorial : ℂ) =
      ((2*r).factorial : ℂ) := by
    exact_mod_cast (show Nat.choose (2*r) r * r.factorial * r.factorial = (2*r).factorial by
      simpa only [show 2*r-r = r by omega] using Nat.choose_mul_factorial_mul_factorial
        (n := 2*r) (k := r) (by omega))
  rw [← h]
  have hchoose : (Nat.choose (2*r) r : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (n := 2*r) (k := r) (by omega)).ne'
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  field_simp

/-- Ordinary full-rank and deficient-rank matrix traces have the same
phase-equivariance. -/
theorem trace_mul_phaseUnitary (d : ℕ) (B : CMatrix d d) (z : unitary ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (B * ((phaseUnitary d z * U : Matrix.unitaryGroup (Fin d) ℂ) : CMatrix d d)).trace =
      (z : ℂ) * (B * (U : CMatrix d d)).trace := by
  simp only [Submonoid.coe_mul, phaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end MatrixBMDrift.CompactHaarSchur
