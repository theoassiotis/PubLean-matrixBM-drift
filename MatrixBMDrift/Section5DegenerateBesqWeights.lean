module

public import MatrixBMDrift.Section5DegenerateDeterminants
public import MatrixBMDrift.Section5DegenerateDensities
public import MatrixBMDrift.Section5DegenerateBesq
public import MatrixBMDrift.BesqInteriorConstruction
public import MatrixBMDrift.UnitaryBesselConfluence

/-! For squared Bessel diffusions the unperturbed scale-speed basis consists
of monomials, so the primal harmonic ratio is the Vandermonde ratio. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter Matrix MeasureTheory
open scoped BigOperators ENNReal Topology
open InterlacingDiffusions

namespace MatrixBMDrift

/-- The positive constants of the iterated BESQ monomials. -/
def besqDegenerateBasisCoeff (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => besqDegenerateBasisCoeff ν j / (2 * (ν + j + 1) * (j+1))

theorem besqDegenerateBasisCoeff_pos {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) :
    0 < besqDegenerateBasisCoeff ν j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [besqDegenerateBasisCoeff]
    exact div_pos ih (by positivity)

private theorem integral_Ioo_zero_rpow_value {r x : ℝ} (hr : -1 < r) (hx : 0 < x) :
    (∫ z in Ioo 0 x, z ^ r) = x ^ (r+1)/(r+1) := by
  have h := integral_rpow (a := 0) (b := x) (r := r) (Or.inl hr)
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero] at h
  exact h

/-- Both scale-speed recursions are explicit on the positive half-line. -/
theorem besqDegenerateBasis_eq {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) :
    (∀ x > 0, degeneratePrimalBasis (fun z => 2*z) (fun _ => 2*(ν+1)) j x =
      besqDegenerateBasisCoeff ν j * x ^ j) ∧
    (∀ x > 0, degenerateDualBasis (fun z => 2*z) (fun _ => 2*(ν+1)) j x =
      (besqDegenerateBasisCoeff ν j / (2*(ν+j+1))) * x ^ (ν+j+1)) := by
  let R := besq_regularOn ν
  have hE := entranceZeroNaturalInfinity_bessel hν
  have hDual (j : ℕ) (hPrimal : ∀ x > 0,
      degeneratePrimalBasis (fun z => 2*z) (fun _ => 2*(ν+1)) j x =
        besqDegenerateBasisCoeff ν j * x ^ j) :
      ∀ x > 0, degenerateDualBasis (fun z => 2*z) (fun _ => 2*(ν+1)) j x =
        (besqDegenerateBasisCoeff ν j / (2*(ν+j+1))) * x ^ (ν+j+1) := by
    intro x hx
    rw [(degenerateDualBasis_eq_integral R hE j x).2]
    have he : (∫ z in Ioo 0 x, speedDensity (fun y => 2*y) (fun _ => 2*(ν+1)) z *
        degeneratePrimalBasis (fun y => 2*y) (fun _ => 2*(ν+1)) j z) =
        ∫ z in Ioo 0 x, (besqDegenerateBasisCoeff ν j/2) * z ^ (ν+j : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [speedDensity_bessel hz.1, hPrimal z hz.1, Real.rpow_add hz.1, Real.rpow_natCast]
      ring
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hd : 0 < ν + (j : ℝ) + 1 := by linarith
    rw [he, integral_const_mul, integral_Ioo_zero_rpow_value (by linarith : -1 < ν+j) hx]
    field_simp [hd.ne']
  induction j with
  | zero =>
    have h (x : ℝ) (_ : 0 < x) :
        degeneratePrimalBasis (fun z => 2*z) (fun _ => 2*(ν+1)) 0 x =
          besqDegenerateBasisCoeff ν 0 * x ^ 0 := by simp [besqDegenerateBasisCoeff]
    exact ⟨h,hDual 0 h⟩
  | succ j ih =>
    have hPrimal (x : ℝ) (hx : 0 < x) :
        degeneratePrimalBasis (fun z => 2*z) (fun _ => 2*(ν+1)) (j+1) x =
          besqDegenerateBasisCoeff ν (j+1) * x ^ (j+1) := by
      rw [(degeneratePrimalBasis_succ_eq_integral R hE j x).2]
      have he : (∫ z in Ioo 0 x, scaleDensity (fun y => 2*y) (fun _ => 2*(ν+1)) z *
          degenerateDualBasis (fun y => 2*y) (fun _ => 2*(ν+1)) j z) =
          ∫ z in Ioo 0 x, (besqDegenerateBasisCoeff ν j / (2*(ν+j+1))) * z ^ (j : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        rw [scaleDensity_bessel hz.1, ih.2 z hz.1]
        have hpow : z ^ (-ν-1) * z ^ (ν+(j:ℝ)+1) = z ^ (j:ℝ) := by
          rw [← Real.rpow_add hz.1]
          congr 1
          ring
        rw [← hpow]
        ring
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      have hd : 0 < ν + (j : ℝ) + 1 := by linarith
      have hj' : 0 < (j : ℝ) + 1 := by linarith
      rw [he, integral_const_mul, integral_Ioo_zero_rpow_value (by linarith : -1 < (j : ℝ)) hx,
        besqDegenerateBasisCoeff, ← Nat.cast_succ, Real.rpow_natCast]
      field_simp [hd.ne', show (j.succ : ℝ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero j]
    exact ⟨hPrimal,hDual (j+1) hPrimal⟩

/-- The unperturbed primal BESQ weight is the Vandermonde with its exact,
positive width-dependent scale. -/
theorem besqDegeneratePrimalWeight_eq_vandermonde {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ)
    (x : interiorStrictChamber (Ioi 0) (n+1)) :
    degenerateRealWeight (degeneratePrimalWeight (fun z => 2*z) (fun _ => 2*(ν+1)) n) x.val =
      (∏ i : Fin (n+1), besqDegenerateBasisCoeff ν i.val) * crossBlockVandermonde x.val := by
  have hdet := (degenerateWeights_eq_determinants (besq_regularOn ν)
    (entranceZeroNaturalInfinity_bessel hν) n).1 x
  rw [degenerateRealWeight_coe, hdet]
  have hm : (Matrix.of (fun i j : Fin (n+1) =>
        degeneratePrimalBasis (fun z => 2*z) (fun _ => 2*(ν+1)) i.val (x.val j))) =
      Matrix.of (fun i j : Fin (n+1) =>
        besqDegenerateBasisCoeff ν i.val * (Matrix.vandermonde x.val).transpose i j) := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply] using
      (besqDegenerateBasis_eq hν i.val).1 (x.val j) (x.property.2 j)
  rw [hm, Matrix.det_mul_column, Matrix.det_transpose,
    CompactHaarSchur.det_vandermonde_eq_crossBlock_of_injective _ x.property.1.injective]
  exact ENNReal.toReal_ofReal (mul_nonneg
    (Finset.prod_nonneg fun i _ => (besqDegenerateBasisCoeff_pos hν i.val).le)
    (crossBlockVandermonde_pos x.property.1).le)

/-- In the BESQ case the strict-rate ratios converge to the actual unperturbed
harmonic ratio of the recursive weights of Section 5.1. -/
theorem tendsto_besq_determinant_ratio_degeneratePrimalWeight {ν : ℝ}
    (hν : 0 ≤ ν) (n : ℕ) (x y : interiorStrictChamber (Ioi 0) (n+1)) :
    let H := degenerateRealWeight (degeneratePrimalWeight (fun z => 2*z) (fun _ => 2*(ν+1)) n)
    Tendsto (fun μ : Row (n+1) =>
      determinantH (besselPhi ν) (fun i => μ i / 2) y.val /
        determinantH (besselPhi ν) (fun i => μ i / 2) x.val)
      (𝓝[{μ : Row (n+1) | StrictMono μ}] (0 : Row (n+1))) (𝓝 (H y.val / H x.val)) := by
  dsimp only
  rw [besqDegeneratePrimalWeight_eq_vandermonde hν n y,
    besqDegeneratePrimalWeight_eq_vandermonde hν n x,
    mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr
      (fun i _ => (besqDegenerateBasisCoeff_pos hν i.val).ne'))]
  exact tendsto_besq_eigenfunction_determinant_ratio_zeroDrift hν x.property.1 y.property.1

end MatrixBMDrift
