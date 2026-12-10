module
public import MatrixBMDrift.UnitaryWeylScalar
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Cayley Vandermonde change of variables -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

/-- Squared absolute Vandermonde on actual scalar unitary coordinates. -/
def torusVandermondeSq {n : ℕ} (z : Fin n → unitary ℂ) : ℝ :=
  Complex.normSq (Matrix.vandermonde (fun i => (z i : ℂ))).det

lemma normSq_scalarCayley_sub (x y : ℝ) :
    Complex.normSq (scalarCayley y - scalarCayley x) =
      4 * (y - x)^2 / ((1 + x^2) * (1 + y^2)) := by
  have he : scalarCayley y - scalarCayley x =
      (2 * Complex.I * ((x : ℂ) - y)) / ((Complex.I + x) * (Complex.I + y)) := by
    unfold scalarCayley
    field_simp [scalarCayley_denominator_ne_zero]
    ring
  rw [he, Complex.normSq_div, map_mul, map_mul, map_mul]
  have htwo : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [htwo]
  simp only [Complex.normSq_I, mul_one,
    ← Complex.ofReal_sub, Complex.normSq_ofReal]
  have hd (x : ℝ) : Complex.normSq (Complex.I + x) = 1 + x^2 := by
    simp [Complex.normSq_apply]
    ring
  rw [hd, hd]
  congr 1
  ring

/-- Every coordinate occurs exactly n times after adding the diagonal factor. -/
lemma prod_pairFactors_mul_prod {M : Type*} [CommMonoid M] {n : ℕ} (t : Fin n → M) :
    (∏ i, ∏ j ∈ Finset.Ioi i, t i * t j) * (∏ i, t i) = (∏ i, t i)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hi := ih (fun i => t i.succ)
    calc
      _ = (t 0)^n * ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, t i.succ * t j.succ) *
          ∏ i : Fin n, t i.succ) * t 0 * ∏ i : Fin n, t i.succ := by ac_rfl
      _ = _ := by rw [hi, mul_pow, pow_succ, pow_succ]; ac_rfl

/-- The constant numerator contributed by the Cayley transformation of all gaps. -/
def cayleyGapConstant (n : ℕ) : ℝ := ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (4 : ℝ)

lemma cayleyGapConstant_pos (n : ℕ) : 0 < cayleyGapConstant n := by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun _ _ => by norm_num)

lemma torusVandermondeSq_cayley {n : ℕ} (x : Fin n → ℝ) :
    torusVandermondeSq (fun i => scalarCayleyUnitary (x i)) *
        (∏ i, (1 + (x i)^2))^n =
      cayleyGapConstant n * (eigenvalueVandermonde x)^2 * ∏ i, (1 + (x i)^2) := by
  have hpos (i : Fin n) : 0 < 1 + (x i)^2 := by positivity
  have hp := prod_pairFactors_mul_prod (fun i => 1 + (x i)^2)
  have hv : torusVandermondeSq (fun i => scalarCayleyUnitary (x i)) =
      (cayleyGapConstant n * (eigenvalueVandermonde x)^2) /
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 + (x i)^2) * (1 + (x j)^2)) := by
    unfold torusVandermondeSq
    rw [Matrix.det_vandermonde]
    simp only [map_prod, scalarCayleyUnitary, scalarUnitaryOfNormSq]
    simp_rw [normSq_scalarCayley_sub]
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_pow, eigenvalueVandermonde, cayleyGapConstant]
  rw [hv, ← hp]
  have hn : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 + (x i)^2) * (1 + (x j)^2)) ≠ 0 := by
    exact ne_of_gt (Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => mul_pos (hpos i) (hpos j))))
  field_simp

lemma hermitianCauchyBaseDensity_diagonal {n : ℕ} (x : Fin n → ℝ) :
    hermitianCauchyBaseDensity n (hermitianDiagonal x) =
      ((∏ i, (1 + (x i)^2))^n)⁻¹ / printedCauchyMatrixNormalizer 0 n := by
  unfold hermitianCauchyBaseDensity
  have he : (Matrix.det (1 + (hermitianDiagonal x : Matrix (Fin n) (Fin n) ℂ)^2)).re =
      ∏ i, (1 + (x i)^2) := by
    have hM : 1 + (hermitianDiagonal x : Matrix (Fin n) (Fin n) ℂ)^2 =
        Matrix.diagonal (fun i => ((1 + (x i)^2 : ℝ) : ℂ)) := by
      simp only [hermitianDiagonal, Matrix.diagonal_pow]
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [hM, Matrix.det_diagonal]
    have hp : (∏ i, ((1 + (x i)^2 : ℝ) : ℂ)) = ((∏ i, (1 + (x i)^2) : ℝ) : ℂ) := by
      exact (map_prod Complex.ofRealHom _ _).symm
    rw [hp, Complex.ofReal_re]
  rw [he, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]

lemma scalarCayleyDensity_eq (x : ℝ) :
    scalarCayleyDensity x = (1 + x^2)⁻¹ / printedCauchyMatrixNormalizer 0 1 := by
  unfold scalarCayleyDensity
  rw [hermitianCauchyBaseDensity_diagonal]
  simp

/-- The positive, as-yet unnormalized angular factor in scalar Haar coordinates. -/
def cayleyWeylFactor (n : ℕ) : ℝ :=
  (printedCauchyMatrixNormalizer 0 1)^n /
    (printedCauchyMatrixNormalizer 0 n * cayleyGapConstant n)

lemma cayleyWeylFactor_pos (n : ℕ) : 0 < cayleyWeylFactor n :=
  div_pos (pow_pos (printedCauchyMatrixNormalizer_zero_pos 1) n)
    (mul_pos (printedCauchyMatrixNormalizer_zero_pos n) (cayleyGapConstant_pos n))

lemma cayley_spectralDensity_factorization {n : ℕ} (x : Fin n → ℝ) :
    (eigenvalueVandermonde x)^2 * hermitianCauchyBaseDensity n (hermitianDiagonal x) =
      cayleyWeylFactor n * torusVandermondeSq (fun i => scalarCayleyUnitary (x i)) *
        ∏ i, scalarCayleyDensity (x i) := by
  have hT : (∏ i, (1 + (x i)^2)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => by positivity))
  have hZ := (printedCauchyMatrixNormalizer_zero_pos n).ne'
  have hZ1 := (printedCauchyMatrixNormalizer_zero_pos 1).ne'
  have hG := (cayleyGapConstant_pos n).ne'
  have hv := torusVandermondeSq_cayley x
  rw [hermitianCauchyBaseDensity_diagonal]
  simp_rw [scalarCayleyDensity_eq]
  rw [Finset.prod_div_distrib, Finset.prod_inv_distrib, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin]
  unfold cayleyWeylFactor
  field_simp
  nlinarith [hv]

end MatrixBMDrift.UnitaryWeyl
