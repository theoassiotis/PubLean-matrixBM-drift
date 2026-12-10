module

public import MatrixBMDrift.UnitaryTraceSchur
public import MatrixBMDrift.UnitaryBesselResummationSingle
public import MatrixBMDrift.UnitaryBesselConfluenceOrbits
import MatrixBMDrift.CentralSpectralTranslationWishart

/-! The exact Taylor weights in the Schur expansion of the normalized Bessel
alternants, and regrouping the absolutely summable expansion by degree. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace MatrixBMDrift.CompactHaarSchur

/-- The coefficient of a Schur alternant in the normalized trace exponential. -/
def schurExponentialCoefficient {n : ℕ} (ell : IncreasingExponents n) : ℝ :=
  (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell.val i) j.val).det

/-- The all-one value of the confluent Schur alternant. -/
def schurDimension {n : ℕ} (ell : IncreasingExponents n) : ℝ :=
  singleAlternant (fun j : Fin n => fun z : ℝ => z ^ ell.val j) (fun _ => 1)

theorem schurDimension_pos {n : ℕ} (ell : IncreasingExponents n) :
    0 < schurDimension ell :=
  singleAlternant_monomials_one_pos ell.property

theorem schurExponentialCoefficient_pos {n : ℕ} (ell : IncreasingExponents n) :
    0 < schurExponentialCoefficient ell :=
  det_factorialCoefficient_pos ell.property

theorem schurExponentialCoefficient_div_dimension {n : ℕ} (ell : IncreasingExponents n) :
    schurExponentialCoefficient ell / schurDimension ell = factorialAlternantRatio ell.val :=
  rfl

theorem exponentIndex_le {n : ℕ} (ell : IncreasingExponents n) (i : Fin n) :
    i.val ≤ ell.val i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := ell.property (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem exponentDegree_add_indexSum {n : ℕ} (ell : IncreasingExponents n) :
    exponentDegree ell.val + (∑ i : Fin n, i.val) = ∑ i : Fin n, ell.val i :=
  Nat.sub_add_cancel (Finset.sum_le_sum fun i _ => exponentIndex_le ell i)

theorem besselPowerRatio {n : ℕ} (m : ℕ) (ell : IncreasingExponents n) :
    (∏ i : Fin n, (2 : ℝ) ^ (2 * ell.val i + m)) =
      (∏ i : Fin n, (2 : ℝ) ^ (2 * i.val + m)) * (2 : ℝ) ^ (2 * exponentDegree ell.val) := by
  simp only [Finset.prod_pow_eq_pow_sum, ← pow_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have h := exponentDegree_add_indexSum ell
  omega

theorem matrixBesselNormalization_eq_product (n : ℕ) :
    matrixBesselNormalization n =
      1 / ((∏ i : Fin n, (2 : ℝ) ^ i.val) * (∏ i : Fin n, (i.val.factorial : ℝ))) := by
  simp only [matrixBesselNormalization, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const_one]

/-- The square single-Haar Taylor weight is the squared factorial coefficient
divided by the dimension and the even power of two. -/
theorem singleBesselSchurTerm_normalized {n : ℕ} (x : Row n) (ell : IncreasingExponents n) :
    singleBesselSchurTerm 0 x ell / matrixBesselNormalization n =
      schurExponentialCoefficient ell ^ 2 * monomialSchurQuotient ell.val x /
        (schurDimension ell * (2 : ℝ) ^ (2 * exponentDegree ell.val)) := by
  rw [singleBesselSchurTerm_eq_besselCoefficient, prod_besselCoefficient_nat,
    besselPowerRatio 0, matrixBesselNormalization_eq_product, schurExponentialCoefficient,
    det_factorialCoefficient, schurDimension, singleAlternant_monomials_one]
  simp only [Nat.add_zero, mul_comm 2 (_ : ℕ), pow_mul, Finset.prod_pow]
  have hE := (det_vandermonde_natCast_pos ell.property).ne'
  have hF : (∏ i : Fin n, ((ell.val i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hI : (∏ i : Fin n, (i.val.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : (∏ i : Fin n, (2 : ℝ) ^ i.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by norm_num)
  field_simp

theorem doubleBesselZeroCoefficient_eq_besselCoefficient (m j : ℕ) :
    doubleBesselZeroCoefficient (m : ℝ) j = besselCoefficient (m : ℝ) j := by
  rw [doubleBesselZeroCoefficient_nat, besselCoefficient_nat, Nat.add_comm m (2 * j),
    Nat.add_comm m j]

/-- The rectangular normalization leaves one factorial ratio for each rank. -/
theorem besselSchurTerm_normalized {k n : ℕ} (x y : Row n) (ell : IncreasingExponents n) :
    besselSchurTerm ((k - n : ℕ) : ℝ) x y ell / doubleBesselOrbitNormalization k n =
      factorialAlternantRatio ell.val *
        ((∏ i : Fin n, ((i.val + (k - n)).factorial : ℝ)) /
          ∏ i : Fin n, ((ell.val i + (k - n)).factorial : ℝ)) *
        monomialSchurQuotient ell.val x * monomialSchurQuotient ell.val y /
          (2 : ℝ) ^ (2 * exponentDegree ell.val) := by
  let m := k - n
  change besselSchurTerm (m : ℝ) x y ell / (∏ j : Fin n, doubleBesselZeroCoefficient (m : ℝ) j.val) =
    factorialAlternantRatio ell.val * ((∏ i : Fin n, ((i.val + m).factorial : ℝ)) /
      ∏ i : Fin n, ((ell.val i + m).factorial : ℝ)) *
      monomialSchurQuotient ell.val x * monomialSchurQuotient ell.val y /
        (2 : ℝ) ^ (2 * exponentDegree ell.val)
  rw [besselSchurTerm_nat]
  simp_rw [doubleBesselZeroCoefficient_eq_besselCoefficient]
  rw [prod_besselCoefficient_nat, factorialAlternantRatio_eq ell.property, besselPowerRatio m ell]
  field_simp

/-- A finite box contains every row in each fixed homogeneous degree. -/
def increasingExponentsOfDegree (n r : ℕ) : Finset (IncreasingExponents n) :=
  (boundedIncreasingExponents n (r + (∑ i : Fin n, i.val) + 1)).filter
    (fun ell => exponentDegree ell.val = r)

@[simp] theorem mem_increasingExponentsOfDegree {n r : ℕ} (ell : IncreasingExponents n) :
    ell ∈ increasingExponentsOfDegree n r ↔ exponentDegree ell.val = r := by
  simp only [increasingExponentsOfDegree, Finset.mem_filter, mem_boundedIncreasingExponents]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro i
  have hle : ell.val i ≤ ∑ j : Fin n, ell.val j :=
    Finset.single_le_sum (f := ell.val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hd := exponentDegree_add_indexSum ell
  omega

/-- Grouping the proven summable exponent-row expansion uses a finite sum for every degree. -/
theorem HasSum.by_exponentDegree {n : ℕ} {F : IncreasingExponents n → ℝ} {a : ℝ}
    (hF : HasSum F a) :
    HasSum (fun r => ∑ ell ∈ increasingExponentsOfDegree n r, F ell) a := by
  have h := hF.tsum_fiberwise (fun ell => exponentDegree ell.val)
  convert h using 1
  ext r
  rw [← Finset.tsum_subtype]
  let e : (increasingExponentsOfDegree n r) ≃
      ((fun ell : IncreasingExponents n => exponentDegree ell.val) ⁻¹' {r} : Set _) :=
    Equiv.subtypeEquivRight (fun ell => by simp)
  exact e.tsum_eq (fun ell => F ell.val)

end MatrixBMDrift.CompactHaarSchur
