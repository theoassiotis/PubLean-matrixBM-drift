module

public import MatrixBMDrift.UnitaryBesselResummation

/-!
# Single-unitary Bessel determinant resummation

The coefficient determinant is the checked factorial alternant. Together with
the ordered Cauchy--Binet identity, this turns the actual single-unitary Bessel
columns into a summable series of monomial Schur alternants.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter DetStructures

namespace MatrixBMDrift.CompactHaarSchur

/-- The radial coefficient common to one exponent row in the single-unitary expansion. -/
def singleBesselRadialCoefficient (m k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (2 * k + m) * ((k + m).factorial : ℝ))

/-- Coefficient of `r^k` in `r^j besselSeries (m+j) r`, including its exact zero convention. -/
def singleBesselCoefficient (m k j : ℕ) : ℝ :=
  singleBesselRadialCoefficient m k * ((2 : ℝ) ^ j * factorialCoefficient (K := ℝ) k j)

/-- The coefficients below the column index vanish exactly. -/
theorem singleBesselCoefficient_eq_zero {m k j : ℕ} (h : k < j) :
    singleBesselCoefficient m k j = 0 := by
  simp [singleBesselCoefficient, factorialCoefficient, Nat.not_le_of_gt h]

/-- Shifting by the column index gives the actual integer-order Bessel coefficients. -/
theorem singleBesselCoefficient_shift (m k j : ℕ) :
    singleBesselCoefficient m (k + j) j = besselCoefficient ((m + j : ℕ) : ℝ) k := by
  rw [besselCoefficient_nat]
  simp only [singleBesselCoefficient, singleBesselRadialCoefficient,
    factorialCoefficient, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  have he : 2 * (k + j) + m = (2 * k + (m + j)) + j := by omega
  rw [he, pow_add]
  have hg : k + j + m = k + (m + j) := by omega
  rw [hg]
  have htwo : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- The true Bessel column has the asserted coefficient series. -/
theorem hasSum_singleBesselCoefficient (m j : ℕ) (r : ℝ) :
    HasSum (fun k : ℕ => r ^ k * singleBesselCoefficient m k j)
      (r ^ j * besselSeries ((m + j : ℕ) : ℝ) r) := by
  have ht : HasSum (fun k : ℕ => r ^ (k + j) * singleBesselCoefficient m (k + j) j)
      (r ^ j * besselSeries ((m + j : ℕ) : ℝ) r) := by
    have hs : HasSum (fun k : ℕ => r ^ k * besselCoefficient ((m + j : ℕ) : ℝ) k)
        (besselSeries ((m + j : ℕ) : ℝ) r) := by
      simpa only [besselSeries, besselCoefficient, div_eq_mul_inv, one_mul] using
        (summable_besselSeries (Nat.cast_nonneg (m + j)) r).hasSum
    convert hs.mul_left (r ^ j) using 1
    funext k
    rw [singleBesselCoefficient_shift, pow_add]
    ring
  have hz : (∑ k ∈ Finset.range j, r ^ k * singleBesselCoefficient m k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [singleBesselCoefficient_eq_zero (Finset.mem_range.mp hk), mul_zero]
  simpa only [hz, zero_add] using
    (HasSum.sum_range_add (f := fun k : ℕ => r ^ k * singleBesselCoefficient m k j)
      (k := j) ht)

/-- Finite truncations of the actual single-unitary Bessel columns. -/
def singleBesselTruncation {n : ℕ} (m M : ℕ) (x : Row n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k : Fin M, x i ^ (k : ℕ) * singleBesselCoefficient m k j.val

/-- The factorial coefficient determinant for a selected row has all powers of two explicit. -/
theorem det_singleBesselCoefficient {n : ℕ} (m : ℕ) (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => singleBesselCoefficient m (ell i) j.val).det =
      (∏ i : Fin n, singleBesselRadialCoefficient m (ell i)) *
        (∏ j : Fin n, (2 : ℝ) ^ j.val) *
        (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell i) j.val).det := by
  classical
  unfold singleBesselCoefficient
  have hrow := Matrix.det_mul_column (fun i => singleBesselRadialCoefficient m (ell i))
    (Matrix.of fun i (j : Fin n) => (2 : ℝ) ^ j.val * factorialCoefficient (K := ℝ) (ell i) j.val)
  simp only [Matrix.of_apply] at hrow
  rw [hrow]
  have hcol := Matrix.det_mul_row (fun j : Fin n => (2 : ℝ) ^ j.val)
    (Matrix.of fun i (j : Fin n) => factorialCoefficient (K := ℝ) (ell i) j.val)
  simp only [Matrix.of_apply] at hcol
  rw [hcol]
  ring

/-- Exact finite single-unitary Schur expansion from generic ordered Cauchy--Binet. -/
theorem singleBesselTruncation_quotient_eq_sum {n M : ℕ} (m : ℕ) (x : Row n) :
    (singleBesselTruncation m M x).det / crossBlockVandermonde x =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        (∏ i : Fin n, singleBesselRadialCoefficient m (g.val i)) *
          (∏ j : Fin n, (2 : ℝ) ^ j.val) *
          (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (g.val i) j.val).det *
          monomialSchurQuotient (fun i => (g.val i : ℕ)) x := by
  classical
  let A : Matrix (Fin n) (Fin M) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) ℝ := fun k j => singleBesselCoefficient m k j.val
  rw [singleBesselTruncation,
    DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp A B, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  change ((Matrix.of fun i j => x i ^ (g.val j : ℕ)).det *
    (Matrix.of fun i j => singleBesselCoefficient m (g.val i) j.val).det) /
      crossBlockVandermonde x = _
  rw [det_singleBesselCoefficient]
  unfold monomialSchurQuotient
  ring

/-- Truncated single Bessel determinants converge to the repository's actual single alternant. -/
theorem tendsto_singleBesselTruncation_quotient {n : ℕ} (m : ℕ) (x : Row n)
    (hx : Function.Injective x) :
    Tendsto (fun M => (singleBesselTruncation m M x).det / crossBlockVandermonde x) atTop
      (𝓝 (singleAlternant (fun j : Fin n => fun r =>
        r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r) x)) := by
  have hlim : Tendsto (fun M => singleBesselTruncation m M x) atTop
      (𝓝 (Matrix.of fun i (j : Fin n) =>
        x i ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) (x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * singleBesselCoefficient m k j.val)
      atTop (𝓝 (x i ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) (x i)))
    have heq : (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * singleBesselCoefficient m k j.val) =
        (fun M => ∑ k ∈ Finset.range M, x i ^ k * singleBesselCoefficient m k j.val) := by
      funext M
      exact Fin.sum_univ_eq_sum_range (fun k => x i ^ k * singleBesselCoefficient m k j.val) M
    rw [heq]
    exact (hasSum_singleBesselCoefficient m j.val (x i)).tendsto_sum_nat
  have h := (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).div_const
    (crossBlockVandermonde x)
  simpa only [singleAlternant, confluenceOrder_eq_zero_of_injective hx,
    dividedDerivative_zero, Function.comp_apply, id_eq] using h

/-- One term of the single-unitary Bessel Schur expansion. -/
def singleBesselSchurTerm {n : ℕ} (m : ℕ) (x : Row n)
    (ell : IncreasingExponents n) : ℝ :=
  (∏ i : Fin n, singleBesselRadialCoefficient m (ell.val i)) *
    (∏ j : Fin n, (2 : ℝ) ^ j.val) *
    (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell.val i) j.val).det *
    monomialSchurQuotient ell.val x

/-- Each single-unitary Bessel Schur term is nonnegative on nonnegative distinct rows. -/
theorem singleBesselSchurTerm_nonneg {n : ℕ} (m : ℕ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) (ell : IncreasingExponents n) :
    0 ≤ singleBesselSchurTerm m x ell := by
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · apply Finset.prod_nonneg
        intro i _
        unfold singleBesselRadialCoefficient
        positivity
      · exact Finset.prod_nonneg fun j _ => by positivity
    · exact (det_factorialCoefficient_pos ell.property).le
  · exact div_nonneg (det_natPow_nonneg x ell.val hx hx0 ell.property)
      (crossBlockVandermonde_pos hx).le

/-- Exact summable single-unitary Bessel Schur resummation, with no summability assumption. -/
theorem hasSum_singleBesselSchurTerm {n : ℕ} (m : ℕ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    HasSum (singleBesselSchurTerm m x)
      (singleAlternant (fun j : Fin n => fun r =>
        r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r) x) := by
  apply hasSum_of_tendsto_orderedTruncations _ (singleBesselSchurTerm_nonneg m x hx hx0)
  simp_rw [sum_boundedIncreasingExponents]
  simpa only [singleBesselSchurTerm, increasingExponentsEmbedding_val,
    ← singleBesselTruncation_quotient_eq_sum] using
      tendsto_singleBesselTruncation_quotient m x hx.injective

/-- The actual single Bessel alternant equals its ordered Schur series. -/
theorem singleAlternant_besselSeries_eq_tsum {n : ℕ} (m : ℕ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    singleAlternant (fun j : Fin n => fun r =>
      r ^ j.val * besselSeries ((m + j.val : ℕ) : ℝ) r) x =
      ∑' ell : IncreasingExponents n, singleBesselSchurTerm m x ell :=
  (hasSum_singleBesselSchurTerm m x hx hx0).tsum_eq.symm

/-- The single-unitary coefficient uses the same Bessel factorial weight as the double expansion. -/
theorem singleBesselSchurTerm_eq_besselCoefficient {n : ℕ} (m : ℕ) (x : Row n)
    (ell : IncreasingExponents n) :
    singleBesselSchurTerm m x ell =
      (∏ j : Fin n, (2 : ℝ) ^ j.val) *
        (Matrix.vandermonde (fun i => (ell.val i : ℝ))).det *
        (∏ i : Fin n, besselCoefficient (m : ℝ) (ell.val i)) *
        monomialSchurQuotient ell.val x := by
  unfold singleBesselSchurTerm
  rw [det_factorialCoefficient, prod_besselCoefficient_nat]
  simp only [singleBesselRadialCoefficient, Finset.prod_div_distrib,
    Finset.prod_const_one, Finset.prod_mul_distrib]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Square single-unitary resummation for the literal `matrixBesselColumn` family. -/
theorem singleAlternant_matrixBesselColumn_eq_tsum {n : ℕ} (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    singleAlternant (fun j : Fin n => matrixBesselColumn j.val) x =
      ∑' ell : IncreasingExponents n, singleBesselSchurTerm 0 x ell := by
  change singleAlternant (fun j : Fin n => fun r =>
    r ^ j.val * besselSeries (j.val : ℝ) r) x = _
  simpa only [Nat.zero_add] using singleAlternant_besselSeries_eq_tsum 0 x hx hx0

end MatrixBMDrift.CompactHaarSchur
