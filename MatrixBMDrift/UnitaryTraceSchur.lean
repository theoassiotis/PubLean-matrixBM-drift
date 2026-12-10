module

public import MatrixBMDrift.UnitaryBesselResummation
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Deterministic Schur expansion of a trace exponential

The coefficient matrix for `r^j exp(c*r)` is expanded by ordered Cauchy--Binet.
Its determinant is homogeneous in `c` and is the checked factorial alternant.
No representation or character hypothesis enters these identities.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter DetStructures

namespace MatrixBMDrift.CompactHaarSchur

/-- Homogeneous degree belonging to an increasing exponent row. -/
def exponentDegree {n : ℕ} (ell : Fin n → ℕ) : ℕ :=
  (∑ i : Fin n, ell i) - ∑ i : Fin n, i.val

/-- The coefficient of `r^k` in `r^j exp(c*r)`, with the exact triangular zero convention. -/
def traceExponentialCoefficient {K : Type*} [Field K] (c : K) (k j : ℕ) : K :=
  c ^ (k - j) * factorialCoefficient (K := K) k j

/-- Every factorial-coefficient permutation has the same homogeneous degree.
This holds over any characteristic-zero field, including `ℂ`. -/
theorem det_traceExponentialCoefficient {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (c : K) (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => traceExponentialCoefficient c (ell i) j.val).det =
      c ^ exponentDegree ell *
        (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (ell i) j.val).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, traceExponentialCoefficient, Finset.prod_mul_distrib]
  by_cases h : ∀ i : Fin n, i.val ≤ ell (σ i)
  · have hd : (∑ i : Fin n, (ell (σ i) - i.val)) = exponentDegree ell := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => h i), Equiv.sum_comp]
      rfl
    rw [Finset.prod_pow_eq_pow_sum, hd]
    ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (∏ i : Fin n, factorialCoefficient (K := K) (ell (σ i)) i.val) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [factorialCoefficient, hi]
    rw [hz]
    ring

/-- The complex/real coefficient determinant in its explicit Vandermonde-factorial form. -/
theorem det_traceExponentialCoefficient_eq_vandermonde {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (c : K) (ell : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => traceExponentialCoefficient c (ell i) j.val).det =
      c ^ exponentDegree ell * (Matrix.vandermonde (fun i => (ell i : K))).det /
        ∏ i : Fin n, ((ell i).factorial : K) := by
  rw [det_traceExponentialCoefficient, det_factorialCoefficient]
  ring

/-- Coefficients below the column index vanish. -/
theorem traceExponentialCoefficient_eq_zero {K : Type*} [Field K] (c : K)
    {k j : ℕ} (h : k < j) : traceExponentialCoefficient c k j = 0 := by
  simp [traceExponentialCoefficient, factorialCoefficient, Nat.not_le_of_gt h]

/-- The actual exponential column has the coefficient series used in the determinant. -/
theorem hasSum_traceExponentialCoefficient (c r : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => r ^ k * traceExponentialCoefficient c k j)
      (r ^ j * Real.exp (c * r)) := by
  have ht : HasSum (fun k : ℕ => r ^ (k + j) * traceExponentialCoefficient c (k + j) j)
      (r ^ j * Real.exp (c * r)) := by
    have he : HasSum (fun k : ℕ => (c * r) ^ k / (k.factorial : ℝ))
        (Real.exp (c * r)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (c * r)
    convert he.mul_left (r ^ j) using 1
    funext k
    simp only [traceExponentialCoefficient, factorialCoefficient, Nat.le_add_left,
      ite_true, Nat.add_sub_cancel, pow_add, mul_pow]
    ring
  have hz : (∑ k ∈ Finset.range j, r ^ k * traceExponentialCoefficient c k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [traceExponentialCoefficient_eq_zero c (Finset.mem_range.mp hk), mul_zero]
  simpa only [hz, zero_add] using
    (HasSum.sum_range_add (f := fun k : ℕ => r ^ k * traceExponentialCoefficient c k j)
      (k := j) ht)

/-- Finite monomial truncations of the exponential alternant. -/
def traceExponentialTruncation {K : Type*} [Field K] {n : ℕ} (c : K) (M : ℕ)
    (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ∑ k : Fin M, x i ^ (k : ℕ) * traceExponentialCoefficient c k j.val

/-- Homogeneous finite exponential-alternant expansion over any characteristic-zero field.
In particular this applies to arbitrary complex rows, including repeated entries. -/
theorem det_traceExponentialTruncation_eq_sum {K : Type*} [Field K] [CharZero K]
    {n M : ℕ} (c : K) (x : Fin n → K) :
    (traceExponentialTruncation c M x).det =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        c ^ exponentDegree (fun i => (g.val i : ℕ)) *
          (Matrix.of fun i j : Fin n => factorialCoefficient (K := K) (g.val i) j.val).det *
          (Matrix.of fun i j : Fin n => x i ^ (g.val j : ℕ)).det := by
  classical
  let A : Matrix (Fin n) (Fin M) K := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) K := fun k j => traceExponentialCoefficient c k j.val
  rw [traceExponentialTruncation,
    DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp A B]
  apply Finset.sum_congr rfl
  intro g _
  change (Matrix.of fun i j => x i ^ (g.val j : ℕ)).det *
    (Matrix.of fun i j => traceExponentialCoefficient c (g.val i) j.val).det = _
  rw [det_traceExponentialCoefficient]
  ring

/-- A homogeneous Schur-alternant term in the trace exponential. -/
def traceSchurTerm {n : ℕ} (c : ℝ) (x : Row n) (ell : IncreasingExponents n) : ℝ :=
  c ^ exponentDegree ell.val *
    (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell.val i) j.val).det *
    monomialSchurQuotient ell.val x

/-- Exact finite ordered Schur expansion for exponential alternant truncations. -/
theorem traceExponentialTruncation_quotient_eq_sum {n M : ℕ} (c : ℝ) (x : Row n) :
    (traceExponentialTruncation c M x).det / crossBlockVandermonde x =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        traceSchurTerm c x (increasingExponentsEmbedding n M g) := by
  classical
  let A : Matrix (Fin n) (Fin M) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) ℝ := fun k j => traceExponentialCoefficient c k j.val
  rw [traceExponentialTruncation,
    DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp A B, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  change ((Matrix.of fun i j => x i ^ (g.val j : ℕ)).det *
    (Matrix.of fun i j => traceExponentialCoefficient c (g.val i) j.val).det) /
      crossBlockVandermonde x = _
  rw [det_traceExponentialCoefficient]
  simp only [traceSchurTerm, monomialSchurQuotient, increasingExponentsEmbedding_val]
  ring

/-- Multiplying the ordinary alternant by the exponential multiplies its determinant
by the exponential of the sum. The distinct-row denominator cancels exactly. -/
theorem det_traceExponential_quotient {n : ℕ} (c : ℝ) (x : Row n)
    (hx : Function.Injective x) :
    (Matrix.of fun i (j : Fin n) => x i ^ j.val * Real.exp (c * x i)).det /
      crossBlockVandermonde x = Real.exp (c * ∑ i : Fin n, x i) := by
  classical
  have hv : (Matrix.of fun i (j : Fin n) => x i ^ j.val).det = crossBlockVandermonde x := by
    simpa only [confluenceOrder_eq_zero_of_injective hx, dividedDerivative_zero] using
      det_dividedDerivative_monomials x
  have hd := Matrix.det_mul_column (fun i => Real.exp (c * x i))
    (Matrix.of fun i (j : Fin n) => x i ^ j.val)
  simp only [Matrix.of_apply] at hd
  have hp : (∏ i : Fin n, Real.exp (c * x i)) = Real.exp (c * ∑ i : Fin n, x i) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hmatrix : (Matrix.of fun i (j : Fin n) => x i ^ j.val * Real.exp (c * x i)) =
      (Matrix.of fun i (j : Fin n) => Real.exp (c * x i) * x i ^ j.val) := by
    ext i j
    exact mul_comm _ _
  rw [hmatrix, hd, hv, hp, mul_div_cancel_right₀ _ (crossBlockVandermonde_ne_zero x)]

/-- The finite ordered Schur sums converge to the actual trace exponential. -/
theorem tendsto_traceSchurTruncation {n : ℕ} (c : ℝ) (x : Row n)
    (hx : Function.Injective x) :
    Tendsto (fun M => ∑ ell ∈ boundedIncreasingExponents n M, traceSchurTerm c x ell) atTop
      (𝓝 (Real.exp (c * ∑ i : Fin n, x i))) := by
  simp_rw [sum_boundedIncreasingExponents, ← traceExponentialTruncation_quotient_eq_sum]
  have hlim : Tendsto (fun M => traceExponentialTruncation c M x) atTop
      (𝓝 (Matrix.of fun i (j : Fin n) => x i ^ j.val * Real.exp (c * x i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * traceExponentialCoefficient c k j.val)
      atTop (𝓝 (x i ^ j.val * Real.exp (c * x i)))
    have heq : (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * traceExponentialCoefficient c k j.val) =
        (fun M => ∑ k ∈ Finset.range M, x i ^ k * traceExponentialCoefficient c k j.val) := by
      funext M
      exact Fin.sum_univ_eq_sum_range (fun k => x i ^ k * traceExponentialCoefficient c k j.val) M
    rw [heq]
    exact (hasSum_traceExponentialCoefficient c (x i) j.val).tendsto_sum_nat
  have h := (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).div_const
    (crossBlockVandermonde x)
  simpa only [Function.comp_apply, id_eq, det_traceExponential_quotient c x hx] using h

/-- The Schur terms are nonnegative for nonnegative coupling and nonnegative strict rows. -/
theorem traceSchurTerm_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) (ell : IncreasingExponents n) :
    0 ≤ traceSchurTerm c x ell := by
  apply mul_nonneg
  · exact mul_nonneg (pow_nonneg hc _) (det_factorialCoefficient_pos ell.property).le
  · exact div_nonneg (det_natPow_nonneg x ell.val hx hx0 ell.property)
      (crossBlockVandermonde_pos hx).le

/-- The positive-coupling trace Schur series is summable, with its exact value. -/
theorem hasSum_traceSchurTerm_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    HasSum (traceSchurTerm c x) (Real.exp (c * ∑ i : Fin n, x i)) :=
  hasSum_of_tendsto_orderedTruncations _ (traceSchurTerm_nonneg hc x hx hx0) _
    (tendsto_traceSchurTruncation c x hx.injective)

/-- Absolute values of the homogeneous terms are obtained by taking `|c|`. -/
theorem abs_traceSchurTerm {n : ℕ} (c : ℝ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) (ell : IncreasingExponents n) :
    |traceSchurTerm c x ell| = traceSchurTerm |c| x ell := by
  have hf : 0 ≤ (Matrix.of fun i j : Fin n =>
      factorialCoefficient (K := ℝ) (ell.val i) j.val).det :=
    (det_factorialCoefficient_pos ell.property).le
  have hq : 0 ≤ monomialSchurQuotient ell.val x :=
    div_nonneg (det_natPow_nonneg x ell.val hx hx0 ell.property)
      (crossBlockVandermonde_pos hx).le
  simp only [traceSchurTerm, abs_mul, abs_pow, abs_of_nonneg hf, abs_of_nonneg hq]

/-- Absolute convergence holds for every real coupling, including negative `c`. -/
theorem summable_traceSchurTerm {n : ℕ} (c : ℝ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) : Summable (traceSchurTerm c x) := by
  apply (hasSum_traceSchurTerm_of_nonneg (abs_nonneg c) x hx hx0).summable.of_norm_bounded
  intro ell
  rw [Real.norm_eq_abs, abs_traceSchurTerm c x hx hx0]

/-- Deterministic Schur expansion of the trace exponential for every real coupling.
The proof establishes absolute convergence, with no representation or summability premise. -/
theorem hasSum_traceSchurTerm {n : ℕ} (c : ℝ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    HasSum (traceSchurTerm c x) (Real.exp (c * ∑ i : Fin n, x i)) := by
  have hs := (summable_traceSchurTerm c x hx hx0).hasSum
  have ht := hs.comp (tendsto_boundedIncreasingExponents n)
  have he := tendsto_nhds_unique ht (tendsto_traceSchurTruncation c x hx.injective)
  exact he ▸ hs

/-- The trace exponential equals its absolutely convergent homogeneous Schur series. -/
theorem exp_trace_eq_tsum_traceSchurTerm {n : ℕ} (c : ℝ) (x : Row n)
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    Real.exp (c * ∑ i : Fin n, x i) =
      ∑' ell : IncreasingExponents n, traceSchurTerm c x ell :=
  (hasSum_traceSchurTerm c x hx hx0).tsum_eq.symm

end MatrixBMDrift.CompactHaarSchur
