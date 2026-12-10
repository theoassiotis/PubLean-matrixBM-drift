module

public import MatrixBMDrift.BesqDeterminantPositivity
public import MatrixBMDrift.UnitarySchurOrthogonalityAlternants
public import DetStructures.EynardMehta.GenericCauchyBinet
public import DetStructures.Intertwining.CauchyBinet
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ordered Bessel determinant resummation

The finite identity is the generic ordered Cauchy--Binet theorem, applied to
monomials and the actual coefficients of `besselSeries`. The quotient below
uses increasing exponent rows; on distinct rows it is the ordinary Schur
alternant quotient. No representation-character identity is assumed here.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Filter

namespace MatrixBMDrift.CompactHaarSchur

open DetStructures

/-- The coefficient of the actual regular Bessel series used throughout the repository. -/
def besselCoefficient (ν : ℝ) (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (2 * (k : ℝ) + ν) * (k.factorial : ℝ) *
    Real.Gamma ((k : ℝ) + ν + 1))

/-- The ordinary Schur alternant quotient, indexed by its increasing exponent row. -/
def monomialSchurQuotient {n : ℕ} (ell : Fin n → ℕ) (x : Row n) : ℝ :=
  (Matrix.of fun i j => x i ^ ell j).det / crossBlockVandermonde x

/-- On distinct rows the quotient agrees with the repository's confluent alternant. -/
theorem monomialSchurQuotient_eq_singleAlternant {n : ℕ}
    (ell : Fin n → ℕ) (x : Row n) (hx : Function.Injective x) :
    monomialSchurQuotient ell x =
      singleAlternant (fun j z => z ^ ell j) x := by
  simp only [monomialSchurQuotient, singleAlternant,
    confluenceOrder_eq_zero_of_injective hx, dividedDerivative_zero]

/-- Exact finite ordered Cauchy--Binet expansion, with each coefficient appearing once. -/
theorem det_positivePowerTruncation_eq_sum {n M : ℕ} (c : ℕ → ℝ)
    (x y : Row n) :
    (positivePowerTruncation c M x y).det =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        (∏ i : Fin n, c (g.val i)) *
          (Matrix.of fun i j => x i ^ (g.val j : ℕ)).det *
          (Matrix.of fun i j => y i ^ (g.val j : ℕ)).det := by
  classical
  let A : Matrix (Fin n) (Fin M) ℝ := fun i k => x i ^ (k : ℕ)
  let B : Matrix (Fin M) (Fin n) ℝ := fun k j => c k * y j ^ (k : ℕ)
  rw [positivePowerTruncation,
    DetStructures.EynardMehta.FiniteCauchyBinet.determinant_comp A B]
  apply Finset.sum_congr rfl
  intro g _
  have hd := Matrix.det_mul_column (fun i => c (g.val i))
    (Matrix.of fun i j => y j ^ (g.val i : ℕ))
  change (Matrix.of fun i j => x i ^ (g.val j : ℕ)).det *
    (Matrix.of fun i j => c (g.val i) * y j ^ (g.val i : ℕ)).det = _
  simp only [Matrix.of_apply] at hd
  rw [hd]
  have ht : (Matrix.of fun i j => y j ^ (g.val i : ℕ)).det =
      (Matrix.of fun i j => y i ^ (g.val j : ℕ)).det := Matrix.det_transpose _
  rw [ht]
  ring

/-- Dividing a finite truncation by both Vandermondes produces the finite Schur-product sum. -/
theorem positivePowerTruncation_quotient_eq_sum {n M : ℕ} (c : ℕ → ℝ)
    (x y : Row n) :
    (positivePowerTruncation c M x y).det /
        (crossBlockVandermonde x * crossBlockVandermonde y) =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        (∏ i : Fin n, c (g.val i)) *
          monomialSchurQuotient (fun i => (g.val i : ℕ)) x *
          monomialSchurQuotient (fun i => (g.val i : ℕ)) y := by
  rw [det_positivePowerTruncation_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  simp only [monomialSchurQuotient]
  ring

/-- Entrywise summability passes finite power-kernel determinants to the true infinite kernel. -/
theorem tendsto_positivePowerTruncation_det {n : ℕ} (c : ℕ → ℝ)
    (x y : Row n)
    (hs : ∀ i j, Summable (fun k : ℕ => x i ^ k * (c k * y j ^ k))) :
    Tendsto (fun M => (positivePowerTruncation c M x y).det) atTop
      (𝓝 (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k)).det) := by
  have hlim : Tendsto (fun M => positivePowerTruncation c M x y) atTop
      (𝓝 (Matrix.of fun i j => ∑' k : ℕ, x i ^ k * (c k * y j ^ k))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ)))
      atTop (𝓝 (∑' k : ℕ, x i ^ k * (c k * y j ^ k)))
    have heq : (fun M => ∑ k : Fin M, x i ^ (k : ℕ) * (c k * y j ^ (k : ℕ))) =
        (fun M => ∑ k ∈ Finset.range M, x i ^ k * (c k * y j ^ k)) := by
      funext M
      exact Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (c k * y j ^ k)) M
    rw [heq]
    exact (hs i j).hasSum.tendsto_sum_nat
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hlim

/-- The actual Bessel coefficients have entrywise summability for every real pair of nodes. -/
theorem summable_besselCoefficient_kernel {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Row n) (i j : Fin n) :
    Summable (fun k : ℕ => x i ^ k * (besselCoefficient ν k * y j ^ k)) := by
  apply (summable_besselSeries hν (x i * y j)).congr
  intro k
  simp only [besselCoefficient, mul_pow]
  ring

/-- The scalar series in the Cauchy--Binet kernel is exactly `besselSeries`. -/
theorem tsum_besselCoefficient_kernel (ν x y : ℝ) :
    (∑' k : ℕ, x ^ k * (besselCoefficient ν k * y ^ k)) =
      besselSeries ν (x * y) := by
  apply tsum_congr
  intro k
  simp only [besselCoefficient, mul_pow]
  ring

/-- Ordered finite Bessel Schur-product sums converge to the actual Bessel determinant quotient. -/
theorem tendsto_besselSchurTruncation {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Row n) :
    Tendsto (fun M =>
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        (∏ i : Fin n, besselCoefficient ν (g.val i)) *
          monomialSchurQuotient (fun i => (g.val i : ℕ)) x *
          monomialSchurQuotient (fun i => (g.val i : ℕ)) y) atTop
      (𝓝 ((Matrix.of fun i j => besselSeries ν (x i * y j)).det /
        (crossBlockVandermonde x * crossBlockVandermonde y))) := by
  simp_rw [← positivePowerTruncation_quotient_eq_sum]
  have h := (tendsto_positivePowerTruncation_det (besselCoefficient ν) x y
    (summable_besselCoefficient_kernel hν x y)).div_const
      (crossBlockVandermonde x * crossBlockVandermonde y)
  simpa only [tsum_besselCoefficient_kernel] using h

/-- Strictly increasing natural exponent rows, with no finite truncation bound. -/
abbrev IncreasingExponents (n : ℕ) := {ell : Fin n → ℕ // StrictMono ell}

/-- Forget the finite upper bound on a strictly increasing exponent row. -/
def increasingExponentsEmbedding (n M : ℕ) :
    KM.FiniteCauchyBinet.Increasing n M ↪ IncreasingExponents n where
  toFun g := ⟨fun i => (g.val i : ℕ), fun _ _ hij => g.property hij⟩
  inj' := KM.CountableCauchyBinet.liftIncreasing_injective

@[simp]
theorem increasingExponentsEmbedding_val {n M : ℕ}
    (g : KM.FiniteCauchyBinet.Increasing n M) :
    (increasingExponentsEmbedding n M g).val = fun i => (g.val i : ℕ) := rfl

/-- Adapter to the existing finite boxes for countable Cauchy--Binet. -/
def boundedIncreasingExponents (n M : ℕ) : Finset (IncreasingExponents n) :=
  KM.CountableCauchyBinet.box n M

@[simp]
theorem mem_boundedIncreasingExponents {n M : ℕ} (ell : IncreasingExponents n) :
    ell ∈ boundedIncreasingExponents n M ↔ ∀ i, ell.val i < M :=
  KM.CountableCauchyBinet.mem_box ell

/-- Increasing truncation lengths exhaust every finite collection of exponent rows. -/
theorem tendsto_boundedIncreasingExponents (n : ℕ) :
    Tendsto (boundedIncreasingExponents n) atTop atTop :=
  KM.CountableCauchyBinet.box_tendsto n

/-- The finite ordered sum is a sum over the corresponding initial segment of natural rows. -/
theorem sum_boundedIncreasingExponents {n M : ℕ} (F : IncreasingExponents n → ℝ) :
    (∑ ell ∈ boundedIncreasingExponents n M, F ell) =
      ∑ g : KM.FiniteCauchyBinet.Increasing n M,
        F (increasingExponentsEmbedding n M g) :=
  KM.CountableCauchyBinet.sum_box F

/-- Adapter to countable Cauchy--Binet's nonnegative exhaustion theorem.
This supplies the ordered-series summability obligation, rather than assuming it. -/
theorem hasSum_of_tendsto_orderedTruncations {n : ℕ}
    (F : IncreasingExponents n → ℝ) (hF : ∀ ell, 0 ≤ F ell) (L : ℝ)
    (hlim : Tendsto (fun M => ∑ ell ∈ boundedIncreasingExponents n M, F ell)
      atTop (𝓝 L)) : HasSum F L :=
  KM.CountableCauchyBinet.hasSum_of_exhaustion F hF
    (boundedIncreasingExponents n) (tendsto_boundedIncreasingExponents n) L hlim

/-- One term of the ordered Schur-product expansion. -/
def besselSchurTerm {n : ℕ} (ν : ℝ) (x y : Row n)
    (ell : IncreasingExponents n) : ℝ :=
  (∏ i : Fin n, besselCoefficient ν (ell.val i)) *
    monomialSchurQuotient ell.val x * monomialSchurQuotient ell.val y

/-- Nonnegative nodes give nonnegative summands in the ordered Bessel expansion. -/
theorem besselSchurTerm_nonneg {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Row n) (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) (ell : IncreasingExponents n) :
    0 ≤ besselSchurTerm ν x y ell := by
  apply mul_nonneg
  · apply mul_nonneg
    · exact Finset.prod_nonneg fun i _ => (besselSeries_coefficient_pos ν hν _).le
    · exact div_nonneg (det_natPow_nonneg x ell.val hx hx0 ell.property)
        (crossBlockVandermonde_pos hx).le
  · exact div_nonneg (det_natPow_nonneg y ell.val hy hy0 ell.property)
      (crossBlockVandermonde_pos hy).le

/-- Exact infinite ordered Schur-product resummation of the actual Bessel kernel.
The nonnegative distinct-row hypotheses prove summability; there is no series premise. -/
theorem hasSum_besselSchurTerm {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Row n) (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) :
    HasSum (besselSchurTerm ν x y)
      (doubleAlternant (fun a b => besselSeries ν (a * b)) x y) := by
  apply hasSum_of_tendsto_orderedTruncations _
    (besselSchurTerm_nonneg hν x y hx hy hx0 hy0)
  simp_rw [sum_boundedIncreasingExponents]
  simpa only [besselSchurTerm, increasingExponentsEmbedding_val,
    doubleAlternant_of_strictMono _ hx hy] using tendsto_besselSchurTruncation hν x y

/-- The actual double Bessel alternant equals its summable ordered Schur-product series. -/
theorem doubleAlternant_besselSeries_eq_tsum {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (x y : Row n) (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) :
    doubleAlternant (fun a b => besselSeries ν (a * b)) x y =
      ∑' ell : IncreasingExponents n, besselSchurTerm ν x y ell :=
  (hasSum_besselSchurTerm hν x y hx hy hx0 hy0).tsum_eq.symm

/-- Integer Bessel order gives the exact factorial coefficient, with ordinary natural powers. -/
theorem besselCoefficient_nat (m k : ℕ) :
    besselCoefficient (m : ℝ) k =
      1 / ((2 : ℝ) ^ (2 * k + m) * (k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
  unfold besselCoefficient
  have hp : 2 * (k : ℝ) + (m : ℝ) = ((2 * k + m : ℕ) : ℝ) := by push_cast; ring
  rw [hp, Real.rpow_natCast]
  have hg : (k : ℝ) + (m : ℝ) + 1 = ((k + m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hg, Real.Gamma_nat_eq_factorial]

/-- All factorial and power-of-two factors in the double-unitary coefficient. -/
theorem prod_besselCoefficient_nat {n : ℕ} (m : ℕ) (ell : Fin n → ℕ) :
    (∏ i : Fin n, besselCoefficient (m : ℝ) (ell i)) =
      1 / ((∏ i : Fin n, (2 : ℝ) ^ (2 * ell i + m)) *
        (∏ i : Fin n, ((ell i).factorial : ℝ)) *
        (∏ i : Fin n, ((ell i + m).factorial : ℝ))) := by
  simp_rw [besselCoefficient_nat]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const_one, Finset.prod_mul_distrib]

/-- The factorial coefficient ratio already checked for the exponential expansion. -/
def factorialAlternantRatio {n : ℕ} (ell : Fin n → ℕ) : ℝ :=
  (Matrix.of fun i j : Fin n => factorialCoefficient (K := ℝ) (ell i) j.val).det /
    singleAlternant (fun j : Fin n => fun z : ℝ => z ^ ell j) (fun _ => 1)

/-- The factorial-alternant ratio contains precisely one exponent factorial per row. -/
theorem factorialAlternantRatio_eq {n : ℕ} {ell : Fin n → ℕ} (hell : StrictMono ell) :
    factorialAlternantRatio ell = (∏ j : Fin n, (j.val.factorial : ℝ)) /
      ∏ i : Fin n, ((ell i).factorial : ℝ) :=
  factorialCoefficient_div_singleAlternant_one hell

/-- The double Bessel coefficient is the product of two checked factorial alternant ratios.
The second row is shifted by the rectangular defect `m`; no character formula is used. -/
theorem prod_besselCoefficient_eq_factorialAlternants {n : ℕ} (m : ℕ)
    {ell : Fin n → ℕ} (hell : StrictMono ell) :
    (∏ i : Fin n, besselCoefficient (m : ℝ) (ell i)) =
      factorialAlternantRatio ell * factorialAlternantRatio (fun i => ell i + m) /
        ((∏ i : Fin n, (2 : ℝ) ^ (2 * ell i + m)) *
          (∏ j : Fin n, (j.val.factorial : ℝ)) ^ 2) := by
  have hshift : StrictMono (fun i => ell i + m) := fun i j hij => Nat.add_lt_add_right (hell hij) m
  rw [prod_besselCoefficient_nat, factorialAlternantRatio_eq hell,
    factorialAlternantRatio_eq hshift]
  have hb : (∏ j : Fin n, (j.val.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The integer-order double Schur summand with every factorial factor displayed. -/
theorem besselSchurTerm_nat {n : ℕ} (m : ℕ) (x y : Row n)
    (ell : IncreasingExponents n) :
    besselSchurTerm (m : ℝ) x y ell =
      monomialSchurQuotient ell.val x * monomialSchurQuotient ell.val y /
        ((∏ i : Fin n, (2 : ℝ) ^ (2 * ell.val i + m)) *
          (∏ i : Fin n, ((ell.val i).factorial : ℝ)) *
          (∏ i : Fin n, ((ell.val i + m).factorial : ℝ))) := by
  rw [besselSchurTerm, prod_besselCoefficient_nat]
  ring

/-- Integer-order double Bessel resummation in explicit factorial form. -/
theorem doubleAlternant_besselSeries_nat_eq_tsum {n : ℕ} (m : ℕ)
    (x y : Row n) (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) :
    doubleAlternant (fun a b => besselSeries (m : ℝ) (a * b)) x y =
      ∑' ell : IncreasingExponents n,
        monomialSchurQuotient ell.val x * monomialSchurQuotient ell.val y /
          ((∏ i : Fin n, (2 : ℝ) ^ (2 * ell.val i + m)) *
            (∏ i : Fin n, ((ell.val i).factorial : ℝ)) *
            (∏ i : Fin n, ((ell.val i + m).factorial : ℝ))) := by
  rw [doubleAlternant_besselSeries_eq_tsum (Nat.cast_nonneg m) x y hx hy hx0 hy0]
  apply tsum_congr
  exact besselSchurTerm_nat m x y

end MatrixBMDrift.CompactHaarSchur
