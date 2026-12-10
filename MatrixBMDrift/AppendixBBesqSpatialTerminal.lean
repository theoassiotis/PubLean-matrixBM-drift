module

public import MatrixBMDrift.AppendixBBesqSpatialForwardBasis
public import Mathlib.LinearAlgebra.Vandermonde

/-! The actual BESQ terminal jets have absolutely integrable pairings
with the virtual forward columns. Their pairing determinant is positive
at every strict nonnegative drift spectrum. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Matrix
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- The scalar terminal test in the product-of-determinants density. -/
def besqArrayTerminalScalar (ν θ : ℝ) (t : Time) (k : ℕ) (y : ℝ) : ℝ :=
  dividedDerivative k (fun x => besqDensity ν t x y) 0 * besselPhi ν θ y

/-- The terminal determinant in the array law consists of exactly these tests. -/
theorem zeroEntranceArrayTerminal_eq_terminalScalar {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (μ : Row n) (t : Time) (x : HalfArray n) :
    zeroEntranceArrayTerminal hn δ μ t x =
      (Matrix.of fun i j : Fin n => besqArrayTerminalScalar (δ/2-1)
        (μ ⟨n-1,by omega⟩/2) t i.val (topRow hn x j)).det := rfl

/-- The actual, absolutely integrable terminal pairing for one ratio column. -/
theorem besqArrayTerminal_ratio_pair {ν r θ : ℝ} (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (t : Time) (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun y => besqArrayRatio ν r θ y * besqArrayTerminalScalar ν θ t k y)
      (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ), besqArrayRatio ν r θ y * besqArrayTerminalScalar ν θ t k y) =
      Real.exp (r*(t:ℝ)) * dividedDerivative k (besselPhi ν r) 0 := by
  have hI := (section5_besq_zero_jet_pair hν hr t ht k 0).1
  simp only [Nat.cast_zero, add_zero] at hI
  have he (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      besqArrayRatio ν r θ y * besqArrayTerminalScalar ν θ t k y =
        ((k.factorial:ℝ))⁻¹ *
          (iteratedDeriv k (fun x => besqDensity ν t x y) 0 * besselPhi ν r y) := by
    unfold besqArrayRatio besqArrayTerminalScalar dividedDerivative
    field_simp [(besselPhi_pos hν hθ hy.le).ne']
  constructor
  · apply (hI.const_mul ((k.factorial:ℝ))⁻¹).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (he y hy).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
      section5_integral_besq_zero_jet_besselPhi hν hr t ht k]
    unfold dividedDerivative
    ring

/-- The rate row and the normalized terminal derivative powers give a
strictly positive determinant, including a zero smallest rate. -/
theorem det_besqTerminalRatioMoment_pos {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (r : Row n) (hr : StrictMono r) (t : Time) :
    0 < (Matrix.of fun i k : Fin n => Real.exp (r i*(t:ℝ)) *
      dividedDerivative k.val (besselPhi ν (r i)) 0).det := by
  let R : Row n := fun i => 2*r i
  have hR : StrictMono R := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (hr hij) (by norm_num)
  let A := Matrix.vandermonde R
  have hEq (i k : Fin n) : dividedDerivative k.val (besselPhi ν (r i)) 0 =
      doubleBesselZeroCoefficient ν k.val * A i k := by
    have hφ : besselPhi ν (r i) = fun z => besselSeries ν (R i*z) := rfl
    rw [hφ, dividedDerivative_besselSeries_mul_zero_right hν]
    rfl
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k => doubleBesselZeroCoefficient ν k.val * A i k
  have hM : (Matrix.of fun i k : Fin n => Real.exp (r i*(t:ℝ)) *
      dividedDerivative k.val (besselPhi ν (r i)) 0) =
      Matrix.of (fun i k => Real.exp (r i*(t:ℝ)) * D i k) := by
    ext i k
    exact congrArg (fun z => Real.exp (r i*(t:ℝ))*z) (hEq i k)
  rw [hM, Matrix.det_mul_column]
  change 0 < (∏ i, Real.exp (r i*(t:ℝ))) * D.det
  unfold D
  rw [Matrix.det_mul_row]
  exact mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)
    (mul_pos (Finset.prod_pos fun i _ => doubleBesselZeroCoefficient_pos hν i.val)
      (InterlacingDiffusions.vandermonde_pos hR))

/-- Full terminal pairing matrix of the actual forward birth functions. -/
def besqArrayTerminalPairing (ν : ℝ) (rate : ℕ → ℝ) (j : ℕ) (t : Time) :
    Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  Matrix.of fun i k => ∫ y in Ioi (0:ℝ),
    besqArrayOddForward ν rate j i.val y * besqArrayTerminalScalar ν (rate j) t k.val y

/-- Every pairing of an actual forward birth function against a terminal
test is integrable, and the genuine pairing matrix is invertible. -/
theorem besqArrayTerminalPairing_pos {ν : ℝ} (hν : 0 ≤ ν)
    (rate : ℕ → ℝ) (j : ℕ) (hRate : ∀ i ≤ j, 0 ≤ rate i)
    (hStrict : ∀ i k, i < k → k ≤ j → rate i < rate k) (t : Time) (ht : 0 < t) :
    (∀ i k : Fin (j+1), IntegrableOn (fun y =>
      besqArrayOddForward ν rate j i.val y * besqArrayTerminalScalar ν (rate j) t k.val y)
      (Ioi (0:ℝ))) ∧ 0 < (besqArrayTerminalPairing ν rate j t).det := by
  obtain ⟨C, hTri, hDiag, hC⟩ := exists_besqArrayOddForward_basis hν rate j hRate hStrict
  let M : Matrix (Fin (j+1)) (Fin (j+1)) ℝ := Matrix.of fun i k =>
    Real.exp (rate i.val*(t:ℝ)) * dividedDerivative k.val (besselPhi ν (rate i.val)) 0
  have hPair (p k : Fin (j+1)) :=
    besqArrayTerminal_ratio_pair hν (hRate p.val (by omega)) (hRate j le_rfl) t ht k.val
  have he (i k : Fin (j+1)) (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      besqArrayOddForward ν rate j i.val y * besqArrayTerminalScalar ν (rate j) t k.val y =
        ∑ p, C i p * (besqArrayRatio ν (rate p.val) (rate j) y *
          besqArrayTerminalScalar ν (rate j) t k.val y) := by
    rw [hC i y hy, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hInt (i k p : Fin (j+1)) :
      Integrable (fun y => C i p * (besqArrayRatio ν (rate p.val) (rate j) y *
        besqArrayTerminalScalar ν (rate j) t k.val y)) (volume.restrict (Ioi 0)) :=
    (hPair p k).1.const_mul _
  constructor
  · intro i k
    apply (integrable_finsetSum Finset.univ fun p _ => hInt i k p).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (he i k y hy).symm
  · have hG : besqArrayTerminalPairing ν rate j t = C*M := by
      ext i k
      change (∫ y in Ioi (0:ℝ), besqArrayOddForward ν rate j i.val y *
        besqArrayTerminalScalar ν (rate j) t k.val y) = (C*M) i k
      rw [setIntegral_congr_fun measurableSet_Ioi (he i k), integral_finsetSum _ (fun p _ => hInt i k p),
        Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_const_mul, (hPair p k).2]
      rfl
    rw [hG, Matrix.det_mul, Matrix.det_of_isUpperTriangular hTri]
    have hMono : StrictMono (fun i : Fin (j+1) => rate i.val) := by
      intro i k hik
      exact hStrict i.val k.val hik (by omega)
    exact mul_pos (Finset.prod_pos fun i _ => hDiag i) (det_besqTerminalRatioMoment_pos hν _ hMono t)

end MatrixBMDrift.AppendixB
