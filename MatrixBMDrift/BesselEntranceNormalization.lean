module

public import MatrixBMDrift.ConfluentVandermonde
import MatrixBMDrift.ConfluentAlternant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Cast

/-!
# Double-unitary Bessel normalization at a zero starting row

The zero-state jets in one argument are monomials in the other argument.
Their confluent determinant gives the exact normalization for every drift
row, including repeated and zero drift eigenvalues.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBMDrift

theorem iteratedDeriv_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) (j : ℕ) :
    iteratedDeriv j (besselPhi ν rate) x = rate ^ j * besselPhi (ν + j) rate x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hf : iteratedDeriv j (besselPhi ν rate) =
        fun y => rate ^ j * besselPhi (ν + j) rate y :=
      funext ih
    rw [iteratedDeriv_succ, hf,
      ((hasDerivAt_besselPhi (show 0 ≤ ν + (j : ℝ) by positivity) rate x).const_mul
        (rate ^ j)).deriv, pow_succ]
    push_cast
    rw [← add_assoc]
    ring

noncomputable def doubleBesselZeroCoefficient (ν : ℝ) (j : ℕ) : ℝ :=
  besselSeries (ν + j) 0 / ((2 : ℝ)^j * (j.factorial : ℝ))

theorem doubleBesselZeroCoefficient_pos {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ) :
    0 < doubleBesselZeroCoefficient ν j := by
  apply div_pos (besselSeries_pos (show 0 ≤ ν + (j : ℝ) by positivity) le_rfl)
  positivity

theorem dividedDerivative_besselSeries_mul_zero_right {ν : ℝ} (hν : 0 ≤ ν)
    (a : ℝ) (j : ℕ) :
    dividedDerivative j (fun z => besselSeries ν (a*z)) 0 =
      doubleBesselZeroCoefficient ν j * a^j := by
  have he : (fun z => besselSeries ν (a*z)) = besselPhi ν (a/2) := by
    unfold besselPhi
    funext z
    congr 1
    ring
  rw [he, dividedDerivative, iteratedDeriv_besselPhi hν (a/2) 0 j]
  unfold doubleBesselZeroCoefficient besselPhi
  rw [mul_zero, div_pow]
  ring



theorem doubleAlternant_besselSeries_zero_right {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (μ : Row n) :
    doubleAlternant (fun a z => besselSeries ν (a*z)) μ (0 : Row n) =
      ∏ j : Fin n, doubleBesselZeroCoefficient ν j.val := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder μ i) (fun a => a ^ j.val) (μ i)
  have hjet (i j : Fin n) :
      dividedDerivative (confluenceOrder μ i)
        (fun a => dividedDerivative j.val (fun z => besselSeries ν (a*z)) 0) (μ i) =
      doubleBesselZeroCoefficient ν j.val * A i j := by
    simp_rw [dividedDerivative_besselSeries_mul_zero_right hν]
    unfold dividedDerivative
    change iteratedDeriv _ (fun a => doubleBesselZeroCoefficient ν j.val * a ^ j.val) _ / _ =
      doubleBesselZeroCoefficient ν j.val * (_ / _)
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  rw [doubleAlternant, crossBlockVandermonde_zero, mul_one]
  simp_rw [confluenceOrder_zero, Pi.zero_apply, hjet]
  rw [Matrix.det_mul_row, show A.det = crossBlockVandermonde μ from det_dividedDerivative_monomials μ]
  exact mul_div_cancel_right₀ _ (crossBlockVandermonde_ne_zero μ)

private theorem dividedDerivative_monomial (i r : ℕ) (x : ℝ) :
    dividedDerivative r (fun z : ℝ => z^i) x = (i.choose r : ℝ) * x^(i-r) := by
  rw [dividedDerivative, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

private theorem dividedDerivative_besselSeries_mul {ν : ℝ} (hν : 0 ≤ ν)
    (a x : ℝ) (r : ℕ) :
    dividedDerivative r (fun z => besselSeries ν (a*z)) x =
      a^r * (besselSeries (ν+r) (a*x) / ((2 : ℝ)^r * (r.factorial : ℝ))) := by
  have he : (fun z => besselSeries ν (a*z)) = besselPhi ν (a/2) := by
    unfold besselPhi
    funext z
    congr 1
    ring
  rw [he, dividedDerivative, iteratedDeriv_besselPhi hν (a/2) x r]
  unfold besselPhi
  rw [show 2 * (a/2) * x = a*x by ring, div_pow]
  ring

/-- The mixed jets at a zero drift coordinate have the same normalization
as the zero-start jets. This uses the normalized Leibniz rule at zero. -/
theorem dividedDerivative_besselSeries_mul_zero_left {ν : ℝ} (hν : 0 ≤ ν)
    (x : ℝ) (i r : ℕ) :
    dividedDerivative i (fun a => dividedDerivative r (fun z => besselSeries ν (a*z)) x) 0 =
      doubleBesselZeroCoefficient ν i * dividedDerivative r (fun z : ℝ => z^i) x := by
  let g : ℝ → ℝ := fun a =>
    besselSeries (ν+r) (a*x) / ((2 : ℝ)^r * (r.factorial : ℝ))
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    ((contDiff_besselSeries (show 0 ≤ ν+(r : ℝ) by positivity)).comp
      (by fun_prop)).div_const _
  have hmon (k : ℕ) (hk : k ≤ r) :
      dividedDerivative k (fun a : ℝ => a^r) 0 = if k = r then 1 else 0 := by
    simpa only [mul_one] using dividedDerivative_pow_mul_zero (fun _ => 1)
      contDiff_const hk
  have hmon' (k : ℕ) (hne : k ≠ r) :
      dividedDerivative k (fun a : ℝ => a^r) 0 = 0 := by
    simp only [dividedDerivative, iteratedDeriv_fun_pow_zero, ite_eq_right hne, Nat.cast_zero, zero_div]
  simp_rw [dividedDerivative_besselSeries_mul hν _ x r]
  change dividedDerivative i (fun a => a^r * g a) 0 = _
  rw [dividedDerivative_mul (by fun_prop) (hg.contDiffAt.of_le (by exact_mod_cast le_top)),
    dividedDerivative_monomial]
  by_cases hri : r ≤ i
  · rw [Finset.sum_eq_single r]
    · rw [hmon r le_rfl, ite_eq_left rfl, one_mul]
      have hG : dividedDerivative (i-r) g 0 =
          (doubleBesselZeroCoefficient (ν+r) (i-r) * x^(i-r)) /
            ((2 : ℝ)^r * (r.factorial : ℝ)) := by
        have h := dividedDerivative_besselSeries_mul_zero_right
          (show 0 ≤ ν+(r : ℝ) by positivity) x (i-r)
        have he : g = fun a => besselSeries (ν+r) (x*a) * ((2 : ℝ)^r * (r.factorial : ℝ))⁻¹ := by
          funext a
          simp only [g, mul_comm a x, div_eq_mul_inv]
        rw [he, ← h]
        unfold dividedDerivative
        rw [iteratedDeriv_mul_const_field]
        ring
      rw [hG, doubleBesselZeroCoefficient, doubleBesselZeroCoefficient,
        Nat.cast_choose ℝ hri]
      have horder : ν + (r : ℝ) + ((i-r : ℕ) : ℝ) = ν + (i : ℝ) := by
        rw [Nat.cast_sub hri]
        ring
      have hexp : (2 : ℝ)^i = (2 : ℝ)^r * (2 : ℝ)^(i-r) := by
        rw [← pow_add, show r + (i-r) = i by omega]
      rw [horder, hexp]
      field_simp
    · intro k _ hne
      rw [hmon' k hne, zero_mul]
    · intro hr
      exact (hr (Finset.mem_range.mpr (Nat.lt_succ_of_le hri))).elim
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hri),
      Nat.cast_zero, zero_mul, mul_zero]
    intro k hk
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [hmon' k (by omega), zero_mul]

theorem doubleAlternant_besselSeries_zero_left {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (x : Row n) :
    doubleAlternant (fun a z => besselSeries ν (a*z)) (0 : Row n) x =
      ∏ i : Fin n, doubleBesselZeroCoefficient ν i.val := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun z => z^j.val) (x i)
  rw [doubleAlternant, crossBlockVandermonde_zero, one_mul]
  simp_rw [confluenceOrder_zero, Pi.zero_apply, dividedDerivative_besselSeries_mul_zero_left hν]
  change (Matrix.of fun i j : Fin n => doubleBesselZeroCoefficient ν i.val * Aᵀ i j).det /
    crossBlockVandermonde x = _
  rw [Matrix.det_mul_column _ Aᵀ, Matrix.det_transpose,
    show A.det = crossBlockVandermonde x from det_dividedDerivative_monomials x]
  exact mul_div_cancel_right₀ _ (crossBlockVandermonde_ne_zero x)

theorem driftSpectralDensity_zero_drift {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (x y : Row n) :
    driftSpectralDensity ν (0 : Row n) t x y = centralSpectralDensity ν t x y := by
  have hP : 0 < ∏ i : Fin n, doubleBesselZeroCoefficient ν i.val :=
    Finset.prod_pos (fun i _ => doubleBesselZeroCoefficient_pos hν i.val)
  simp [driftSpectralDensity, doubleAlternant_besselSeries_zero_left hν, hP.ne']

private theorem det_vandermonde_eq_crossBlock {n : ℕ} {y : Row n}
    (hy : StrictMono y) :
    (Matrix.vandermonde y).det = crossBlockVandermonde y := by
  classical
  rw [Matrix.det_vandermonde, crossBlockVandermonde]
  apply Finset.prod_congr rfl
  intro i _
  have he : Finset.Ioi i =
      Finset.univ.filter (fun j => i < j ∧ y i ≠ y j) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, (hy h).ne⟩, And.left⟩
  rw [he, Finset.prod_filter]




theorem centralSpectralDensity_zero {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) {y : Row n} (hy : StrictMono y) :
    centralSpectralDensity ν t (0 : Row n) y =
      (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val) *
      (∏ j : Fin n, (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ))^ν *
        Real.exp (-y j / (2 * (t : ℝ)))) *
      crossBlockVandermonde y ^ 2 := by
  classical
  let w : Fin n → ℝ := fun j =>
    (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ))^ν * Real.exp (-y j / (2 * (t : ℝ)))
  let R : Fin n → ℝ := fun i => doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val
  let a : Fin n → ℝ := fun j => y j / (t : ℝ)^2
  let e : ℝ → ℝ := fun x => Real.exp (-x / (2 * (t : ℝ)))
  let g : Fin n → ℝ → ℝ := fun j x => w j * besselSeries ν (a j * x)
  have hp (j : Fin n) : (fun x => besqDensity ν t x (y j)) = fun x => e x * g j x := by
    funext x
    unfold besqDensity
    dsimp only [e, g, w, a]
    rw [show -(x + y j) / (2 * (t : ℝ)) =
      -x / (2 * (t : ℝ)) + -y j / (2 * (t : ℝ)) by ring, Real.exp_add,
      show x * y j / (t : ℝ)^2 = y j / (t : ℝ)^2 * x by ring]
    ring
  have hg (j : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) :=
    contDiff_const.mul ((contDiff_besselSeries hν).comp (by dsimp [a]; fun_prop))
  have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e := by
    dsimp [e]
    fun_prop
  have hjet (i j : Fin n) :
      dividedDerivative i.val (g j) 0 = w j * (R i * y j ^ i.val) := by
    have hmul : dividedDerivative i.val (g j) 0 =
        w j * dividedDerivative i.val (fun x => besselSeries ν (a j*x)) 0 := by
      unfold g dividedDerivative
      rw [iteratedDeriv_const_mul_field, mul_div_assoc]
    rw [hmul, dividedDerivative_besselSeries_mul_zero_right hν]
    dsimp only [a, R]
    rw [div_pow]
    ring
  have hd := det_dividedDerivative_mul
    (show Monotone (0 : Row n) from monotone_const) e g he hg
  rw [centralSpectralDensity, crossBlockVandermonde_zero, div_one]
  simp_rw [hp]
  rw [hd]
  simp only [e, Pi.zero_apply, neg_zero, zero_div, Real.exp_zero, Finset.prod_const_one,
    one_mul, confluenceOrder_zero, hjet]
  have hW := Matrix.det_mul_row w (Matrix.of fun i j : Fin n => R i * y j ^ i.val)
  have hR := Matrix.det_mul_column R (Matrix.of fun i j : Fin n => y j ^ i.val)
  simp only [Matrix.of_apply] at hW hR
  rw [hW, hR]
  have hV : (Matrix.of (fun i j : Fin n => y j ^ i.val)) = (Matrix.vandermonde y)ᵀ := by
    rfl
  rw [hV, Matrix.det_transpose, det_vandermonde_eq_crossBlock hy]
  change _ = (∏ i, R i) * (∏ j, w j) * _
  ring

end MatrixBMDrift
