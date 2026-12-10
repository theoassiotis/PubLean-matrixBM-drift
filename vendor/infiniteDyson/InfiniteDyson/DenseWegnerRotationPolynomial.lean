module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Rational parametrization of the Gaussian rotation for the quadratic
relative small-value bound. See Kane, arXiv:1104.1209, Lemma 9. -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace InfiniteDyson

noncomputable section

def gaussianRotationDen (t : ℝ) : ℝ := 1 + t ^ 2

def gaussianRotationCos (t : ℝ) : ℝ := (1 - t ^ 2) / gaussianRotationDen t

def gaussianRotationSin (t : ℝ) : ℝ := 2 * t / gaussianRotationDen t

theorem gaussianRotationDen_pos (t : ℝ) : 0 < gaussianRotationDen t := by
  unfold gaussianRotationDen
  positivity

theorem gaussianRotationCos_sq_add_sin_sq (t : ℝ) :
    gaussianRotationCos t ^ 2 + gaussianRotationSin t ^ 2 = 1 := by
  unfold gaussianRotationCos gaussianRotationSin
  have ht := (gaussianRotationDen_pos t).ne'
  field_simp
  unfold gaussianRotationDen
  ring

def gaussianRotationNumerator (g h b : ℝ) : Polynomial ℝ :=
  C (g + b) + C (2 * h) * X + C (b - g) * X ^ 2

def gaussianRotationQuartic {ι : Type*} [Fintype ι] (d b g h : ι → ℝ) (a : ℝ) :
    Polynomial ℝ :=
  (∑ i, C (d i) * gaussianRotationNumerator (g i) (h i) (b i) ^ 2) -
    C a * (1 + X ^ 2) ^ 2

private theorem gaussianRotationNumerator_degree (g h b : ℝ) :
    (gaussianRotationNumerator g h b).natDegree ≤ 2 := by
  unfold gaussianRotationNumerator
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)

theorem gaussianRotationQuartic_degree {ι : Type*} [Fintype ι]
    (d b g h : ι → ℝ) (a : ℝ) :
    (gaussianRotationQuartic d b g h a).natDegree ≤ 4 := by
  classical
  unfold gaussianRotationQuartic
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i _
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_pow_le_of_le 2 (gaussianRotationNumerator_degree (g i) (h i) (b i)))
  · have hden : (1 + (X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by
      rw [natDegree_one_add]
      exact natDegree_X_pow_le 2
    exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hden)

private theorem gaussianRotationNumerator_eval (g h b t : ℝ) :
    (gaussianRotationNumerator g h b).eval t =
      (gaussianRotationCos t * g + gaussianRotationSin t * h + b) * gaussianRotationDen t := by
  simp only [gaussianRotationNumerator, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    gaussianRotationCos, gaussianRotationSin]
  have ht := (gaussianRotationDen_pos t).ne'
  field_simp
  unfold gaussianRotationDen
  ring

theorem gaussianRotationQuartic_eval {ι : Type*} [Fintype ι]
    (d b g h : ι → ℝ) (a t : ℝ) :
    (gaussianRotationQuartic d b g h a).eval t =
      ((∑ i, d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i) ^ 2) - a) *
        gaussianRotationDen t ^ 2 := by
  simp only [gaussianRotationQuartic, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_add,
    eval_one, eval_pow, eval_X, gaussianRotationNumerator_eval]
  rw [sub_mul, Finset.sum_mul]
  unfold gaussianRotationDen
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem hasDerivAt_gaussianRotationDen (t : ℝ) :
    HasDerivAt gaussianRotationDen (2 * t) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).fun_pow 2)
  unfold gaussianRotationDen
  simpa only [Nat.cast_ofNat, Nat.reduceSub, id_eq, pow_one,
    mul_one, zero_add] using h

private theorem hasDerivAt_gaussianRotationCos (t : ℝ) :
    HasDerivAt gaussianRotationCos (-2 * gaussianRotationSin t / gaussianRotationDen t) t := by
  have ht := (gaussianRotationDen_pos t).ne'
  have hnum : HasDerivAt (fun t : ℝ => 1 - t^2) (-(2 * t)) t := by
    simpa [pow_one] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).fun_pow 2)
  have h := hnum.div (hasDerivAt_gaussianRotationDen t) ht
  change HasDerivAt gaussianRotationCos
    ((-(2*t)*gaussianRotationDen t - (1-t^2)*(2*t))/gaussianRotationDen t ^ 2) t at h
  convert h using 1
  unfold gaussianRotationSin
  field_simp
  unfold gaussianRotationDen
  ring

private theorem hasDerivAt_gaussianRotationSin (t : ℝ) :
    HasDerivAt gaussianRotationSin (2 * gaussianRotationCos t / gaussianRotationDen t) t := by
  have ht := (gaussianRotationDen_pos t).ne'
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h := hnum.div (hasDerivAt_gaussianRotationDen t) ht
  change HasDerivAt gaussianRotationSin
    ((2*gaussianRotationDen t - (2*t)*(2*t))/gaussianRotationDen t ^ 2) t at h
  convert h using 1
  unfold gaussianRotationCos
  field_simp
  unfold gaussianRotationDen
  ring

theorem hasDerivAt_gaussianRotationQuadratic {ι : Type*} [Fintype ι]
    (d b g h : ι → ℝ) (a t : ℝ) :
    HasDerivAt (fun s =>
      (∑ i, d i * (gaussianRotationCos s * g i + gaussianRotationSin s * h i + b i) ^ 2) - a)
      (4 / gaussianRotationDen t *
        ∑ i, (d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)) *
          (-gaussianRotationSin t * g i + gaussianRotationCos t * h i)) t := by
  classical
  have h (i : ι) :
      HasDerivAt (fun s => d i * (gaussianRotationCos s * g i + gaussianRotationSin s * h i + b i) ^ 2)
        (4 / gaussianRotationDen t *
          ((d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)) *
            (-gaussianRotationSin t * g i + gaussianRotationCos t * h i))) t := by
    convert (((((hasDerivAt_gaussianRotationCos t).mul_const (g i)).add
      ((hasDerivAt_gaussianRotationSin t).mul_const (h i))).add_const (b i)).pow 2).const_mul
        (d i) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply]
    ring
  simpa only [Finset.mul_sum, sub_zero] using
    (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => h i)).sub_const a

/-- A large derivative of the rotated quadratic forces a large logarithmic
derivative of its polynomial numerator. -/
theorem gaussianRotationQuartic_large_derivative {ι : Type*} [Fintype ι]
    (d b g h : ι → ℝ) (a r t : ℝ) (hr : 2 ≤ r)
    (hq : 0 < |(∑ i, d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)^2) - a|)
    (hlarge : r * |(∑ i, d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)^2) - a| ≤
      |∑ i, (d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)) *
            (-gaussianRotationSin t * g i + gaussianRotationCos t * h i)|)
    (ht : |t| ≤ 1) :
    (gaussianRotationQuartic d b g h a).eval t ≠ 0 ∧
    r * |(gaussianRotationQuartic d b g h a).eval t| ≤
      |(gaussianRotationQuartic d b g h a).derivative.eval t| := by
  let P := gaussianRotationQuartic d b g h a
  let q := fun s =>
    (∑ i, d i * (gaussianRotationCos s * g i + gaussianRotationSin s * h i + b i)^2) - a
  let L := ∑ i, (d i * (gaussianRotationCos t * g i + gaussianRotationSin t * h i + b i)) *
    (-gaussianRotationSin t * g i + gaussianRotationCos t * h i)
  let D := gaussianRotationDen t
  change 0 < |q t| at hq
  change r * |q t| ≤ |L| at hlarge
  have hD : 0 < D := gaussianRotationDen_pos t
  have hEval (s : ℝ) : P.eval s = q s * gaussianRotationDen s ^ 2 :=
    gaussianRotationQuartic_eval d b g h a s
  have hEq : P.derivative.eval t = (4 / D * L) * D^2 + q t * (4 * t * D) := by
    have hpow : HasDerivAt (fun s => gaussianRotationDen s ^ 2) (4 * t * D) t := by
      convert (hasDerivAt_gaussianRotationDen t).fun_pow 2 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, D]
      ring
    have hprod := (hasDerivAt_gaussianRotationQuadratic d b g h a t).fun_mul hpow
    have heq : (fun s => q s * gaussianRotationDen s ^ 2) = fun s => P.eval s := by
      funext s
      exact (hEval s).symm
    have hprod' : HasDerivAt (fun s => q s * gaussianRotationDen s ^ 2)
        ((4 / D * L) * D^2 + q t * (4 * t * D)) t := hprod
    rw [heq] at hprod'
    exact (P.hasDerivAt t).unique hprod'
  have hDle : D ≤ 2 := by
    have hts : t ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using
      (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    unfold D gaussianRotationDen
    linarith
  have hShift : 4 * |t| ≤ 2 * D := by
    unfold D gaussianRotationDen
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hMain : (2 * r * |q t|) * D ^ 2 ≤ |(4 / D * L) * D^2| := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (by norm_num) hD), abs_of_nonneg (sq_nonneg D)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
    calc
      2 * r * |q t| ≤ 2 * |L| := by linarith
      _ ≤ 4 / D * |L| := mul_le_mul_of_nonneg_right ((le_div_iff₀ hD).2 (by linarith)) (abs_nonneg L)
  have hErr : |q t * (4*t*D)| ≤ (2 * |q t|) * D^2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
    calc
      |q t| * (4 * |t| * D) ≤ |q t| * ((2 * D) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hShift hD.le) (abs_nonneg _)
      _ = (2 * |q t|) * D^2 := by ring
  have hTriangle : |(4 / D * L) * D^2| ≤ |P.derivative.eval t| + |q t * (4 * t * D)| := by
    have heq : (4 / D * L) * D^2 = P.derivative.eval t - q t * (4 * t * D) := by rw [hEq]; ring
    rw [heq]
    exact abs_sub _ _
  change P.eval t ≠ 0 ∧ r * |P.eval t| ≤ |P.derivative.eval t|
  rw [hEval t, abs_mul, abs_of_nonneg (sq_nonneg D)]
  refine ⟨mul_ne_zero (abs_pos.mp hq) (pow_ne_zero _ hD.ne'), ?_⟩
  have hdiff : (r * |q t|) * D^2 ≤ (2 * r * |q t|) * D^2 - (2 * |q t|) * D^2 := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg (q t))])
      (sq_nonneg D)
  calc
    r * (|q t| * D^2) = (r * |q t|) * D^2 := by ring
    _ ≤ (2 * r * |q t|) * D^2 - (2 * |q t|) * D^2 := hdiff
    _ ≤ |P.derivative.eval t| := by linarith


end

end InfiniteDyson
