module

public import MatrixBMDrift.WideBesqSemigroup
public import Mathlib.LinearAlgebra.Vandermonde

/-! Polynomial moments of the ordinary squared-Bessel transition, with the
normalization of equation (2) in arXiv:2107.05028v2. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

/-- The polynomial giving the `n`th moment, with gamma shape `a` and scale `c`. -/
noncomputable def besqMomentPolynomial (a c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * besqMomentPolynomial (a + 1) c n +
      C (c * (a + n)) * besqMomentPolynomial a c n

private theorem besqMomentPolynomial_monic_degree (n : ℕ) (a c : ℝ) :
    (besqMomentPolynomial a c n).Monic ∧
      (besqMomentPolynomial a c n).natDegree = n := by
  induction n generalizing a with
  | zero => simp [besqMomentPolynomial]
  | succ n ih =>
    have hp := ih (a + 1)
    have hq := ih a
    have hm : (X * besqMomentPolynomial (a + 1) c n).Monic := monic_X.mul hp.1
    have hd : (X * besqMomentPolynomial (a + 1) c n).natDegree = n + 1 := by
      rw [monic_X.natDegree_mul hp.1, natDegree_X, hp.2]
      omega
    have hlt : (C (c * (a + n)) * besqMomentPolynomial a c n).degree <
        (X * besqMomentPolynomial (a + 1) c n).degree := by
      apply degree_lt_degree
      rw [hd]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [hq.2]; omega)
    constructor
    · exact hm.add_of_left hlt
    · exact (natDegree_add_eq_left_of_degree_lt hlt).trans hd

theorem besqMomentPolynomial_monic (a c : ℝ) (n : ℕ) :
    (besqMomentPolynomial a c n).Monic := (besqMomentPolynomial_monic_degree n a c).1

theorem besqMomentPolynomial_natDegree (a c : ℝ) (n : ℕ) :
    (besqMomentPolynomial a c n).natDegree = n := (besqMomentPolynomial_monic_degree n a c).2

private theorem gamma_add_nat_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = (ascPochhammer ℝ n).eval a * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0),
      ih, ascPochhammer_succ_eval]
    ring

private theorem poissonWeight_succ_mul (r : ℝ) (m : ℕ) :
    poissonWeight r (m + 1) * ((m : ℝ) + 1) = r * poissonWeight r m := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem hasSum_poisson_rising (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (a c : ℝ) :
    HasSum (fun m : ℕ => poissonWeight r m * c^n *
      (ascPochhammer ℝ n).eval ((m : ℝ) + a))
      ((besqMomentPolynomial a c n).eval (c * r)) := by
  induction n generalizing a with
  | zero => simpa [besqMomentPolynomial] using hasSum_poissonWeight hr
  | succ n ih =>
    have hs := (ih (a + 1)).mul_left (c * r)
    have hshift : HasSum (fun m : ℕ => poissonWeight r m * (m : ℝ) * c^(n+1) *
        (ascPochhammer ℝ n).eval ((m : ℝ) + a))
        ((c * r) * (besqMomentPolynomial (a + 1) c n).eval (c * r)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      apply hs.congr_fun
      intro m
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (m : ℝ) + 1 + a = (m : ℝ) + (a + 1) by ring, pow_succ]
      have h := poissonWeight_succ_mul r m
      linear_combination (c^n * c * (ascPochhammer ℝ n).eval ((m : ℝ) + (a + 1))) * h
    have hrest := (ih a).mul_left (c * (a + n))
    convert hshift.add hrest using 1
    · ext m
      rw [ascPochhammer_succ_eval, pow_succ]
      ring
    · simp only [besqMomentPolynomial, eval_add, eval_mul, eval_X, eval_C]

private theorem lintegral_poisson_gamma_moment {a r lam : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlam : 0 ≤ lam) (n : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^n) *
      ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) *
        gammaPDF ((m : ℝ) + a) r y) =
      ENNReal.ofReal ((besqMomentPolynomial a r⁻¹ n).eval (lam / r)) := by
  have heq : (fun y : ℝ => ENNReal.ofReal (y^n) *
      ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) * gammaPDF ((m : ℝ) + a) r y) =
      fun y : ℝ => ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) *
        (ENNReal.ofReal (y^n) * gammaPDF ((m : ℝ) + a) r y) := by
    funext y
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro m
    ac_rfl
  rw [heq, lintegral_tsum]
  · have hm (m : ℕ) : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (poissonWeight lam m) *
          (ENNReal.ofReal (y^n) * gammaPDF ((m : ℝ) + a) r y)) =
        ENNReal.ofReal (poissonWeight lam m * r⁻¹^n *
          (ascPochhammer ℝ n).eval ((m : ℝ) + a)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gammaPDF_moment (by positivity) hr,
        ← ENNReal.ofReal_mul (poissonWeight_nonneg hlam m), gamma_add_nat_of_pos (by positivity)]
      congr 1
      simp only [inv_pow]
      field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) + a)).ne', hr.ne']
    simp_rw [hm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (mul_nonneg (poissonWeight_nonneg hlam m) (by positivity))
        (ascPochhammer_pos n _ (by positivity)).le)
      (hasSum_poisson_rising n hlam a r⁻¹).summable,
      (hasSum_poisson_rising n hlam a r⁻¹).tsum_eq]
    congr 2
    ring
  · intro m
    exact (measurable_const.mul
      ((measurable_id.pow_const n).ennreal_ofReal.mul
        (measurable_gammaPDFReal ((m : ℝ) + a) r).ennreal_ofReal)).aemeasurable

/-- Every ordinary BESQ monomial moment is the evaluation of a monic polynomial
of the same degree in the starting state. -/
theorem lintegral_besqDensity_monomial {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) (n : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besqDensity ν t x y * y^n)) =
      ENNReal.ofReal ((besqMomentPolynomial (ν + 1) (2 * (t : ℝ)) n).eval x) := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besqDensity ν t x y * y^n)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^n) *
        ∑' m : ℕ, ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) *
          gammaPDF ((m : ℝ) + (ν + 1)) ((2 * (t : ℝ))⁻¹) y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [mul_comm (besqDensity ν t x y), ENNReal.ofReal_mul (pow_nonneg hy.le n),
      besqDensity_eq_poisson_gamma_ennreal hν hx t ht hy]
    congr 1
    apply tsum_congr
    intro m
    rw [add_assoc]
  rw [heq, lintegral_poisson_gamma_moment (by linarith) (by positivity) (by positivity)]
  simp only [inv_inv]
  congr 2
  field_simp

theorem besqMomentPolynomial_eval_nonneg {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (n : ℕ) : 0 ≤ (besqMomentPolynomial a c n).eval x := by
  induction n generalizing a with
  | zero => simp [besqMomentPolynomial]
  | succ n ih =>
    simp only [besqMomentPolynomial, eval_add, eval_mul, eval_X, eval_C]
    exact add_nonneg (mul_nonneg hx (ih (by linarith)))
      (mul_nonneg (mul_nonneg hc (by positivity)) (ih ha))

/-- Absolute integrability required by ordered Andréief, for every degree. -/
theorem integrableOn_besqDensity_monomial {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun y => besqDensity ν t x y * y^n) (Ioi (0 : ℝ)) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y => besqDensity ν t x y * y^n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (besqDensity_pos hν hx hy t ht).le (pow_nonneg hy.le n)
  refine ⟨((continuous_besqDensity hν t x).mul (continuous_id.pow n)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn, lintegral_besqDensity_monomial hν hx t ht n]
  exact ENNReal.ofReal_lt_top

/-- The scalar BESQ transition is triangular on monomials with diagonal one. -/
theorem integral_besqDensity_monomial {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) (n : ℕ) :
    (∫ y in Ioi (0 : ℝ), besqDensity ν t x y * y^n) =
      (besqMomentPolynomial (ν + 1) (2 * (t : ℝ)) n).eval x := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y => besqDensity ν t x y * y^n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (besqDensity_pos hν hx hy t ht).le (pow_nonneg hy.le n)
  rw [integral_eq_lintegral_of_nonneg_ae hn
    ((integrableOn_besqDensity_monomial hν hx t ht n).aestronglyMeasurable),
    lintegral_besqDensity_monomial hν hx t ht n, ENNReal.toReal_ofReal]
  exact besqMomentPolynomial_eval_nonneg (by linarith) (by positivity) hx n

@[simp] theorem besqMomentPolynomial_zero_scale (a : ℝ) (n : ℕ) :
    besqMomentPolynomial a 0 n = X^n := by
  induction n generalizing a with
  | zero => simp [besqMomentPolynomial]
  | succ n ih => simp [besqMomentPolynomial, ih, pow_succ, mul_comm]

/-- The actual ordinary BESQ transition maps each monomial to a monic
polynomial of the same degree, including time zero. -/
theorem integral_besqTransition_monomial {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (n : ℕ) :
    (∫ y, y^n ∂besqTransition ν t x) =
      (besqMomentPolynomial (ν + 1) (2 * (t : ℝ)) n).eval x := by
  by_cases ht : t = 0
  · subst t
    simp [besqTransition_zero, Kernel.id_apply]
  · have htpos : 0 < t := lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht)
    rw [besqTransition_apply_of_nonneg hν hx t htpos, densityOn,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_besqDensity hν t x).measurable.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    have heq : (fun y : ℝ => (ENNReal.ofReal (besqDensity ν t x y)).toReal • y^n) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] (fun y => besqDensity ν t x y * y^n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [ENNReal.toReal_ofReal (besqDensity_pos hν hx hy t htpos).le]
      rfl
    rw [integral_congr_ae heq, integral_besqDensity_monomial hν hx t htpos n]

end MatrixBMDrift
