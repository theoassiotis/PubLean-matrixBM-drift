module

public import InfiniteDyson.DenseSaddleVerticalShift

/-! Gaussian domination of the actual finite polynomial numerator on a
vertical strip, discharging the analytic hypotheses in (5.41). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- A finite polynomial factor is absorbed into any positive Gaussian
exponent. The bound is global and its constant is explicit. -/
theorem dense_polynomial_gaussian_absorption {b : ℝ} (hb : 0 < b) (m : ℕ) (s : ℝ) :
    (1 + s ^ 2) ^ m * Real.exp (-b * s ^ 2) ≤
      (m.factorial : ℝ) * Real.exp b / b ^ m := by
  have hfac : 0 < (m.factorial : ℝ) := by positivity
  have hbpow : 0 < b ^ m := pow_pos hb _
  have he := Real.pow_div_factorial_le_exp (b * (1 + s ^ 2)) (by positivity) m
  have hpow : (b * (1 + s ^ 2)) ^ m ≤ (m.factorial : ℝ) * Real.exp (b * (1 + s ^ 2)) := by
    have hh := (div_le_iff₀ hfac).mp he
    nlinarith
  calc
    _ = ((b * (1 + s ^ 2)) ^ m / b ^ m) * Real.exp (-b * s ^ 2) := by
      rw [mul_pow]
      field_simp
    _ ≤ (((m.factorial : ℝ) * Real.exp (b * (1 + s ^ 2))) / b ^ m) *
        Real.exp (-b * s ^ 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hbpow.le) (Real.exp_nonneg _)
    _ = _ := by
      rw [show b * (1 + s ^ 2) = b + b * s ^ 2 by ring, Real.exp_add,
        show -b * s ^ 2 = -(b * s ^ 2) by ring, Real.exp_neg]
      field_simp

/-- On a vertical strip, the literal finite paired polynomial has
polynomial growth in the imaginary coordinate, with a finite constant. -/
theorem exists_denseSaddlePairedPolynomial_strip_bound (a : ℕ → ℝ) (N : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ r s : ℝ, |r| ≤ B →
      ‖denseSaddlePairedPolynomial a N (denseVerticalLinePoint r s)‖ ≤ K * (1 + s ^ 2) ^ N := by
  let coeff := fun j => (1 + B ^ 2) * (1 + |a (j + 1)|⁻¹ ^ 2)
  let K := ∏ j ∈ Finset.range N, coeff j
  have hcoef (j : ℕ) : 0 < coeff j := by unfold coeff; positivity
  refine ⟨K, Finset.prod_pos (fun j _ => hcoef j), ?_⟩
  intro r s hr
  have hr2 : r ^ 2 ≤ B ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hn : ‖denseVerticalLinePoint r s‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm]
    simp [denseVerticalLinePoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖1 - denseVerticalLinePoint r s ^ 2 / (a (j + 1) : ℂ) ^ 2‖ ≤ coeff j * (1 + s ^ 2) := by
    have hnorm := norm_sub_le (1 : ℂ) (denseVerticalLinePoint r s ^ 2 / (a (j + 1) : ℂ) ^ 2)
    simp only [norm_one, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, hn] at hnorm
    have hi : 0 ≤ |a (j + 1)|⁻¹ ^ 2 := sq_nonneg _
    have hden : (r ^ 2 + s ^ 2) / |a (j + 1)| ^ 2 =
        (r ^ 2 + s ^ 2) * |a (j + 1)|⁻¹ ^ 2 := by simp only [div_eq_mul_inv, inv_pow]
    rw [hden] at hnorm
    unfold coeff
    have hprod := mul_nonneg (sq_nonneg B) (sq_nonneg s)
    nlinarith [mul_nonneg hi (sq_nonneg B), mul_nonneg hi hprod,
      mul_le_mul_of_nonneg_right hr2 hi]
  unfold denseSaddlePairedPolynomial
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ Finset.range N, (coeff j * (1 + s ^ 2)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
    _ = _ := by simp [Finset.prod_mul_distrib, K]

/-- The finite source numerator, including the optional origin factor. -/
def denseVerticalShiftNumerator (a : ℕ → ℝ) (N : ℕ) (ε : Bool)
    (t x : ℝ) (z w : ℂ) : ℂ :=
  Complex.exp (denseSaddleQuadraticPhase t x w - denseSaddleQuadraticPhase t x z) *
    (denseSaddlePairedPolynomial a N w / denseSaddlePairedPolynomial a N z) *
      (w / z) ^ (if ε then 1 else 0 : ℕ)

theorem differentiable_denseVerticalShiftNumerator
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) (z : ℂ) :
    Differentiable ℂ (denseVerticalShiftNumerator a N ε t x z) := by
  unfold denseVerticalShiftNumerator denseSaddleQuadraticPhase denseSaddlePairedPolynomial
  fun_prop

/-- The numerator at its Cauchy pole is exactly one, also with the
optional atom, under the genuine polynomial/origin exclusions. -/
theorem denseVerticalShiftNumerator_at_pole
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) (t x : ℝ) {z : ℂ}
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0) (hz : ε = true → z ≠ 0) :
    denseVerticalShiftNumerator a N ε t x z z = 1 := by
  cases ε
  · simp [denseVerticalShiftNumerator, hQ]
  · simp [denseVerticalShiftNumerator, hQ, hz rfl]

/-- The actual finite source numerator has a uniform Gaussian bound on
any fixed vertical strip. The finite degree is absorbed explicitly. -/
theorem exists_denseVerticalShiftNumerator_gaussian_strip
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ)
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ r s : ℝ, |r| ≤ B →
      ‖denseVerticalShiftNumerator a N ε t x z (denseVerticalLinePoint r s)‖ ≤
        K * Real.exp (-κ * s ^ 2) := by
  obtain ⟨P, hP, hPoly⟩ := exists_denseSaddlePairedPolynomial_strip_bound a N hB
  let κ := 1 / (4 * t)
  let m := N + 1
  let A := (B ^ 2 + x ^ 2) / t - (denseSaddleQuadraticPhase t x z).re
  let Z := (1 + ‖z‖⁻¹) * (1 + B ^ 2)
  let C := Real.exp A * ‖denseSaddlePairedPolynomial a N z‖⁻¹ * (P * Z)
  let D := (m.factorial : ℝ) * Real.exp κ / κ ^ m
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (norm_pos_iff.mpr hQ))) (mul_pos hP hZ)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C * D, κ, mul_pos hC hD, hκ, ?_⟩
  intro r s hr
  have hr2 : r ^ 2 ≤ B ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hn : ‖denseVerticalLinePoint r s‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm]
    simp [denseVerticalLinePoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hnBound : ‖denseVerticalLinePoint r s‖ ≤ (1 + B ^ 2) * (1 + s ^ 2) := by
    have hx : ‖denseVerticalLinePoint r s‖ ≤ 1 + ‖denseVerticalLinePoint r s‖ ^ 2 := by
      nlinarith [sq_nonneg (‖denseVerticalLinePoint r s‖ - 1 / 2)]
    rw [hn] at hx
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg s)]
  have hOrigin : ‖(denseVerticalLinePoint r s / z) ^ (if ε then 1 else 0 : ℕ)‖ ≤ Z * (1 + s ^ 2) := by
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, norm_one]
      dsimp only [Z]
      nlinarith [sq_nonneg B, sq_nonneg s, inv_nonneg.mpr (norm_nonneg z),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg z)) (sq_nonneg B),
        mul_nonneg (sq_nonneg B) (sq_nonneg s),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg z)) (sq_nonneg s),
        mul_nonneg (inv_nonneg.mpr (norm_nonneg z))
          (mul_nonneg (sq_nonneg B) (sq_nonneg s))]
    · simp only [↓reduceIte, pow_one, norm_div, div_eq_mul_inv, norm_mul, norm_inv]
      have hh := mul_le_mul_of_nonneg_right hnBound (inv_nonneg.mpr (norm_nonneg z))
      dsimp only [Z]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + B ^ 2) (by positivity : 0 ≤ 1 + s ^ 2)]
  have hPolyOrigin : ‖denseSaddlePairedPolynomial a N (denseVerticalLinePoint r s)‖ *
      ‖(denseVerticalLinePoint r s / z) ^ (if ε then 1 else 0 : ℕ)‖ ≤
        (P * Z) * (1 + s ^ 2) ^ m := by
    have hh := mul_le_mul (hPoly r s hr) hOrigin (norm_nonneg _) (by positivity : 0 ≤ P * (1 + s ^ 2) ^ N)
    simpa only [m, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hQuad : (denseSaddleQuadraticPhase t x (denseVerticalLinePoint r s)).re ≤
      (B ^ 2 + x ^ 2) / t - (2 * κ) * s ^ 2 := by
    unfold denseSaddleQuadraticPhase denseVerticalLinePoint
    rw [show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    have hre : (((r : ℂ) + Complex.I * (s : ℂ) - (x : ℂ)) ^ 2).re = (r - x) ^ 2 - s ^ 2 := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]
    rw [hre]
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    have he : ((B ^ 2 + x ^ 2) / t - (2 * κ) * s ^ 2) * (2 * t) =
        2 * (B ^ 2 + x ^ 2) - s ^ 2 := by dsimp [κ]; field_simp; ring
    rw [he]
    nlinarith [sq_nonneg (r + x)]
  have hExp : Real.exp ((denseSaddleQuadraticPhase t x (denseVerticalLinePoint r s) -
      denseSaddleQuadraticPhase t x z).re) ≤ Real.exp A * Real.exp (-(2 * κ) * s ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Complex.sub_re]
    dsimp only [A]
    linarith
  have hBase : ‖denseVerticalShiftNumerator a N ε t x z (denseVerticalLinePoint r s)‖ ≤
      C * ((1 + s ^ 2) ^ m * Real.exp (-κ * s ^ 2)) * Real.exp (-κ * s ^ 2) := by
    unfold denseVerticalShiftNumerator
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_div, div_eq_mul_inv]
    calc
      _ = Real.exp ((denseSaddleQuadraticPhase t x (denseVerticalLinePoint r s) -
          denseSaddleQuadraticPhase t x z).re) * ‖denseSaddlePairedPolynomial a N z‖⁻¹ *
          (‖denseSaddlePairedPolynomial a N (denseVerticalLinePoint r s)‖ *
            ‖(denseVerticalLinePoint r s / z) ^ (if ε then 1 else 0 : ℕ)‖) := by ring
      _ ≤ (Real.exp A * Real.exp (-(2 * κ) * s ^ 2)) * ‖denseSaddlePairedPolynomial a N z‖⁻¹ *
          ((P * Z) * (1 + s ^ 2) ^ m) := by
        apply mul_le_mul _ hPolyOrigin (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = _ := by
        rw [show -(2 * κ) * s ^ 2 = -κ * s ^ 2 + -κ * s ^ 2 by ring, Real.exp_add]
        dsimp only [C]
        ring
  have hAbs : (1 + s ^ 2) ^ m * Real.exp (-κ * s ^ 2) ≤ D :=
    dense_polynomial_gaussian_absorption hκ m s
  exact hBase.trans (by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAbs hC.le) (Real.exp_nonneg (-κ * s ^ 2))
    simpa only [mul_assoc] using hh)

/-- The exact source Cauchy amplitude, with its optional origin power. -/
def denseVerticalSourceKernel (a : ℕ → ℝ) (N : ℕ) (ε : Bool)
    (t x : ℝ) (z w : ℂ) : ℂ :=
  denseVerticalShiftNumerator a N ε t x z w / (w - z)

/-- Every vertical source integral separated from the fixed pole is
absolutely integrable; the finite polynomial degree causes no exception. -/
theorem integrable_denseVerticalSourceKernel
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) (z : ℂ)
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0) {r : ℝ} (hr : r ≠ z.re) :
    Integrable (fun s : ℝ => denseVerticalSourceKernel a N ε t x z (denseVerticalLinePoint r s)) := by
  obtain ⟨K, κ, hK, hκ, hb⟩ := exists_denseVerticalShiftNumerator_gaussian_strip
    a N ε ht x z hQ (abs_nonneg r)
  exact integrable_denseVertical_cauchy_of_gaussian
    (differentiable_denseVerticalShiftNumerator a N ε t x z) hr hK.le hκ
    (fun s => hb r s le_rfl)

/-- Exact source identity (5.41), including the optional `(w/z)^ε`
factor: moving the upward right line to the upward left line produces
precisely the positive unit residue switch. No decay or integrability
premise remains in this theorem. -/
theorem denseVerticalSourceKernel_shift
    (a : ℕ → ℝ) (N : ℕ) (ε : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) {z : ℂ}
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0) (hz : ε = true → z ≠ 0)
    {u B : ℝ} (huB : u < B) (hzB : z.re < B) (hzu : z.re ≠ u) :
    denseVerticalLineIntegral (denseVerticalSourceKernel a N ε t x z) B =
      denseVerticalLineIntegral (denseVerticalSourceKernel a N ε t x z) u +
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (if u < z.re then (1 : ℂ) else 0) := by
  let D := |u| + |B| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨K, κ, hK, hκ, hb⟩ := exists_denseVerticalShiftNumerator_gaussian_strip a N ε ht x z hQ hD
  have hbound : ∀ q ∈ Icc u B, ∀ s : ℝ,
      ‖denseVerticalShiftNumerator a N ε t x z (denseVerticalLinePoint q s)‖ ≤
        K * Real.exp (-κ * s ^ 2) := by
    intro q hq s
    apply hb q s
    rw [abs_le]
    dsimp only [D]
    constructor <;> linarith [neg_abs_le u, le_abs_self B, abs_nonneg u, abs_nonneg B, hq.1, hq.2]
  have hh := denseVerticalLineIntegral_cauchy_shift_of_gaussian
    (differentiable_denseVerticalShiftNumerator a N ε t x z) huB hzB hzu hK.le hκ hbound
  unfold denseVerticalSourceKernel
  simpa only [denseVerticalShiftNumerator_at_pole a N ε t x hQ hz, mul_one] using hh

/-- Subtracting the two exact origin choices removes the crossed pole.
This is the residue-free movement used in §5.8. -/
theorem denseVerticalSourceKernel_origin_difference_shift
    (a : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) {z : ℂ}
    (hQ : denseSaddlePairedPolynomial a N z ≠ 0) (hz : z ≠ 0)
    {u B : ℝ} (huB : u < B) (hzB : z.re < B) (hzu : z.re ≠ u) :
    denseVerticalLineIntegral (denseVerticalSourceKernel a N true t x z) B -
      denseVerticalLineIntegral (denseVerticalSourceKernel a N false t x z) B =
    denseVerticalLineIntegral (denseVerticalSourceKernel a N true t x z) u -
      denseVerticalLineIntegral (denseVerticalSourceKernel a N false t x z) u := by
  rw [denseVerticalSourceKernel_shift a N true ht x hQ (fun _ => hz) huB hzB hzu,
    denseVerticalSourceKernel_shift a N false ht x hQ (by simp) huB hzB hzu]
  ring

end InfiniteDyson
