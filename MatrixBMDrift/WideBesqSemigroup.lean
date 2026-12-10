module

public import MatrixBMDrift.BesqSemigroup
public import Mathlib.RingTheory.Binomial
public import InterlacingDiffusions.Kernel.HTransform

/-! Analytic eigenintegrals for the wide-sense squared-Bessel transform. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

private theorem gammaPDF_Ioi_mass {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ y in Ioi (0 : ℝ), gammaPDF a r y) = 1 := by
  have h := lintegral_add_compl (μ := volume) (s := Iio (0 : ℝ)) (gammaPDF a r) measurableSet_Iio
  rw [compl_Iio, lintegral_gammaPDF_of_nonpos (le_refl 0), zero_add,
    lintegral_gammaPDF_eq_one ha hr] at h
  simpa only [restrict_Ioi_eq_restrict_Ici] using h

theorem gammaPDFReal_mul_pow {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < y) (m : ℕ) :
    y^m * gammaPDFReal a r y =
      (Real.Gamma (a + (m : ℝ)) / (Real.Gamma a * r^m)) * gammaPDFReal (a + (m : ℝ)) r y := by
  have ham : 0 < a + (m : ℝ) := by positivity
  have hp : r ^ (a + (m : ℝ)) = r^a * r^m := by
    rw [Real.rpow_add hr, Real.rpow_natCast]
  have hpy : y ^ (a + (m : ℝ) - 1) = y^(a - 1) * y^m := by
    rw [show a + (m : ℝ) - 1 = (a - 1) + (m : ℝ) by ring,
      Real.rpow_add hy, Real.rpow_natCast]
  unfold gammaPDFReal
  rw [ite_eq_left hy.le, ite_eq_left hy.le, hp, hpy]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos ham).ne', hr.ne']

theorem lintegral_gammaPDF_moment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^m) * gammaPDF a r y) =
      ENNReal.ofReal (Real.Gamma (a + (m : ℝ)) / (Real.Gamma a * r^m)) := by
  have ham : 0 < a + (m : ℝ) := by positivity
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^m) * gammaPDF a r y) =
      ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.Gamma (a + (m : ℝ)) / (Real.Gamma a * r^m)) *
          gammaPDF (a + (m : ℝ)) r y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change ENNReal.ofReal (y^m) * ENNReal.ofReal (gammaPDFReal a r y) = _
    rw [← ENNReal.ofReal_mul (pow_nonneg hy.le m), gammaPDFReal_mul_pow ha hr hy,
      ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gammaPDF_Ioi_mass ham hr, mul_one]

noncomputable def besselCoefficient (ν rate : ℝ) (m : ℕ) : ℝ :=
  (rate / 2)^m / ((2 : ℝ)^ν * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))

private theorem besselPhi_term (ν rate y : ℝ) (m : ℕ) :
    (2 * rate * y)^m /
      ((2 : ℝ)^(2 * (m : ℝ) + ν) * (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) =
      besselCoefficient ν rate m * y^m := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, Real.rpow_natCast]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num]
  unfold besselCoefficient
  rw [show 2 * rate * y = (4 : ℝ) * (rate / 2) * y by ring, mul_pow, mul_pow]
  have h4 : (4 : ℝ)^m ≠ 0 := by positivity
  field_simp [h4]

theorem besselPhi_eq_tsum_coeff (ν rate y : ℝ) :
    besselPhi ν rate y = ∑' m : ℕ, besselCoefficient ν rate m * y^m := by
  unfold besselPhi besselSeries
  exact tsum_congr (besselPhi_term ν rate y)

theorem besselCoefficient_nonneg {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (m : ℕ) :
    0 ≤ besselCoefficient ν rate m := by
  unfold besselCoefficient
  positivity

theorem summable_besselPhi_coeff {ν : ℝ} (hν : 0 ≤ ν) (rate y : ℝ) :
    Summable (fun m : ℕ => besselCoefficient ν rate m * y^m) :=
  (summable_besselSeries hν (2 * rate * y)).congr (besselPhi_term ν rate y)

theorem besselPhi_eq_tsum_coeff_ennreal {ν rate y : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hy : 0 ≤ y) :
    ENNReal.ofReal (besselPhi ν rate y) =
      ∑' m : ℕ, ENNReal.ofReal (besselCoefficient ν rate m) * ENNReal.ofReal (y^m) := by
  rw [besselPhi_eq_tsum_coeff,
    ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (besselCoefficient_nonneg hν hrate m)
      (pow_nonneg hy m)) (summable_besselPhi_coeff hν rate y)]
  exact tsum_congr (fun m => ENNReal.ofReal_mul (besselCoefficient_nonneg hν hrate m))

theorem lintegral_besselPhi_gamma {ν rate a r : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besselPhi ν rate y) * gammaPDF a r y) =
      ∑' m : ℕ, ENNReal.ofReal (besselCoefficient ν rate m) *
        ENNReal.ofReal (Real.Gamma (a + (m : ℝ)) / (Real.Gamma a * r^m)) := by
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besselPhi ν rate y) * gammaPDF a r y) =
      ∫⁻ y in Ioi (0 : ℝ), ∑' m : ℕ,
        ENNReal.ofReal (besselCoefficient ν rate m) * (ENNReal.ofReal (y^m) * gammaPDF a r y) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [besselPhi_eq_tsum_coeff_ennreal hν hrate hy.le, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro m
    ac_rfl
  rw [heq, lintegral_tsum]
  · apply tsum_congr
    intro m
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaPDF_moment ha hr]
  · intro m
    exact (measurable_const.mul (((measurable_id.pow_const m).ennreal_ofReal).mul
      (measurable_gammaPDFReal a r).ennreal_ofReal)).aemeasurable

private theorem central_coefficient_moment {ν rate r : ℝ} (hν : 0 ≤ ν) (hr : 0 < r) (m : ℕ) :
    besselCoefficient ν rate m *
      (Real.Gamma (ν + 1 + (m : ℝ)) / (Real.Gamma (ν + 1) * r^m)) =
      (1 / ((2 : ℝ)^ν * Real.Gamma (ν + 1))) *
        ((rate / (2 * r))^m / (m.factorial : ℝ)) := by
  have hΓ : 0 < Real.Gamma ((m : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ₀ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold besselCoefficient
  rw [show ν + 1 + (m : ℝ) = (m : ℝ) + ν + 1 by ring]
  simp only [div_pow, mul_pow]
  field_simp [hΓ.ne', hΓ₀.ne', hr.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν).ne']

/-- The gamma law corresponding to a BESQ process started at zero has the
correct positive-eigenfunction integral. -/
theorem lintegral_besselPhi_central_gamma {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hr : 0 < r) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besselPhi ν rate y) * gammaPDF (ν + 1) r y) =
      ENNReal.ofReal (Real.exp (rate / (2 * r)) /
        ((2 : ℝ)^ν * Real.Gamma (ν + 1))) := by
  rw [lintegral_besselPhi_gamma hν hrate (by linarith) hr]
  have hterm (m : ℕ) : ENNReal.ofReal (besselCoefficient ν rate m) *
      ENNReal.ofReal (Real.Gamma (ν + 1 + (m : ℝ)) / (Real.Gamma (ν + 1) * r^m)) =
      ENNReal.ofReal ((1 / ((2 : ℝ)^ν * Real.Gamma (ν + 1))) *
        ((rate / (2 * r))^m / (m.factorial : ℝ))) := by
    rw [← ENNReal.ofReal_mul (besselCoefficient_nonneg hν hrate m), central_coefficient_moment hν hr]
  simp_rw [hterm]
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate / (2 * r))).mul_left
    (1 / ((2 : ℝ)^ν * Real.Gamma (ν + 1)))
  have hreal : HasSum (fun m : ℕ => (1 / ((2 : ℝ)^ν * Real.Gamma (ν + 1))) *
      ((rate / (2 * r))^m / (m.factorial : ℝ)))
      (Real.exp (rate / (2 * r)) / ((2 : ℝ)^ν * Real.Gamma (ν + 1))) := by
    convert hs using 1
    rw [← Real.exp_eq_exp_ℝ]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hreal.summable, hreal.tsum_eq]

theorem besqDensity_zero_eq_gammaPDFReal (ν : ℝ) (t : Time) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    besqDensity ν t 0 y = gammaPDFReal (ν + 1) ((2 * (t : ℝ))⁻¹) y := by
  rw [besqDensity_eq_poisson_gamma ν 0 t ht hy, tsum_eq_single 0]
  · simp [poissonWeight]
  · intro m hm
    simp [poissonWeight, zero_pow hm]

theorem besselPhi_zero_start (ν rate : ℝ) :
    besselPhi ν rate 0 = 1 / ((2 : ℝ)^ν * Real.Gamma (ν + 1)) := by
  have heq : besselPhi ν rate 0 = besselPhi ν 0 0 := by simp only [besselPhi, mul_zero]
  rw [heq, besselPhi_zero]

theorem lintegral_besqTransition_besselPhi_zero {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (t : Time) :
    (∫⁻ y, ENNReal.ofReal (besselPhi ν rate y) ∂besqTransition ν t 0) =
      ENNReal.ofReal (Real.exp (rate * (t : ℝ)) * besselPhi ν rate 0) := by
  by_cases ht : t = 0
  · subst t
    rw [besqTransition_zero, Kernel.id_apply, lintegral_dirac]
    simp
  · have htpos : 0 < t := lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht)
    have hτ : (0 : ℝ) < t := by exact_mod_cast htpos
    rw [besqTransition_apply_of_nonneg hν (le_refl 0) t htpos, densityOn,
      lintegral_withDensity_eq_lintegral_mul _
        (continuous_besqDensity hν t 0).measurable.ennreal_ofReal
        (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal]
    have heq : (∫⁻ y in Ioi (0 : ℝ),
        ((fun y => ENNReal.ofReal (besqDensity ν t 0 y)) *
          fun y => ENNReal.ofReal (besselPhi ν rate y)) y) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besselPhi ν rate y) *
          gammaPDF (ν + 1) ((2 * (t : ℝ))⁻¹) y := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [Pi.mul_apply]
      rw [besqDensity_zero_eq_gammaPDFReal ν t htpos hy, mul_comm]
      rfl
    rw [heq, lintegral_besselPhi_central_gamma hν hrate (by positivity), besselPhi_zero_start]
    congr 1
    rw [show rate / (2 * (2 * (t : ℝ))⁻¹) = rate * (t : ℝ) by field_simp]
    ring

private theorem gamma_add_nat_eq_asc {b : ℝ} (hb : 0 < b) (N : ℕ) :
    Real.Gamma (b + (N : ℝ)) = Real.Gamma b * (ascPochhammer ℝ N).eval b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : b + (N : ℝ) ≠ 0), ascPochhammer_succ_eval, ih]
    ring

private theorem gamma_choose {b : ℝ} (hb : 0 < b) (N : ℕ) :
    Ring.choose (b + (N : ℝ) - 1) N =
      Real.Gamma (b + (N : ℝ)) / (Real.Gamma b * (N.factorial : ℝ)) := by
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b N
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, Ring.multichoose_eq] at hm
  rw [gamma_add_nat_eq_asc hb N]
  field_simp [(Real.Gamma_pos_of_pos hb).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
  linear_combination hm

/-- Gamma form of Mathlib's generalized Chu--Vandermonde identity. -/
theorem gamma_chuVandermonde {b : ℝ} (hb : 0 < b) (N m : ℕ) :
    Real.Gamma (b + (N : ℝ) + (m : ℝ)) /
      (Real.Gamma (b + (m : ℝ)) * Real.Gamma (b + (N : ℝ))) =
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℝ) * (m.descFactorial k : ℝ) / Real.Gamma (b + (k : ℝ)) := by
  have hΓN := (Real.Gamma_pos_of_pos (show 0 < b + (N : ℝ) by positivity)).ne'
  have hΓm := (Real.Gamma_pos_of_pos (show 0 < b + (m : ℝ) by positivity)).ne'
  have hV := Ring.add_choose_eq (r := (m : ℝ)) (s := b + (N : ℝ) - 1) N (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hV
  simp only [Ring.choose_natCast] at hV
  calc
    _ = ((N.factorial : ℝ) / Real.Gamma (b + (N : ℝ))) *
        Ring.choose ((m : ℝ) + (b + (N : ℝ) - 1)) N := by
      rw [show (m : ℝ) + (b + (N : ℝ) - 1) = (b + (m : ℝ)) + (N : ℝ) - 1 by ring,
        gamma_choose (show 0 < b + (m : ℝ) by positivity)]
      rw [show b + (m : ℝ) + (N : ℝ) = b + (N : ℝ) + (m : ℝ) by ring]
      field_simp [hΓN, hΓm, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
    _ = ∑ k ∈ Finset.range (N + 1), ((N.factorial : ℝ) / Real.Gamma (b + (N : ℝ))) *
        ((m.choose k : ℝ) * Ring.choose (b + (N : ℝ) - 1) (N - k)) := by rw [hV, Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hΓk := (Real.Gamma_pos_of_pos (show 0 < b + (k : ℝ) by positivity)).ne'
      rw [show b + (N : ℝ) - 1 = (b + (k : ℝ)) + ((N - k : ℕ) : ℝ) - 1 by
        rw [Nat.cast_sub hkN]; ring,
        gamma_choose (show 0 < b + (k : ℝ) by positivity)]
      rw [show b + (k : ℝ) + ((N - k : ℕ) : ℝ) = b + (N : ℝ) by rw [Nat.cast_sub hkN]; ring]
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hfac : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
          (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
      field_simp [hΓN, hΓk, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))]
      linear_combination -(m.choose k : ℝ) * hfac

theorem hasSum_exp_factorialMoment (a : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ => a^m / (m.factorial : ℝ) * (m.descFactorial k : ℝ))
      (a^k * Real.exp a) := by
  let f (m : ℕ) : ℝ := a^m / (m.factorial : ℝ) * (m.descFactorial k : ℝ)
  have hfac (n : ℕ) : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) =
      ((n + k).factorial : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k n))
  have hterm (n : ℕ) : f (n + k) = a^k * (a^n / (n.factorial : ℝ)) := by
    dsimp [f]
    rw [pow_add]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    linear_combination a^n * a^k * hfac n
  have hs : HasSum (fun n : ℕ => f (n + k)) (a^k * Real.exp a) := by
    simp only [hterm, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp a).mul_left (a^k)
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [f, Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
  have h := (hasSum_nat_add_iff k).mp hs
  simpa only [hzero, add_zero] using h

theorem tsum_exp_factorialMoment {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (∑' m : ℕ, ENNReal.ofReal (a^m / (m.factorial : ℝ)) *
      ENNReal.ofReal (m.descFactorial k : ℝ)) = ENNReal.ofReal (a^k * Real.exp a) := by
  calc
    _ = ∑' m : ℕ, ENNReal.ofReal (a^m / (m.factorial : ℝ) * (m.descFactorial k : ℝ)) :=
      tsum_congr (fun m => (ENNReal.ofReal_mul (by positivity : 0 ≤ a^m / (m.factorial : ℝ))).symm)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        (hasSum_exp_factorialMoment a k).summable, (hasSum_exp_factorialMoment a k).tsum_eq]

theorem tsum_poissonWeight_factorialMoment {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    (∑' N : ℕ, ENNReal.ofReal (poissonWeight z N) *
      ENNReal.ofReal (N.descFactorial k : ℝ)) = ENNReal.ofReal (z^k) := by
  have heq (N : ℕ) : ENNReal.ofReal (poissonWeight z N) =
      ENNReal.ofReal (Real.exp (-z)) * ENNReal.ofReal (z^N / (N.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold poissonWeight
    ring
  simp only [heq, mul_assoc]
  rw [ENNReal.tsum_mul_left, tsum_exp_factorialMoment hz,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem gamma_chuVandermonde_ennreal {b : ℝ} (hb : 0 < b) (N m : ℕ) :
    ENNReal.ofReal (Real.Gamma (b + (N : ℝ) + (m : ℝ)) /
      (Real.Gamma (b + (m : ℝ)) * Real.Gamma (b + (N : ℝ)))) =
      ∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (b + (k : ℝ)))) *
        ENNReal.ofReal (N.descFactorial k : ℝ) * ENNReal.ofReal (m.descFactorial k : ℝ) := by
  rw [gamma_chuVandermonde hb N m,
    ENNReal.ofReal_sum_of_nonneg (fun k hk => by positivity),
    tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (b + (k : ℝ)))),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.descFactorial_eq_factorial_mul_choose N k, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · intro k hk
    have hNk : N < k := by simp only [Finset.mem_range] at hk; omega
    simp only [Nat.descFactorial_of_lt hNk, Nat.cast_zero, ENNReal.ofReal_zero, mul_zero, zero_mul]

private theorem ennreal_bilinear_tsum (w v c : ℕ → ℝ≥0∞) (d : ℕ → ℕ → ℝ≥0∞) :
    (∑' N : ℕ, w N * ∑' m : ℕ, v m * ∑' k : ℕ, c k * d N k * d m k) =
      ∑' k : ℕ, c k * (∑' N : ℕ, w N * d N k) * (∑' m : ℕ, v m * d m k) := by
  calc
    _ = ∑' N : ℕ, ∑' m : ℕ, ∑' k : ℕ, c k * (w N * d N k) * (v m * d m k) := by
      apply tsum_congr
      intro N
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro m
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      ac_rfl
    _ = ∑' N : ℕ, ∑' k : ℕ, ∑' m : ℕ, c k * (w N * d N k) * (v m * d m k) :=
      tsum_congr (fun N => ENNReal.tsum_comm)
    _ = ∑' k : ℕ, ∑' N : ℕ, ∑' m : ℕ, c k * (w N * d N k) * (v m * d m k) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

private theorem poisson_gamma_bessel_sum {b a z : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    (∑' N : ℕ, ENNReal.ofReal (poissonWeight z N) * ∑' m : ℕ,
      ENNReal.ofReal (a^m / (m.factorial : ℝ)) *
        ENNReal.ofReal (Real.Gamma (b + (N : ℝ) + (m : ℝ)) /
          (Real.Gamma (b + (m : ℝ)) * Real.Gamma (b + (N : ℝ))))) =
      ENNReal.ofReal (Real.exp a) * ∑' k : ℕ,
        ENNReal.ofReal ((z * a)^k / ((k.factorial : ℝ) * Real.Gamma (b + (k : ℝ)))) := by
  simp_rw [gamma_chuVandermonde_ennreal hb]
  rw [ennreal_bilinear_tsum]
  simp_rw [tsum_poissonWeight_factorialMoment hz, tsum_exp_factorialMoment ha]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (b + (k : ℝ)))),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_pow]
  ring

private theorem coefficient_gammaMoment {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hr : 0 < r) (N m : ℕ) :
    besselCoefficient ν rate m *
      (Real.Gamma ((N : ℝ) + ν + 1 + (m : ℝ)) /
        (Real.Gamma ((N : ℝ) + ν + 1) * r^m)) =
      ((2 : ℝ)^ν)⁻¹ * ((rate / (2 * r))^m / (m.factorial : ℝ)) *
        (Real.Gamma ((ν + 1) + (N : ℝ) + (m : ℝ)) /
          (Real.Gamma ((ν + 1) + (m : ℝ)) * Real.Gamma ((ν + 1) + (N : ℝ)))) := by
  unfold besselCoefficient
  rw [show (N : ℝ) + ν + 1 = (ν + 1) + (N : ℝ) by ring,
    show (m : ℝ) + ν + 1 = (ν + 1) + (m : ℝ) by ring]
  simp only [div_pow, mul_pow]
  field_simp [hr.ne']

private theorem lintegral_besselPhi_gamma_shift {ν rate r : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hr : 0 < r) (N : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besselPhi ν rate y) *
      gammaPDF ((N : ℝ) + ν + 1) r y) =
      ENNReal.ofReal (((2 : ℝ)^ν)⁻¹) * ∑' m : ℕ,
        ENNReal.ofReal ((rate / (2 * r))^m / (m.factorial : ℝ)) *
          ENNReal.ofReal (Real.Gamma ((ν + 1) + (N : ℝ) + (m : ℝ)) /
            (Real.Gamma ((ν + 1) + (m : ℝ)) * Real.Gamma ((ν + 1) + (N : ℝ)))) := by
  rw [lintegral_besselPhi_gamma hν hrate (by positivity) hr, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← ENNReal.ofReal_mul (besselCoefficient_nonneg hν hrate m), coefficient_gammaMoment hν hr,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ac_rfl

private theorem besselPhi_standardSeries_ennreal {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) :
    ENNReal.ofReal (besselPhi ν rate x) = ENNReal.ofReal (((2 : ℝ)^ν)⁻¹) *
      ∑' k : ℕ, ENNReal.ofReal ((rate * x / 2)^k /
        ((k.factorial : ℝ) * Real.Gamma ((ν + 1) + (k : ℝ)))) := by
  rw [besselPhi_eq_tsum_coeff_ennreal hν hrate hx, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_mul (besselCoefficient_nonneg hν hrate k),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold besselCoefficient
  rw [show (k : ℝ) + ν + 1 = (ν + 1) + (k : ℝ) by ring,
    show rate * x / 2 = (rate / 2) * x by ring, mul_pow]
  ring

/-- The exact positive BESQ eigenfunction integral for arbitrary nonnegative
starts, obtained by Poisson--gamma mixing and Chu--Vandermonde. -/
theorem lintegral_besqTransition_besselPhi {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    (∫⁻ y, ENNReal.ofReal (besselPhi ν rate y) ∂besqTransition ν t x) =
      ENNReal.ofReal (Real.exp (rate * (t : ℝ)) * besselPhi ν rate x) := by
  by_cases ht : t = 0
  · subst t
    rw [besqTransition_zero, Kernel.id_apply, lintegral_dirac]
    simp
  · have htpos : 0 < t := lt_of_le_of_ne (show 0 ≤ t by positivity) (Ne.symm ht)
    have hτ : (0 : ℝ) < t := by exact_mod_cast htpos
    let r : ℝ := (2 * (t : ℝ))⁻¹
    let a : ℝ := rate / (2 * r)
    let z : ℝ := x / (2 * (t : ℝ))
    have hr : 0 < r := by dsimp [r]; positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have haeq : a = rate * (t : ℝ) := by dsimp [a, r]; field_simp
    have hza : z * a = rate * x / 2 := by dsimp [z, a, r]; field_simp [hτ.ne']
    rw [besqTransition_apply_of_nonneg hν hx t htpos, densityOn,
      lintegral_withDensity_eq_lintegral_mul _
        (continuous_besqDensity hν t x).measurable.ennreal_ofReal
        (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal]
    have heq : (∫⁻ y in Ioi (0 : ℝ),
        ((fun y => ENNReal.ofReal (besqDensity ν t x y)) *
          fun y => ENNReal.ofReal (besselPhi ν rate y)) y) =
        ∫⁻ y in Ioi (0 : ℝ), ∑' N : ℕ, ENNReal.ofReal (poissonWeight z N) *
          (ENNReal.ofReal (besselPhi ν rate y) * gammaPDF ((N : ℝ) + ν + 1) r y) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [Pi.mul_apply]
      rw [besqDensity_eq_poisson_gamma_ennreal hν hx t htpos hy, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro N
      dsimp [z, r]
      ac_rfl
    rw [heq, lintegral_tsum]
    · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_besselPhi_gamma_shift hν hrate hr]
      have hfactor : (∑' N : ℕ, ENNReal.ofReal (poissonWeight z N) *
          (ENNReal.ofReal (((2 : ℝ)^ν)⁻¹) * ∑' m : ℕ,
            ENNReal.ofReal (a^m / (m.factorial : ℝ)) *
              ENNReal.ofReal (Real.Gamma ((ν + 1) + (N : ℝ) + (m : ℝ)) /
                (Real.Gamma ((ν + 1) + (m : ℝ)) * Real.Gamma ((ν + 1) + (N : ℝ)))))) =
          ENNReal.ofReal (((2 : ℝ)^ν)⁻¹) * (∑' N : ℕ, ENNReal.ofReal (poissonWeight z N) *
            ∑' m : ℕ, ENNReal.ofReal (a^m / (m.factorial : ℝ)) *
              ENNReal.ofReal (Real.Gamma ((ν + 1) + (N : ℝ) + (m : ℝ)) /
                (Real.Gamma ((ν + 1) + (m : ℝ)) * Real.Gamma ((ν + 1) + (N : ℝ))))) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro N
        ac_rfl
      rw [hfactor, poisson_gamma_bessel_sum (by linarith : 0 < ν + 1) ha hz]
      simp only [hza]
      rw [haeq]
      rw [mul_left_comm, ← besselPhi_standardSeries_ennreal hν hrate hx,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · intro N
      exact (measurable_const.mul
        ((contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal.mul
          (measurable_gammaPDFReal ((N : ℝ) + ν + 1) r).ennreal_ofReal)).aemeasurable

noncomputable def besqGrowth (rate : ℝ) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rate * (t : ℝ)))

private theorem besqGrowth_posfin (rate : ℝ) (t : Time) :
    0 < besqGrowth rate t ∧ besqGrowth rate t < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩

private theorem besqGrowth_zero (rate : ℝ) : besqGrowth rate 0 = 1 := by simp [besqGrowth]

private theorem besqGrowth_add (rate : ℝ) (s t : Time) :
    besqGrowth rate (s + t) = besqGrowth rate t * besqGrowth rate s := by
  unfold besqGrowth
  rw [NNReal.coe_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

noncomputable def growthIdentity (rate : ℝ) (t : Time) : Kernel ℝ ℝ where
  toFun x := besqGrowth rate t • Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)

private theorem growthIdentity_apply (rate : ℝ) (t : Time) (x : ℝ) :
    growthIdentity rate t x = besqGrowth rate t • Measure.dirac x := rfl

private instance growthIdentity_finite (rate : ℝ) (t : Time) : IsFiniteKernel (growthIdentity rate t) where
  exists_univ_le := ⟨besqGrowth rate t, (besqGrowth_posfin rate t).2, fun x => by
    rw [growthIdentity_apply]
    simp⟩

noncomputable def growthBesqKernel (ν rate : ℝ) (t : Time) : Kernel ℝ ℝ :=
  Kernel.piecewise (s := Ici (0 : ℝ)) measurableSet_Ici (besqTransition ν t) (growthIdentity rate t)

theorem growthBesqKernel_nonneg (ν rate : ℝ) (t : Time) {x : ℝ} (hx : 0 ≤ x) :
    growthBesqKernel ν rate t x = besqTransition ν t x := by
  rw [growthBesqKernel, Kernel.piecewise_apply, ite_eq_left (show x ∈ Ici 0 from hx)]

private theorem growthBesqKernel_neg (ν rate : ℝ) (t : Time) {x : ℝ} (hx : x < 0) :
    growthBesqKernel ν rate t x = besqGrowth rate t • Measure.dirac x := by
  rw [growthBesqKernel, Kernel.piecewise_apply, ite_eq_right (show x ∉ Ici 0 from not_le.mpr hx),
    growthIdentity_apply]

theorem growthBesqKernel_finite {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) (t : Time) :
    IsFiniteKernel (growthBesqKernel ν rate t) := by
  have := isMarkovKernel_besqTransition hν t
  unfold growthBesqKernel
  infer_instance

private theorem growthBesqKernel_zero (ν rate : ℝ) : growthBesqKernel ν rate 0 = Kernel.id := by
  apply Kernel.ext
  intro x
  by_cases hx : 0 ≤ x
  · rw [growthBesqKernel_nonneg ν rate 0 hx, besqTransition_zero]
  · rw [growthBesqKernel_neg ν rate 0 (lt_of_not_ge hx), besqGrowth_zero, one_smul, Kernel.id_apply]

private theorem growthBesqKernel_add {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) (s t : Time) :
    growthBesqKernel ν rate (s + t) = (growthBesqKernel ν rate t).comp (growthBesqKernel ν rate s) := by
  apply Kernel.ext
  intro x
  by_cases hx : 0 ≤ x
  · rw [growthBesqKernel_nonneg ν rate (s + t) hx, Kernel.comp_apply,
      growthBesqKernel_nonneg ν rate s hx]
    have heq : growthBesqKernel ν rate t =ᵐ[besqTransition ν s x] besqTransition ν t :=
      (ae_nonneg_besqTransition hν hx s).mono (fun y hy => growthBesqKernel_nonneg ν rate t hy)
    rw [Measure.bind_congr_right heq, ← Kernel.comp_apply, ← besqTransition_add hν]
  · have hxneg := lt_of_not_ge hx
    rw [Kernel.comp_apply, growthBesqKernel_neg ν rate (s + t) hxneg,
      growthBesqKernel_neg ν rate s hxneg,
      Measure.bind_smul _ _ (Kernel.measurable _).aemeasurable,
      Measure.dirac_bind (Kernel.measurable _), growthBesqKernel_neg ν rate t hxneg,
      smul_smul, besqGrowth_add, mul_comm]

noncomputable def wideBesqWeight (ν rate x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (besselPhi ν rate x) else 1

private theorem wideBesqWeight_measurable {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) :
    Measurable (wideBesqWeight ν rate) :=
  Measurable.ite measurableSet_Ici (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal measurable_const

private theorem wideBesqWeight_posfin {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (x : ℝ) :
    0 < wideBesqWeight ν rate x ∧ wideBesqWeight ν rate x < ∞ := by
  unfold wideBesqWeight
  split_ifs with hx
  · exact ⟨ENNReal.ofReal_pos.mpr (besselPhi_pos hν hrate hx), ENNReal.ofReal_lt_top⟩
  · norm_num

private theorem growthBesqKernel_eigen {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (t : Time) (x : ℝ) :
    (∫⁻ y, wideBesqWeight ν rate y ∂growthBesqKernel ν rate t x) =
      besqGrowth rate t * wideBesqWeight ν rate x := by
  by_cases hx : 0 ≤ x
  · rw [growthBesqKernel_nonneg ν rate t hx]
    have heq : wideBesqWeight ν rate =ᵐ[besqTransition ν t x]
        (fun y => ENNReal.ofReal (besselPhi ν rate y)) := by
      filter_upwards [ae_nonneg_besqTransition hν hx t] with y hy
      simp only [wideBesqWeight, ite_eq_left hy]
    rw [lintegral_congr_ae heq, lintegral_besqTransition_besselPhi hν hrate hx t,
      wideBesqWeight, ite_eq_left hx, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · rw [growthBesqKernel_neg ν rate t (lt_of_not_ge hx), lintegral_smul_measure, lintegral_dirac]
    simp only [smul_eq_mul]

/-- The conservative wide-sense BESQ transition, including an absorbing
extension to negative starts. -/
noncomputable def wideBesqTransition (ν rate : ℝ) (hν : 0 ≤ ν) (t : Time) : Kernel ℝ ℝ := by
  have := growthBesqKernel_finite hν rate t
  exact InterlacingDiffusions.hTransform (growthBesqKernel ν rate t) (besqGrowth rate t) (wideBesqWeight ν rate)

theorem wideBesqTransition_semigroup {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate) :
    wideBesqTransition ν rate hν 0 = Kernel.id ∧
      (∀ t, IsMarkovKernel (wideBesqTransition ν rate hν t)) ∧
      ∀ s t, wideBesqTransition ν rate hν (s + t) =
        (wideBesqTransition ν rate hν t).comp (wideBesqTransition ν rate hν s) := by
  have (t : Time) : IsSFiniteKernel (growthBesqKernel ν rate t) := by
    have := growthBesqKernel_finite hν rate t
    infer_instance
  exact InterlacingDiffusions.hTransform_semigroup (growthBesqKernel ν rate) (besqGrowth rate)
    (wideBesqWeight_measurable hν rate) (wideBesqWeight_posfin hν hrate)
    (besqGrowth_posfin rate) (besqGrowth_zero rate) (besqGrowth_add rate)
    (growthBesqKernel_zero ν rate) (growthBesqKernel_add hν rate) (growthBesqKernel_eigen hν hrate)

noncomputable def wideBesqMarkovSemigroup (ν rate : ℝ) (hν : 0 ≤ ν) (hrate : 0 ≤ rate) : MarkovSemigroup ℝ where
  kernel := wideBesqTransition ν rate hν
  isMarkov := (wideBesqTransition_semigroup hν hrate).2.1
  zero := (wideBesqTransition_semigroup hν hrate).1
  add := (wideBesqTransition_semigroup hν hrate).2.2

theorem continuous_wideBesqDensity {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) (t : Time) (x : ℝ) :
    Continuous (wideBesqDensity ν rate t x) := by
  exact (continuous_const.mul ((contDiff_besselPhi hν rate).continuous.div_const _)).mul
    (continuous_besqDensity hν t x)

theorem wideBesqDensity_pos {ν rate x y : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (hy : 0 < y) (t : Time) (ht : 0 < t) : 0 < wideBesqDensity ν rate t x y := by
  unfold wideBesqDensity
  exact mul_pos (mul_pos (Real.exp_pos _)
    (div_pos (besselPhi_pos hν hrate hy.le) (besselPhi_pos hν hrate hx)))
    (besqDensity_pos hν hx hy t ht)

 
theorem wideBesqTransition_apply_of_nonneg {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    wideBesqTransition ν rate hν t x = densityOn volume (Ioi 0) (wideBesqDensity ν rate t x) := by
  have := growthBesqKernel_finite hν rate t
  have hm := wideBesqWeight_measurable hν rate
  have hw : Measurable (fun y : ℝ => (besqGrowth rate t)⁻¹ * wideBesqWeight ν rate y /
      wideBesqWeight ν rate x) := (measurable_const.mul hm).div measurable_const
  have hc : (besqGrowth rate t)⁻¹ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
    unfold besqGrowth
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    congr 1
    congr 1
    ring
  change InterlacingDiffusions.hTransform (growthBesqKernel ν rate t)
    (besqGrowth rate t) (wideBesqWeight ν rate) x = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hm hm _),
    growthBesqKernel_nonneg ν rate t hx, besqTransition_apply_of_nonneg hν hx t ht, densityOn,
    ← withDensity_mul (volume.restrict (Ioi 0))
      (continuous_besqDensity hν t x).measurable.ennreal_ofReal hw]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [Pi.mul_apply, wideBesqWeight, ite_eq_left hy.le, ite_eq_left hx]
  rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_div_of_pos (besselPhi_pos hν hrate hx),
    ← ENNReal.ofReal_mul (besqDensity_pos hν hx hy t ht).le]
  congr 1
  unfold wideBesqDensity
  ring

theorem wideBesqMarkovSemigroup_hasDensity {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    HasDensityOn ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x)
      volume (Ioi 0) (wideBesqDensity ν rate t x) := by
  change HasDensityOn (wideBesqTransition ν rate hν t x) volume (Ioi 0) (wideBesqDensity ν rate t x)
  rw [wideBesqTransition_apply_of_nonneg hν hrate hx t ht]
  refine ⟨(continuous_wideBesqDensity hν rate t x).measurable.aemeasurable, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (wideBesqDensity_pos hν hrate hx hy t ht).le

theorem wideBesqTransition_apply_of_neg {ν rate x : ℝ} (hν : 0 ≤ ν) (hx : x < 0) (t : Time) :
    wideBesqTransition ν rate hν t x = Measure.dirac x := by
  have := growthBesqKernel_finite hν rate t
  have hm := wideBesqWeight_measurable hν rate
  change InterlacingDiffusions.hTransform (growthBesqKernel ν rate t)
    (besqGrowth rate t) (wideBesqWeight ν rate) x = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight hm hm _),
    growthBesqKernel_neg ν rate t hx, withDensity_smul_measure, dirac_withDensity]
  simp only [wideBesqWeight, ite_eq_right (not_le.mpr hx), mul_one, div_one, smul_smul]
  rw [ENNReal.mul_inv_cancel (besqGrowth_posfin rate t).1.ne' (besqGrowth_posfin rate t).2.ne, one_smul]

theorem lintegral_wideBesqDensity_eq_one {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (t : Time) (ht : 0 < t) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (wideBesqDensity ν rate t x y)) = 1 := by
  have := (wideBesqTransition_semigroup hν hrate).2.1 t
  have h : wideBesqTransition ν rate hν t x univ = 1 := measure_univ
  rw [wideBesqTransition_apply_of_nonneg hν hrate hx t ht, densityOn,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h

theorem lintegral_besqMarkovSemigroup_besselPhi {ν rate x : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) :
    (∫⁻ y, ENNReal.ofReal (besselPhi ν rate y) ∂(besqMarkovSemigroup ν hν).kernel t x) =
      ENNReal.ofReal (Real.exp (rate * (t : ℝ)) * besselPhi ν rate x) :=
  lintegral_besqTransition_besselPhi hν hrate hx t

end MatrixBMDrift
