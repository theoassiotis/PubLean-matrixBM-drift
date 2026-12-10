module

public import MatrixBMDrift.Conditioned
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv













@[expose] public section

open scoped Topology
open Filter MeasureTheory Set

namespace MatrixBMDrift

private noncomputable def laguerreMehlerHeineLimit (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (-z)^k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

private noncomputable def regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (-z)^k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

private theorem regularBessel_tsum (ν z : ℝ) :
    laguerreMehlerHeineLimit ν z = ∑' k : ℕ, regularBesselTerm ν k z := by
  rfl

private theorem gamma_lower_shift (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ g : ℝ, 0 < g ∧ ∀ k : ℕ, g ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
  refine ⟨Real.Gamma (ν + 1), Real.Gamma_pos_of_pos (by linarith), ?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 < (k : ℝ) + ν + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one,
      show (k : ℝ) + 1 + ν + 1 = ((k : ℝ) + ν + 1) + 1 by ring,
      Real.Gamma_add_one hx.ne']
    exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos hx).le
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private theorem norm_regularBesselTerm_le {ν g R z : ℝ} {k : ℕ}
    (hg : 0 < g) (hΓ : g ≤ Real.Gamma ((k : ℝ) + ν + 1)) (hz : |z| ≤ R) :
    ‖regularBesselTerm ν k z‖ ≤ g⁻¹ * (R^k / (k.factorial : ℝ)) := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [regularBesselTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (mul_pos hk (hg.trans_le hΓ))]
  calc
    _ ≤ R^k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _)
        (mul_pos hk (hg.trans_le hΓ)).le
    _ = (Real.Gamma ((k : ℝ) + ν + 1))⁻¹ * (R^k / (k.factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hg hΓ)
      (div_nonneg (pow_nonneg ((abs_nonneg _).trans hz) _) hk.le)

private theorem summable_regularBesselTerm (ν : ℝ) (hν : 0 ≤ ν) (z : ℝ) :
    Summable (fun k : ℕ => regularBesselTerm ν k z) := by
  obtain ⟨g, hg, hΓ⟩ := gamma_lower_shift ν hν
  exact ((Real.summable_pow_div_factorial |z|).mul_left g⁻¹).of_norm_bounded
    (fun k => norm_regularBesselTerm_le hg (hΓ k) le_rfl)

private theorem succ_regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) :
    ((k + 1 : ℕ) : ℝ) * regularBesselTerm ν (k + 1) z =
      -z * regularBesselTerm (ν + 1) k z := by
  simp only [regularBesselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ]
  rw [show (k : ℝ) + 1 + ν + 1 = (k : ℝ) + (ν + 1) + 1 by ring]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ *
        ((-z) * (-z)^k * (k.factorial : ℝ)⁻¹ *
          (Real.Gamma ((k : ℝ) + (ν + 1) + 1))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hk, one_mul]; ring

private noncomputable def regularBesselDerivTerm (ν : ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => -regularBesselTerm (ν + 1) k z

private theorem hasDerivAt_regularBesselTerm (ν : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (regularBesselTerm ν k) (regularBesselDerivTerm ν z k) z := by
  cases k with
  | zero =>
    have hzero : regularBesselTerm ν 0 = fun _ => (1 : ℝ) / Real.Gamma (ν + 1) := by
      funext t
      simp [regularBesselTerm]
    rw [hzero, regularBesselDerivTerm]
    exact hasDerivAt_const z _
  | succ k =>
    have h := (((hasDerivAt_id z).neg).pow (k + 1)).div_const
      (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1))
    have he : ((k + 1 : ℕ) : ℝ) * (-z)^k * (-1) /
        (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1)) =
        -regularBesselTerm (ν + 1) k z := by
      simp only [regularBesselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [show (k : ℝ) + 1 + ν + 1 = (k : ℝ) + (ν + 1) + 1 by ring]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        _ = ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ *
            (-((-z)^k * (k.factorial : ℝ)⁻¹ *
              (Real.Gamma ((k : ℝ) + (ν + 1) + 1))⁻¹)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hk, one_mul]; ring
    change HasDerivAt (regularBesselTerm ν (k + 1)) (-regularBesselTerm (ν + 1) k z) z
    rw [← he]
    convert h using 1
    · funext t
      simp only [regularBesselTerm, Pi.pow_apply, Pi.neg_apply, id_eq]
    · simp only [Pi.neg_apply, id_eq, Nat.add_sub_cancel]

private theorem regularBesselDerivTerm_tsum (ν : ℝ) (hν : 0 ≤ ν) (z : ℝ) :
    (∑' k : ℕ, regularBesselDerivTerm ν z k) = -laguerreMehlerHeineLimit (ν + 1) z := by
  have hs := (summable_regularBesselTerm (ν + 1) (by linarith) z).neg
  have hs' : Summable (regularBesselDerivTerm ν z) :=
    (summable_nat_add_iff 1).mp (by simpa [regularBesselDerivTerm, Nat.succ_eq_add_one] using hs)
  rw [hs'.tsum_eq_zero_add, regularBesselDerivTerm, zero_add, regularBessel_tsum, ← tsum_neg]
  rfl

/-- Derivative of the regular Bessel factor, with no restriction on the argument. -/
private theorem hasDerivAt_laguerreMehlerHeineLimit (ν : ℝ) (hν : 0 ≤ ν) (z : ℝ) :
    HasDerivAt (laguerreMehlerHeineLimit ν) (-laguerreMehlerHeineLimit (ν + 1) z) z := by
  let R := |z| + 1
  have hz : z ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  obtain ⟨g, hg, hΓ⟩ := gamma_lower_shift (ν + 1) (by linarith)
  let M (k : ℕ) := g⁻¹ * (R^k / (k.factorial : ℝ))
  let M' : ℕ → ℝ := fun k => match k with | 0 => 0 | j + 1 => M j
  have hM : Summable M := (Real.summable_pow_div_factorial R).mul_left g⁻¹
  have hM' : Summable M' := (summable_nat_add_iff 1).mp hM
  have hbound (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      ‖regularBesselDerivTerm ν x k‖ ≤ M' k := by
    cases k with
    | zero => simp [regularBesselDerivTerm, M']
    | succ k =>
      simpa only [regularBesselDerivTerm, M', norm_neg] using
        (norm_regularBesselTerm_le hg (hΓ k) (abs_lt.mpr hx).le)
  have h := hasDerivAt_tsum_of_isPreconnected hM' isOpen_Ioo isPreconnected_Ioo
    (fun k x _ => hasDerivAt_regularBesselTerm ν k x) hbound hz
    (summable_regularBesselTerm ν hν z) hz
  simpa only [← regularBessel_tsum, regularBesselDerivTerm_tsum ν hν] using h

private theorem regularBesselTerm_shift_order (ν : ℝ) (hν : 0 ≤ ν) (k : ℕ) (z : ℝ) :
    regularBesselTerm ν k z = ((k : ℝ) + ν + 1) * regularBesselTerm (ν + 1) k z := by
  have h : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold regularBesselTerm
  rw [show (k : ℝ) + (ν + 1) + 1 = ((k : ℝ) + ν + 1) + 1 by ring,
    Real.Gamma_add_one h.ne']
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [h.ne', (Real.Gamma_pos_of_pos h).ne', hk]

private theorem regularBessel_recurrence (ν : ℝ) (hν : 0 ≤ ν) (z : ℝ) :
    z * laguerreMehlerHeineLimit (ν + 2) z -
      (ν + 1) * laguerreMehlerHeineLimit (ν + 1) z +
      laguerreMehlerHeineLimit ν z = 0 := by
  let g (k : ℕ) := (ν + 1) * regularBesselTerm (ν + 1) k z
  let h : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | j + 1 => -z * regularBesselTerm (ν + 2) j z
  have hg : Summable g := (summable_regularBesselTerm (ν + 1) (by linarith) z).mul_left _
  have hh : Summable h := (summable_nat_add_iff 1).mp
    ((summable_regularBesselTerm (ν + 2) (by linarith) z).mul_left (-z))
  have he (k : ℕ) : regularBesselTerm ν k z = g k + h k := by
    cases k with
    | zero => simpa [g, h] using regularBesselTerm_shift_order ν hν 0 z
    | succ k =>
      rw [regularBesselTerm_shift_order ν hν]
      dsimp only [g, h]
      rw [show ν + 2 = ν + 1 + 1 by ring, ← succ_regularBesselTerm (ν + 1) k z]
      push_cast
      ring
  have hs := (tsum_congr he).trans (hg.tsum_add hh)
  have hg' : (∑' k, g k) = (ν + 1) * laguerreMehlerHeineLimit (ν + 1) z := by
    rw [regularBessel_tsum, ← tsum_mul_left]
  have hh' : (∑' k, h k) = -z * laguerreMehlerHeineLimit (ν + 2) z := by
    rw [hh.tsum_eq_zero_add, regularBessel_tsum, ← tsum_mul_left]
    exact zero_add _
  rw [hg', hh', ← regularBessel_tsum] at hs
  linarith

private theorem besselSeries_eq_regularFactor (ν z : ℝ) :
    besselSeries ν z = ((2 : ℝ)^ν)⁻¹ * laguerreMehlerHeineLimit ν (-z / 4) := by
  unfold besselSeries laguerreMehlerHeineLimit
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, Real.rpow_natCast]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num, neg_div, neg_neg]
  rw [div_pow]
  ring

/-- Absolute convergence of the defining series at every real argument. -/
theorem summable_besselSeries {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    Summable (fun m : ℕ =>
      z ^ m / ((2 : ℝ) ^ (2 * (m : ℝ) + ν) * (m.factorial : ℝ) *
        Real.Gamma ((m : ℝ) + ν + 1))) := by
  apply ((summable_regularBesselTerm ν hν (-z / 4)).mul_left (((2 : ℝ)^ν)⁻¹)).congr
  intro k
  symm
  unfold regularBesselTerm
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, Real.rpow_natCast]
  norm_num only [show (2 : ℝ)^2 = 4 by norm_num, neg_div, neg_neg]
  rw [div_pow]
  ring

/-- The defining series is strictly positive on the nonnegative half-line. -/
theorem besselSeries_pos {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    0 < besselSeries ν z := by
  rw [besselSeries_eq_regularFactor]
  apply mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  rw [regularBessel_tsum]
  apply (summable_regularBesselTerm ν hν (-z / 4)).tsum_pos (i := 0)
  · intro k
    unfold regularBesselTerm
    apply div_nonneg
    · exact pow_nonneg (by linarith) _
    · exact mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  · simp only [regularBesselTerm, pow_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, zero_add, one_mul]
    exact one_div_pos.mpr (Real.Gamma_pos_of_pos (by linarith))

/-- The derivative normalization has a factor `1/2` when the index is shifted. -/
theorem hasDerivAt_besselSeries {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    HasDerivAt (besselSeries ν) (besselSeries (ν + 1) z / 2) z := by
  have heq : besselSeries ν =
      fun t => ((2 : ℝ)^ν)⁻¹ * laguerreMehlerHeineLimit ν (-t / 4) :=
    funext (besselSeries_eq_regularFactor ν)
  rw [heq]
  convert ((hasDerivAt_laguerreMehlerHeineLimit ν hν (-z / 4)).comp z
    (((hasDerivAt_id z).neg).div_const 4)).const_mul (((2 : ℝ)^ν)⁻¹) using 1
  · rfl
  · rw [besselSeries_eq_regularFactor, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
    simp only [mul_inv_rev]
    ring

theorem deriv_besselSeries {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    deriv (besselSeries ν) z = besselSeries (ν + 1) z / 2 :=
  (hasDerivAt_besselSeries hν z).deriv

/-- The three-term recurrence, including the removable value at zero. -/
theorem besselSeries_recurrence {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    besselSeries ν z = 2 * (ν + 1) * besselSeries (ν + 1) z +
      z * besselSeries (ν + 2) z := by
  have h := regularBessel_recurrence ν hν (-z / 4)
  have hp₁ : (2 : ℝ)^(ν + 1) = (2 : ℝ)^ν * 2 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hp₂ : (2 : ℝ)^(ν + 2) = (2 : ℝ)^ν * 4 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    norm_num
  simp only [besselSeries_eq_regularFactor, hp₁, hp₂, mul_inv_rev]
  linear_combination ((2 : ℝ)^ν)⁻¹ * h

/-- The regular modified Bessel equation as an everywhere-valid real ODE. -/
theorem besselSeries_ode {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    z * deriv (deriv (besselSeries ν)) z +
      (ν + 1) * deriv (besselSeries ν) z = besselSeries ν z / 4 := by
  have h₁ : deriv (besselSeries ν) = fun t => besselSeries (ν + 1) t / 2 :=
    funext (deriv_besselSeries hν)
  have h₂ : deriv (fun t => besselSeries (ν + 1) t / 2) z =
      besselSeries (ν + 2) z / 4 := by
    convert ((hasDerivAt_besselSeries (show 0 ≤ ν + 1 by linarith) z).div_const 2).deriv using 1
    rw [show ν + 1 + 1 = ν + 2 by ring]
    ring
  rw [h₁, h₂]
  have h := besselSeries_recurrence hν z
  change z * (besselSeries (ν + 2) z / 4) +
    (ν + 1) * (besselSeries (ν + 1) z / 2) = besselSeries ν z / 4
  linarith

theorem besselPhi_pos {ν rate x : ℝ} (hν : 0 ≤ ν) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) : 0 < besselPhi ν rate x := by
  exact besselSeries_pos hν (by positivity)

theorem hasDerivAt_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) :
    HasDerivAt (besselPhi ν rate) (rate * besselPhi (ν + 1) rate x) x := by
  unfold besselPhi
  convert (hasDerivAt_besselSeries hν (2 * rate * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * rate)) using 1
  · rfl
  · ring

theorem deriv_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) :
    deriv (besselPhi ν rate) x = rate * besselPhi (ν + 1) rate x :=
  (hasDerivAt_besselPhi hν rate x).deriv

theorem deriv_deriv_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) :
    deriv (deriv (besselPhi ν rate)) x = rate^2 * besselPhi (ν + 2) rate x := by
  rw [show deriv (besselPhi ν rate) = fun y => rate * besselPhi (ν + 1) rate y from
    funext (deriv_besselPhi hν rate)]
  convert ((hasDerivAt_besselPhi (show 0 ≤ ν + 1 by linarith) rate x).const_mul rate).deriv using 1
  rw [show ν + 1 + 1 = ν + 2 by ring]
  ring

/-- The squared-Bessel generator eigenfunction equation in Sections 3 and 4,
with dimension `δ = 2 * (ν + 1)`. -/
theorem diffusionGenerator_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate x : ℝ) :
    diffusionGenerator (fun y => 2 * y) (fun _ => 2 * (ν + 1))
      (besselPhi ν rate) x = rate * besselPhi ν rate x := by
  simp only [diffusionGenerator, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_deriv_besselPhi hν, deriv_besselPhi hν]
  have h := besselSeries_recurrence hν (2 * rate * x)
  change 2 * x * (rate^2 * besselSeries (ν + 2) (2 * rate * x)) +
    2 * (ν + 1) * (rate * besselSeries (ν + 1) (2 * rate * x)) =
      rate * besselSeries ν (2 * rate * x)
  linear_combination -rate * h

/-- The regular series is smooth across the removable singularity at zero. -/
theorem contDiff_besselSeries {ν : ℝ} (hν : 0 ≤ ν) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (besselSeries ν) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing ν with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun z => (hasDerivAt_besselSeries hν z).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiff_succ_iff_deriv]
    refine ⟨fun z => (hasDerivAt_besselSeries hν z).differentiableAt, by simp, ?_⟩
    rw [show deriv (besselSeries ν) = fun z => besselSeries (ν + 1) z / 2 from
      funext (deriv_besselSeries hν)]
    exact (ih (show 0 ≤ ν + 1 by linarith)).div_const 2

theorem contDiff_besselPhi {ν : ℝ} (hν : 0 ≤ ν) (rate : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (besselPhi ν rate) := by
  exact (contDiff_besselSeries hν).comp (contDiff_const.mul contDiff_id)

/-- A positive spectral parameter gives the increasing squared-Bessel eigenfunction. -/
theorem strictMonoOn_besselPhi {ν rate : ℝ} (hν : 0 ≤ ν) (hrate : 0 < rate) :
    StrictMonoOn (besselPhi ν rate) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_besselPhi hν rate).continuous.continuousOn
  intro x hx
  rw [deriv_besselPhi hν]
  exact mul_pos hrate (besselPhi_pos (by linarith) hrate.le (interior_subset hx))

end MatrixBMDrift
