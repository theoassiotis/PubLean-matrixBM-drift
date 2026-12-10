module

public import InfiniteDyson.Kernels
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! The affine time and space changes in Assiotis–Li, Proposition 3.10,
arXiv:2609.26386v1. -/

@[expose] public section

open MeasureTheory

namespace InfiniteDyson

noncomputable section

/-- The positive time factor in (3.12). -/
def affineTimeFactor (d t : ℝ) : ℝ := 1 - d * t

/-- The time coordinate in (3.12). -/
def affineTime (d t : ℝ) : ℝ := t / affineTimeFactor d t

/-- The spatial coordinate in (3.12). -/
def affineSpace (r d t x : ℝ) : ℝ := (x + r * t) / affineTimeFactor d t

/-- The exponent of the nonvanishing gauge in Proposition 3.10. -/
def affineGaugeExponent (r d t x : ℝ) : ℝ :=
  -r * x - r ^ 2 * t / 2 - d * (x + r * t) ^ 2 / (2 * affineTimeFactor d t)

/-- The gauge in (3.12). -/
def affineGauge (r d t x : ℝ) : ℂ := Complex.exp (affineGaugeExponent r d t x : ℂ)

theorem ExtendedInitial.gamma2_withScalars {b : ℝ} (v : ExtendedInitial b)
    (r d : ℝ) (hd : 0 ≤ d) : (v.withScalars r d hd).gamma2 = d := by
  unfold ExtendedInitial.gamma2
  have h : (v.withScalars r d hd).tailSquares = v.tailSquares := rfl
  rw [h, show (v.withScalars r d hd).delta = v.tailSquares + d from rfl]
  ring

theorem ExtendedInitial.withScalars_self {b : ℝ} (v : ExtendedInitial b) :
    v.withScalars v.gamma1 v.gamma2
      (sub_nonneg.mpr v.squareBound) = v := by
  cases v
  simp only [ExtendedInitial.withScalars, ExtendedInitial.gamma2, add_sub_cancel]

/-- Multiplication by the two Gaussian parameters in (3.11). -/
theorem ExtendedInitial.canonical_withScalars {b : ℝ} (v : ExtendedInitial b)
    (r d : ℝ) (hd : 0 ≤ d) (z : ℂ) :
    (v.withScalars r d hd).canonical z =
      Complex.exp (-(r : ℂ) * z - (d : ℂ) * z ^ 2 / 2) *
        (v.withScalars 0 0 (le_refl 0)).canonical z := by
  unfold ExtendedInitial.canonical
  rw [v.gamma2_withScalars r d hd, v.gamma2_withScalars 0 0 (le_refl 0)]
  simp only [ExtendedInitial.withScalars, Complex.ofReal_zero, neg_zero, zero_mul, zero_div,
    sub_zero, Complex.exp_zero, one_mul]
  ac_rfl

private theorem heat_timeChange_prefactor (s A : ℝ) (hs : 0 ≤ s) :
    ((Real.sqrt (2 * Real.pi * (s / A)) : ℝ) : ℂ)⁻¹ =
      (Real.sqrt A : ℂ) * (Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹ := by
  rw [← mul_div_assoc, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * s)]
  push_cast
  rw [inv_div, div_eq_mul_inv]

private theorem heat_affine_outer_exponent (r d s x : ℝ) (z : ℂ) (hs : 0 < s)
    (hA : 0 < affineTimeFactor d s) :
    -((x : ℂ) - z) ^ 2 / (2 * (s : ℂ)) +
        ((r : ℂ) * z + (d : ℂ) * z ^ 2 / 2) + (affineGaugeExponent r d s x : ℂ) =
      -((affineSpace r d s x : ℂ) - z) ^ 2 / (2 * (affineTime d s : ℂ)) := by
  let A := affineTimeFactor d s
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  unfold affineGaugeExponent affineSpace affineTime
  push_cast
  change -((x : ℂ) - z) ^ 2 / (2 * (s : ℂ)) + _ +
    (-(r : ℂ) * ↑x - (r : ℂ) ^ 2 * ↑s / 2 -
      (d : ℂ) * (↑x + ↑r * ↑s) ^ 2 / (2 * (A : ℂ))) =
    -((↑x + ↑r * ↑s) / (A : ℂ) - z) ^ 2 / (2 * ((s : ℂ) / (A : ℂ)))
  field_simp [hAc, hsc]
  dsimp [A, affineTimeFactor]
  push_cast
  ring

/-- First square completion in the proof of Proposition 3.10. In
multiplicative form it holds without dividing by the gauge. -/
theorem heat_affine_outer (r d s x : ℝ) (z : ℂ) (hs : 0 < s)
    (hA : 0 < affineTimeFactor d s) :
    heat s (x : ℂ) z * Complex.exp ((r : ℂ) * z + (d : ℂ) * z ^ 2 / 2) *
      (affineGauge r d s x * (Real.sqrt (affineTimeFactor d s) : ℂ)) =
    heat (affineTime d s) (affineSpace r d s x : ℂ) z := by
  let A := affineTimeFactor d s
  have heq := heat_affine_outer_exponent r d s x z hs hA
  unfold heat affineGauge affineTime
  rw [heat_timeChange_prefactor s A hs.le]
  calc
    _ = (Real.sqrt A : ℂ) * (Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹ *
        (Complex.exp (-((x : ℂ) - z) ^ 2 / (2 * (s : ℂ))) *
          Complex.exp ((r : ℂ) * z + (d : ℂ) * z ^ 2 / 2) *
            Complex.exp (affineGaugeExponent r d s x : ℂ)) := by ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, heq]; rfl

/-- Second square completion in the proof of Proposition 3.10. -/
theorem heat_affine_inner (r d t y u : ℝ) (ht : 0 < t)
    (hA : 0 < affineTimeFactor d t) :
    heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
      Complex.exp (-(r : ℂ) * (Complex.I * (u : ℂ)) + (d : ℂ) * (u : ℂ) ^ 2 / 2) *
      (Real.sqrt (affineTimeFactor d t) : ℂ) =
    affineGauge r d t y * heat (affineTime d t) (-Complex.I * (affineSpace r d t y : ℂ))
      (u : ℂ) := by
  let A := affineTimeFactor d t
  have heq :
      -(-Complex.I * (y : ℂ) - (u : ℂ)) ^ 2 / (2 * (t : ℂ)) +
        (-(r : ℂ) * (Complex.I * (u : ℂ)) + (d : ℂ) * (u : ℂ) ^ 2 / 2) =
      (affineGaugeExponent r d t y : ℂ) +
        -(-Complex.I * (affineSpace r d t y : ℂ) - (u : ℂ)) ^ 2 / (2 * (affineTime d t : ℂ)) := by
    have hsquare (v : ℝ) : -(-Complex.I * (v : ℂ) - (u : ℂ)) ^ 2 =
        ((v : ℂ) - Complex.I * (u : ℂ)) ^ 2 := by
      linear_combination (-((v : ℂ) ^ 2 + (u : ℂ) ^ 2)) * Complex.I_sq
    rw [hsquare, hsquare]
    have h := heat_affine_outer_exponent r d t y (Complex.I * (u : ℂ)) ht hA
    rw [mul_pow, Complex.I_sq, neg_one_mul] at h
    linear_combination -h
  unfold heat affineGauge affineTime
  rw [heat_timeChange_prefactor t A ht.le]
  calc
    _ = (Real.sqrt A : ℂ) * (Real.sqrt (2 * Real.pi * t) : ℂ)⁻¹ *
        (Complex.exp (-(-Complex.I * (y : ℂ) - (u : ℂ)) ^ 2 / (2 * (t : ℂ))) *
          Complex.exp (-(r : ℂ) * (Complex.I * (u : ℂ)) + (d : ℂ) * (u : ℂ) ^ 2 / 2)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, heq, Complex.exp_add]
      simp only [affineTime]
      ac_rfl

/-- A positive time before the quadratic-defect horizon has positive time factor. -/
theorem affineTimeFactor_pos {b : ℝ} {v : ExtendedInitial b} {t : ℝ}
    (ht : t ∈ v.times) : 0 < affineTimeFactor v.gamma2 t := by
  exact sub_pos.mpr ht.2

/-- The time change in (3.12) has this exact difference on admissible times. -/
theorem affineTime_sub (d s t : ℝ) (hAs : 0 < affineTimeFactor d s)
    (hAt : 0 < affineTimeFactor d t) :
    affineTime d s - affineTime d t = (s - t) / (affineTimeFactor d s * affineTimeFactor d t) := by
  unfold affineTime
  field_simp [hAs.ne', hAt.ne']
  unfold affineTimeFactor
  ring

theorem affineTime_lt_iff (d s t : ℝ) (hAs : 0 < affineTimeFactor d s)
    (hAt : 0 < affineTimeFactor d t) :
    affineTime d t < affineTime d s ↔ t < s := by
  rw [← sub_pos, affineTime_sub d s t hAs hAt, div_pos_iff_of_pos_right (mul_pos hAs hAt),
    sub_pos]

/-- The kernel factor in (3.12), written using the two positive square roots. -/
def affineKernelFactor (r d s x t y : ℝ) : ℂ :=
  affineGauge r d t y /
    (affineGauge r d s x * (Real.sqrt (affineTimeFactor d s) : ℂ) *
      (Real.sqrt (affineTimeFactor d t) : ℂ))

private theorem affineKernelFactor_eq_sqrt_mul (r d s x t y : ℝ)
    (hAs : 0 < affineTimeFactor d s) :
    affineKernelFactor r d s x t y =
      affineGauge r d t y / (affineGauge r d s x *
        (Real.sqrt (affineTimeFactor d s * affineTimeFactor d t) : ℂ)) := by
  rw [Real.sqrt_mul hAs.le]
  push_cast
  simp only [affineKernelFactor, mul_assoc]

private theorem exp_affineGaugeDifference (r d s x t y : ℝ) :
    affineGauge r d t y / affineGauge r d s x =
      Complex.exp ((affineGaugeExponent r d t y : ℂ) - (affineGaugeExponent r d s x : ℂ)) := by
  rw [affineGauge, affineGauge, Complex.exp_sub]

/-- The backward heat term transforms with exactly the same gauge and
Jacobian as the analytic part, as in equation (3.13). -/
theorem heat_affine_backward (r d s x t y : ℝ) (hst : t < s)
    (hAs : 0 < affineTimeFactor d s) (hAt : 0 < affineTimeFactor d t) :
    heat (s - t) (x : ℂ) (y : ℂ) =
      affineKernelFactor r d s x t y *
        heat (affineTime d s - affineTime d t)
          (affineSpace r d s x : ℂ) (affineSpace r d t y : ℂ) := by
  let As := affineTimeFactor d s
  let At := affineTimeFactor d t
  have hAsc : (As : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAs.ne'
  have hAtc : (At : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAt.ne'
  have hdc : (s : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst.ne')
  have hsqrt : (Real.sqrt (As * At) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos hAs hAt)).ne'
  have heq :
      (affineGaugeExponent r d t y : ℂ) - (affineGaugeExponent r d s x : ℂ) +
        -((affineSpace r d s x : ℂ) - (affineSpace r d t y : ℂ)) ^ 2 /
          (2 * (((s - t) / (As * At) : ℝ) : ℂ)) =
        -((x : ℂ) - (y : ℂ)) ^ 2 / (2 * (((s - t) : ℝ) : ℂ)) := by
    unfold affineGaugeExponent affineSpace
    dsimp [As, At, affineTimeFactor] at hAsc hAtc ⊢
    push_cast at hAsc hAtc ⊢
    have hAsc' : 1 - (s : ℂ) * (d : ℂ) ≠ 0 := by rwa [mul_comm]
    have hAtc' : 1 - (t : ℂ) * (d : ℂ) ≠ 0 := by rwa [mul_comm]
    field_simp [hAsc, hAtc, hAsc', hAtc', hdc]
    ring
  rw [affineTime_sub d s t hAs hAt, affineKernelFactor_eq_sqrt_mul r d s x t y hAs]
  unfold heat
  rw [heat_timeChange_prefactor (s - t) (As * At) (sub_nonneg.mpr hst.le)]
  rw [show affineGauge r d t y / (affineGauge r d s x * (Real.sqrt (As * At) : ℂ)) =
    (affineGauge r d t y / affineGauge r d s x) / (Real.sqrt (As * At) : ℂ) by
      rw [div_div]]
  rw [exp_affineGaugeDifference]
  symm
  calc
    _ = (Real.sqrt (2 * Real.pi * (s - t)) : ℂ)⁻¹ *
        (Complex.exp ((affineGaugeExponent r d t y : ℂ) - (affineGaugeExponent r d s x : ℂ)) *
          Complex.exp (-((affineSpace r d s x : ℂ) - (affineSpace r d t y : ℂ)) ^ 2 /
            (2 * (((s - t) / (As * At) : ℝ) : ℂ)))) := by
      field_simp [hsqrt]
      rfl
    _ = _ := by rw [← Complex.exp_add, heq]

theorem backwardHeat_affine (r d s x t y : ℝ) (hAs : 0 < affineTimeFactor d s)
    (hAt : 0 < affineTimeFactor d t) :
    backwardHeat s x t y = affineKernelFactor r d s x t y *
      backwardHeat (affineTime d s) (affineSpace r d s x) (affineTime d t) (affineSpace r d t y) := by
  unfold backwardHeat
  simp only [affineTime_lt_iff d s t hAs hAt]
  split_ifs with hst
  · exact heat_affine_backward r d s x t y hst hAs hAt
  · rw [mul_zero]

private def canonicalGaussian (r d : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(r : ℂ) * z - (d : ℂ) * z ^ 2 / 2)

private theorem canonicalGaussian_ne_zero (r d : ℝ) (z : ℂ) :
    canonicalGaussian r d z ≠ 0 :=
  Complex.exp_ne_zero _

private theorem inv_canonicalGaussian (r d : ℝ) (z : ℂ) :
    (canonicalGaussian r d z)⁻¹ = Complex.exp ((r : ℂ) * z + (d : ℂ) * z ^ 2 / 2) := by
  unfold canonicalGaussian
  rw [← Complex.exp_neg]
  congr 1
  ring

private theorem canonicalGaussian_imaginary (r d u : ℝ) :
    canonicalGaussian r d (Complex.I * (u : ℂ)) =
      Complex.exp (-(r : ℂ) * (Complex.I * (u : ℂ)) + (d : ℂ) * (u : ℂ) ^ 2 / 2) := by
  unfold canonicalGaussian
  rw [mul_pow, Complex.I_sq, neg_one_mul]
  congr 1
  ring

private theorem heat_affine_pair (r d s x t y u : ℝ) (z : ℂ)
    (hs : 0 < s) (ht : 0 < t)
    (hAs : 0 < affineTimeFactor d s) (hAt : 0 < affineTimeFactor d t) :
    heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (u : ℂ) *
      (canonicalGaussian r d (Complex.I * (u : ℂ)) / canonicalGaussian r d z) =
    affineKernelFactor r d s x t y *
      (heat (affineTime d s) (affineSpace r d s x : ℂ) z *
        heat (affineTime d t) (-Complex.I * (affineSpace r d t y : ℂ)) (u : ℂ)) := by
  have hgs : affineGauge r d s x ≠ 0 := Complex.exp_ne_zero _
  have hgt : affineGauge r d t y ≠ 0 := Complex.exp_ne_zero _
  have hss : (Real.sqrt (affineTimeFactor d s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hAs).ne'
  have hst : (Real.sqrt (affineTimeFactor d t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hAt).ne'
  have hi := heat_affine_inner r d t y u ht hAt
  rw [← canonicalGaussian_imaginary] at hi
  have hi' : heat (affineTime d t) (-Complex.I * (affineSpace r d t y : ℂ)) (u : ℂ) =
      heat t (-Complex.I * (y : ℂ)) (u : ℂ) * canonicalGaussian r d (Complex.I * (u : ℂ)) *
        (Real.sqrt (affineTimeFactor d t) : ℂ) / affineGauge r d t y := by
    apply (eq_div_iff hgt).2
    rw [hi, mul_comm]
  rw [hi', ← heat_affine_outer r d s x z hs hAs, affineKernelFactor,
    div_eq_mul_inv, inv_canonicalGaussian]
  field_simp [hgs, hgt, hss, hst]

/-- The fixed-contour integral transforms pointwise with the gauge from (3.12). -/
theorem contourIntegral_affine {b : ℝ} (v : ExtendedInitial b) (r d : ℝ) (hd : 0 ≤ d)
    (s x t y sign : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hAs : 0 < affineTimeFactor d s) (hAt : 0 < affineTimeFactor d t) :
    contourIntegral (v.withScalars r d hd) s x t y sign =
      affineKernelFactor r d s x t y * contourIntegral (v.withScalars 0 0 (le_refl 0))
        (affineTime d s) (affineSpace r d s x) (affineTime d t) (affineSpace r d t y) sign := by
  unfold contourIntegral
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext p
  let z := contourPoint sign p.1
  let w := Complex.I * (p.2 : ℂ)
  let E := (v.withScalars 0 0 (le_refl 0)).canonical
  let T := contourTangent sign p.1
  change heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) * (w - z)⁻¹ *
      ((v.withScalars r d hd).canonical w / (v.withScalars r d hd).canonical z) * T =
    affineKernelFactor r d s x t y *
      (heat (affineTime d s) (affineSpace r d s x : ℂ) z *
        heat (affineTime d t) (-Complex.I * (affineSpace r d t y : ℂ)) (p.2 : ℂ) *
        (w - z)⁻¹ * (E w / E z) * T)
  rw [v.canonical_withScalars r d hd w, v.canonical_withScalars r d hd z, mul_div_mul_comm]
  change _ * (canonicalGaussian r d w / canonicalGaussian r d z * (E w / E z)) * T = _
  calc
    _ = (heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
        (canonicalGaussian r d w / canonicalGaussian r d z)) *
        ((w - z)⁻¹ * (E w / E z) * T) := by ac_rfl
    _ = _ := by rw [heat_affine_pair r d s x t y p.2 z hs ht hAs hAt]; ac_rfl

/-- At the crossing, the two Gaussian factors cancel and the same gauge
transforms the residue correction, as in the proof of (3.12). -/
theorem residueCorrection_affine (r d s x t y : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hAs : 0 < affineTimeFactor d s) (hAt : 0 < affineTimeFactor d t) :
    residueCorrection s x t y = affineKernelFactor r d s x t y *
      residueCorrection (affineTime d s) (affineSpace r d s x) (affineTime d t) (affineSpace r d t y) := by
  unfold residueCorrection
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  have h := heat_affine_pair r d s x t y u (Complex.I * (u : ℂ)) hs ht hAs hAt
  simpa only [div_self (canonicalGaussian_ne_zero r d _), mul_one] using h

/-- Kernel identity (3.12) of Proposition 3.10 on the actual time horizon. -/
theorem extendedKernel_affine {b : ℝ} (v : ExtendedInitial b) {s t : ℝ}
    (hs : s ∈ v.times) (ht : t ∈ v.times) (x y : ℝ) :
    extendedKernel v s x t y = affineKernelFactor v.gamma1 v.gamma2 s x t y *
      extendedKernel (v.withScalars 0 0 (le_refl 0))
        (affineTime v.gamma2 s) (affineSpace v.gamma1 v.gamma2 s x)
        (affineTime v.gamma2 t) (affineSpace v.gamma1 v.gamma2 t y) := by
  let r := v.gamma1
  let d := v.gamma2
  have hd : 0 ≤ d := sub_nonneg.mpr v.squareBound
  have hAs := affineTimeFactor_pos hs
  have hAt := affineTimeFactor_pos ht
  have hv : v.withScalars r d hd = v := v.withScalars_self
  have hc (sign : ℝ) := contourIntegral_affine v r d hd s x t y sign hs.1 ht.1 hAs hAt
  rw [hv] at hc
  unfold extendedKernel
  rw [hc (-1), hc 1, residueCorrection_affine r d s x t y hs.1 ht.1 hAs hAt,
    backwardHeat_affine r d s x t y hAs hAt]
  ring

/-- Formula (3.12) with its single square-root normalization. -/
theorem extendedKernel_affine_source {b : ℝ} (v : ExtendedInitial b) {s t : ℝ}
    (hs : s ∈ v.times) (ht : t ∈ v.times) (x y : ℝ) :
    extendedKernel v s x t y =
      (affineGauge v.gamma1 v.gamma2 t y / (affineGauge v.gamma1 v.gamma2 s x *
        (Real.sqrt (affineTimeFactor v.gamma2 s * affineTimeFactor v.gamma2 t) : ℂ))) *
      extendedKernel (v.withScalars 0 0 (le_refl 0))
        (affineTime v.gamma2 s) (affineSpace v.gamma1 v.gamma2 s x)
        (affineTime v.gamma2 t) (affineSpace v.gamma1 v.gamma2 t y) := by
  rw [extendedKernel_affine v hs ht, affineKernelFactor_eq_sqrt_mul _ _ _ _ _ _ (affineTimeFactor_pos hs)]


end
end InfiniteDyson
