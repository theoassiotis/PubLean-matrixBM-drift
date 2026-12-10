module

public import InfiniteDyson.RelaxationVerticalPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Trigonometric

/-! The normalized horizontal phase in Lemma 7.7 of
Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section

open Set

namespace InfiniteDyson

noncomputable section

/-- Polar-coordinate expression for the normalized horizontal phase. -/
def limitingHorizontalPhase (q v : ℝ) : ℝ :=
  v ^ 2 / 2 + ((1 + v ^ 2) ^ (q / 2 : ℝ) * Real.cos (q * Real.arctan v) - 1) / q

theorem limitingHorizontalPhase_neg (q v : ℝ) :
    limitingHorizontalPhase q (-v) = limitingHorizontalPhase q v := by
  simp [limitingHorizontalPhase, Real.arctan_neg, mul_neg, Real.cos_neg]

theorem limitingHorizontalPhase_zero (q : ℝ) : limitingHorizontalPhase q 0 = 0 := by
  simp [limitingHorizontalPhase]

theorem hasDerivAt_limitingHorizontalPhase {q v : ℝ} (hq : 0 < q) :
    HasDerivAt (limitingHorizontalPhase q)
      (v - (1 + v ^ 2) ^ ((q - 1) / 2 : ℝ) * Real.sin ((q - 1) * Real.arctan v)) v := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
    convert (hasDerivAt_id v).pow 2 using 1
    · funext x
      rfl
    · simp
  have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * v) v := hsquare.const_add 1
  have hpos : 0 < 1 + v ^ 2 := by positivity
  have hpower := (Real.hasDerivAt_rpow_const (p := q / 2)
    (x := 1 + v ^ 2) (.inl hpos.ne')).comp v hbase
  have hangle := (Real.hasDerivAt_arctan v).const_mul q
  have hcos := (Real.hasDerivAt_cos (q * Real.arctan v)).comp v hangle
  have hd := (hsquare.div_const 2).add ((hpower.mul hcos).sub_const 1 |>.div_const q)
  change HasDerivAt (limitingHorizontalPhase q)
    (2 * v / 2 + ((q / 2 * (1 + v ^ 2) ^ (q / 2 - 1 : ℝ) * (2 * v)) *
      Real.cos (q * Real.arctan v) + (1 + v ^ 2) ^ (q / 2 : ℝ) *
      (-Real.sin (q * Real.arctan v) * (q * (1 / (1 + v ^ 2))))) / q) v at hd
  convert hd using 1
  rw [show (q - 1) * Real.arctan v = q * Real.arctan v - Real.arctan v by ring,
    Real.sin_sub, Real.sin_arctan, Real.cos_arctan, Real.sqrt_eq_rpow,
    show (q - 1) / 2 = (q / 2 : ℝ) - 1 + 1 / 2 by ring,
    Real.rpow_add hpos, Real.rpow_sub_one hpos.ne']
  have hhalf : ((1 + v ^ 2) ^ (1 / (2 : ℝ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hq.ne', hpos.ne', hhalf]
  ring

theorem limitingHorizontalPhase_deriv_pos {q v : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hv : 0 < v) :
    0 < deriv (limitingHorizontalPhase q) v := by
  rw [(hasDerivAt_limitingHorizontalPhase hq).deriv, sub_pos]
  have hva : 0 < Real.arctan v := Real.arctan_pos.mpr hv
  have hva₂ := Real.arctan_lt_pi_div_two v
  have hbase : 1 < 1 + v ^ 2 := by nlinarith
  have hp : 0 < (1 + v ^ 2) ^ ((q - 1) / 2 : ℝ) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hbase) _
  by_cases hq₁ : q ≤ 1
  · have ha : Real.sin ((q - 1) * Real.arctan v) ≤ 0 := by
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq₁) hva.le
      · have h := mul_le_mul_of_nonneg_right (show -1 ≤ q - 1 by linarith) hva.le
        nlinarith [Real.pi_pos]
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le ha).trans_lt hv
  · have ha : 0 < (q - 1) * Real.arctan v := mul_pos (sub_pos.mpr (lt_of_not_ge hq₁)) hva
    have ha₂ : (q - 1) * Real.arctan v < Real.arctan v := by
      simpa using mul_lt_mul_of_pos_right (show q - 1 < 1 by linarith) hva
    have hs := Real.strictMonoOn_sin
      (show (q - 1) * Real.arctan v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], (ha₂.trans hva₂).le⟩)
      (show Real.arctan v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], hva₂.le⟩) ha₂
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hbase
      (show (q - 1) / 2 < (1 / 2 : ℝ) by linarith)
    calc
      _ < (1 + v ^ 2) ^ ((q - 1) / 2 : ℝ) * Real.sin (Real.arctan v) :=
        mul_lt_mul_of_pos_left hs hp
      _ < (1 + v ^ 2) ^ (1 / 2 : ℝ) * Real.sin (Real.arctan v) :=
        mul_lt_mul_of_pos_right hpow (Real.sin_arctan_pos.mpr hv)
      _ = v := by
        rw [← Real.sqrt_eq_rpow, Real.sin_arctan]
        have h : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.2 (zero_lt_one.trans hbase)
        field_simp [h.ne']

/-- The normalized horizontal phase has its unique global minimum at zero. -/
theorem limitingHorizontalPhase_strict_minimum {q v : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hv : v ≠ 0) : 0 < limitingHorizontalPhase q v := by
  have hmono : StrictMonoOn (limitingHorizontalPhase q) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
      (hasDerivAt_limitingHorizontalPhase (v := x) hq).continuousAt.continuousWithinAt)
    intro x hx
    exact limitingHorizontalPhase_deriv_pos hq hq₂ (by simpa using hx)
  have hpositive {w : ℝ} (hw : 0 < w) : 0 < limitingHorizontalPhase q w := by
    simpa only [limitingHorizontalPhase_zero] using hmono le_rfl hw.le hw
  rcases lt_or_gt_of_ne hv with h | h
  · rw [← limitingHorizontalPhase_neg]
    exact hpositive (neg_pos.mpr h)
  · exact hpositive h

/-- The limiting complex phase with the principal power of `-z²`. -/
def limitingComplexPhase (q : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 / 2 + (↑(limitingSaddleAmplitude q / q) : ℂ) * (-z ^ 2) ^ (↑q / 2 : ℂ)

theorem limitingComplexPhase_neg (q : ℝ) (z : ℂ) :
    limitingComplexPhase q (-z) = limitingComplexPhase q z := by
  simp only [limitingComplexPhase, neg_sq]

theorem limitingComplexPhase_re_imaginary (q r : ℝ) :
    (limitingComplexPhase q ((r : ℂ) * Complex.I)).re = limitingVerticalPhase q r := by
  have hsq : ((r : ℂ) * Complex.I) ^ 2 = -(↑(r ^ 2) : ℂ) := by
    rw [mul_pow, Complex.I_sq, Complex.ofReal_pow]
    ring
  have hpow : (r ^ 2) ^ (q / 2 : ℝ) = |r| ^ q := by
    rw [show q / 2 = (1 / 2 : ℝ) * q by ring, Real.rpow_mul (sq_nonneg r),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  unfold limitingComplexPhase limitingVerticalPhase
  rw [hsq, neg_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow (sq_nonneg r),
    hpow]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Complex.ofReal_re _

private theorem norm_one_sub_mul_I (v : ℝ) : ‖(1 : ℂ) - (v : ℂ) * Complex.I‖ =
    Real.sqrt (1 + v ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem arg_one_sub_mul_I (v : ℝ) : ((1 : ℂ) - (v : ℂ) * Complex.I).arg =
    -Real.arctan v := by
  let z : ℂ := 1 - (v : ℂ) * Complex.I
  have hz : 0 < z.re := by simp [z, Complex.sub_re, Complex.mul_re]
  apply Real.strictMonoOn_sin.injOn
  · exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz)).le,
      Complex.arg_le_pi_div_two_iff.mpr (.inl hz.le)⟩
  · obtain ⟨hlo, hhi⟩ := Real.arctan_mem_Ioo v
    exact ⟨by linarith, by linarith⟩
  · rw [Complex.sin_arg, norm_one_sub_mul_I, Real.sin_neg, Real.sin_arctan]
    simp [Complex.sub_im, Complex.mul_im, neg_div]

private theorem re_cpow_one_sub_mul_I (q v : ℝ) :
    (((1 : ℂ) - (v : ℂ) * Complex.I) ^ (q : ℂ)).re =
      (1 + v ^ 2) ^ (q / 2 : ℝ) * Real.cos (q * Real.arctan v) := by
  let z : ℂ := 1 - (v : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [z, Complex.sub_re, Complex.mul_re] at this
  change (z ^ (q : ℂ)).re = _
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add, Complex.log_re, Complex.log_im]
  change Real.exp (Real.log ‖(1 : ℂ) - (v : ℂ) * Complex.I‖ * q) *
    Real.cos (((1 : ℂ) - (v : ℂ) * Complex.I).arg * q) = _
  rw [norm_one_sub_mul_I, arg_one_sub_mul_I, neg_mul, Real.cos_neg, mul_comm (Real.arctan v) q,
    ← Real.rpow_def_of_pos (Real.sqrt_pos.2 (by positivity)), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * q = q / 2 by ring]

private theorem cpow_horizontal_base {u : ℝ} (hu : 0 < u) (v q : ℝ) :
    (-((u : ℂ) * (v + Complex.I)) ^ 2) ^ (↑q / 2 : ℂ) =
      (↑(u ^ q) : ℂ) * ((1 : ℂ) - (v : ℂ) * Complex.I) ^ (q : ℂ) := by
  let z : ℂ := (u : ℂ) * (1 - (v : ℂ) * Complex.I)
  have hzre : 0 < z.re := by
    simpa [z, Complex.mul_re, Complex.sub_re] using hu
  have hbase : -((u : ℂ) * (v + Complex.I)) ^ 2 = z ^ 2 := by
    have he : (u : ℂ) * (v + Complex.I) = z * Complex.I := by
      dsimp [z]
      rw [mul_assoc, sub_mul, one_mul, mul_assoc, Complex.I_mul_I]
      ring
    rw [he, mul_pow, Complex.I_sq]
    ring
  have hroot : (z ^ (2 : ℕ)) ^ ((2 : ℂ)⁻¹) = z := Complex.sq_cpow_two_inv hzre
  have haq : (↑q : ℂ) / 2 = (2 : ℂ)⁻¹ * (q : ℂ) := by ring
  have him : (Complex.log (z ^ (2 : ℕ)) * (2 : ℂ)⁻¹).im =
      (z ^ (2 : ℕ)).arg / 2 := by
    simp [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.log_im, div_eq_mul_inv]
  rw [hbase, haq, Complex.cpow_mul, hroot]
  · have hzn : (1 : ℂ) - (v : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [Complex.sub_re, Complex.mul_re] at this
    have hun : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    dsimp [z]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hun hzn), Complex.log_ofReal_mul hu hzn, add_mul,
      Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hu,
      ← Complex.cpow_def_of_ne_zero hzn]
  · rw [him]
    linarith [Complex.neg_pi_lt_arg (z ^ (2 : ℕ)), Real.pi_pos]
  · rw [him]
    linarith [Complex.arg_le_pi (z ^ (2 : ℕ)), Real.pi_pos]

/-- Exact source normalization on the upper horizontal line. -/
theorem limitingComplexPhase_re_horizontal {q : ℝ} (hq : 0 < q) (hq₂ : q < 2) (v : ℝ) :
    (limitingComplexPhase q ((limitingSaddleHeight q : ℂ) * (v + Complex.I))).re -
      limitingVerticalPhase q (limitingSaddleHeight q) =
      limitingSaddleHeight q ^ 2 * limitingHorizontalPhase q v := by
  let u := limitingSaddleHeight q
  have hu := limitingSaddleHeight_pos hq hq₂
  have hscale : limitingSaddleAmplitude q * u ^ q = u ^ 2 := by
    rw [← limitingSaddleHeight_rpow hq hq₂]
    change u ^ (2 - q : ℝ) * u ^ q = u ^ 2
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_two]
  have hsquare : ((((u : ℂ) * (v + Complex.I)) ^ 2) / 2).re = u ^ 2 * (v ^ 2 - 1) / 2 := by
    rw [pow_two, Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  change (limitingComplexPhase q ((u : ℂ) * (v + Complex.I))).re -
    limitingVerticalPhase q (limitingSaddleHeight q) = u ^ 2 * limitingHorizontalPhase q v
  unfold limitingComplexPhase limitingHorizontalPhase
  rw [Complex.add_re, hsquare, cpow_horizontal_base hu, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_cpow_one_sub_mul_I, div_mul_eq_mul_div, hscale, limitingVerticalPhase_at_height hq hq₂]
  change u ^ 2 * (v ^ 2 - 1) / 2 + u ^ 2 / q *
    ((1 + v ^ 2) ^ (q / 2 : ℝ) * Real.cos (q * Real.arctan v)) -
    (2 - q) / (2 * q) * u ^ 2 =
    u ^ 2 * (v ^ 2 / 2 + ((1 + v ^ 2) ^ (q / 2 : ℝ) *
      Real.cos (q * Real.arctan v) - 1) / q)
  field_simp [hq.ne']
  ring

/-- The unnormalized horizontal strict inequality (7.24) on either line. -/
theorem limitingComplexPhase_re_horizontal_strict {q x : ℝ}
    (hq : 0 < q) (hq₂ : q < 2) (hx : x ≠ 0) :
    let u := limitingSaddleHeight q
    limitingVerticalPhase q u < (limitingComplexPhase q ((x : ℂ) + (u : ℂ) * Complex.I)).re ∧
    limitingVerticalPhase q u < (limitingComplexPhase q ((x : ℂ) - (u : ℂ) * Complex.I)).re := by
  let u := limitingSaddleHeight q
  have hu : 0 < u := limitingSaddleHeight_pos hq hq₂
  have hupper (y : ℝ) (hy : y ≠ 0) :
      limitingVerticalPhase q u < (limitingComplexPhase q ((y : ℂ) + (u : ℂ) * Complex.I)).re := by
    have harg : (u : ℂ) * (((y / u : ℝ) : ℂ) + Complex.I) = (y : ℂ) + (u : ℂ) * Complex.I := by
      have hcancel : u * (y / u) = y := by field_simp [hu.ne']
      rw [mul_add, ← Complex.ofReal_mul, hcancel]
    have he := limitingComplexPhase_re_horizontal hq hq₂ (y / u)
    rw [harg] at he
    exact sub_pos.mp (he ▸ mul_pos (sq_pos_of_pos hu)
      (limitingHorizontalPhase_strict_minimum hq hq₂ (div_ne_zero hy hu.ne')))
  refine ⟨hupper x hx, ?_⟩
  have hn : (-x : ℝ) ≠ 0 := neg_ne_zero.mpr hx
  have he : ((-x : ℝ) : ℂ) + (u : ℂ) * Complex.I = -((x : ℂ) - (u : ℂ) * Complex.I) := by
    rw [Complex.ofReal_neg]
    ring
  simpa only [he, limitingComplexPhase_neg] using hupper (-x) hn

end
end InfiniteDyson
