module

public import InfiniteDyson.Parameters
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Bounds for one canonical factor in Assiotis–Li, arXiv:2609.26386v1,
§3.1, (3.3), Lemma 3.5 and the separation estimate used in (3.5). -/

@[expose] public section

open Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- Squared distance to the pole on the rays in Lemma 3.5. -/
def contourRayQuadratic (a : ℝ) : ℝ := 1 - 2 * a + 4 * a ^ 2 / 3

/-- The logarithmic auxiliary function in the proof of Lemma 3.5. -/
def contourRayLogBound (a : ℝ) : ℝ :=
  a + a ^ 2 / 3 + (1 / 2 : ℝ) * Real.log (contourRayQuadratic a)

/-- The positive denominator and separation constant in Lemma 3.5 and (3.5). -/
theorem contourRayQuadratic_ge_quarter (a : ℝ) :
    1 / 4 ≤ contourRayQuadratic a := by
  dsimp [contourRayQuadratic]
  nlinarith [sq_nonneg (a - 3 / 4)]

/-- The denominator of the derivative in Lemma 3.5 is strictly positive. -/
theorem contourRayQuadratic_pos (a : ℝ) : 0 < contourRayQuadratic a := by
  have h := contourRayQuadratic_ge_quarter a
  linarith

/-- The exact derivative of the auxiliary function from Lemma 3.5. -/
theorem hasDerivAt_contourRayLogBound (a : ℝ) :
    HasDerivAt contourRayLogBound (8 * a ^ 3 / (9 * contourRayQuadratic a)) a := by
  have hq : HasDerivAt contourRayQuadratic (-2 + 8 * a / 3) a := by
    convert! (((hasDerivAt_const a (1 : ℝ)).sub
      ((hasDerivAt_id a).const_mul 2)).add
      (((hasDerivAt_id a).pow 2).const_mul 4 |>.div_const 3)) using 1
    simp only [id_eq]
    ring
  have h := ((hasDerivAt_id a).add (((hasDerivAt_id a).pow 2).div_const 3)).add
    ((hq.log (contourRayQuadratic_pos a).ne').const_mul (1 / 2 : ℝ))
  convert! h using 1
  simp only [id_eq]
  field_simp [(contourRayQuadratic_pos a).ne']
  dsimp [contourRayQuadratic]
  ring

/-- The derivative written with the denominator displayed in Lemma 3.5. -/
theorem deriv_contourRayLogBound (a : ℝ) :
    deriv contourRayLogBound a = 8 * a ^ 3 / (3 * (4 * a ^ 2 - 6 * a + 3)) := by
  rw [(hasDerivAt_contourRayLogBound a).deriv]
  congr 1
  dsimp [contourRayQuadratic]
  ring

/-- Lemma 3.5: the auxiliary function attains its global minimum at zero. -/
theorem contourRayLogBound_nonneg (a : ℝ) : 0 ≤ contourRayLogBound a := by
  have hd : Differentiable ℝ contourRayLogBound :=
    fun u => (hasDerivAt_contourRayLogBound u).differentiableAt
  have hzero : contourRayLogBound 0 = 0 := by
    simp [contourRayLogBound, contourRayQuadratic]
  by_cases ha : 0 ≤ a
  · have hm : MonotoneOn contourRayLogBound (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
        hd.differentiableOn
      intro u hu
      rw [(hasDerivAt_contourRayLogBound u).deriv]
      have hu' : 0 ≤ u := le_of_lt (show 0 < u by simpa using hu)
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu' 3))
        (mul_nonneg (by norm_num) (contourRayQuadratic_pos u).le)
    simpa [hzero] using hm (show (0 : ℝ) ∈ Ici 0 by simp) ha ha
  · have ha' : a ≤ 0 := le_of_not_ge ha
    have hm : AntitoneOn contourRayLogBound (Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hd.continuous.continuousOn
        hd.differentiableOn
      intro u hu
      rw [(hasDerivAt_contourRayLogBound u).deriv]
      have hu' : u ≤ 0 := le_of_lt (show u < 0 by simpa using hu)
      have hc : u ^ 3 ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hu' (sq_nonneg u)]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc)
        (mul_nonneg (by norm_num) (contourRayQuadratic_pos u).le)
    simpa [hzero] using hm ha' (show (0 : ℝ) ∈ Iic 0 by simp) ha'

/-- The absolute-value ray equation in Lemma 3.5 implies the squared
coordinate equation used in the one-variable calculation. -/
theorem ray_sq_relation {z : ℂ} (hz : |z.re| = Real.sqrt 3 * |z.im|) :
    z.re ^ 2 = 3 * z.im ^ 2 := by
  calc
    z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
    _ = (Real.sqrt 3 * |z.im|) ^ 2 := congrArg (fun a : ℝ => a ^ 2) hz
    _ = 3 * z.im ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]

/-- Squared distance to one on the rays of Lemma 3.5. -/
theorem norm_one_sub_sq_on_ray {z : ℂ} (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖1 - z‖ ^ 2 = contourRayQuadratic z.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  dsimp [contourRayQuadratic]
  nlinarith

/-- The factor separation estimate used in (3.5). -/
theorem quarter_le_norm_one_sub_sq_on_ray {z : ℂ}
    (hz : |z.re| = Real.sqrt 3 * |z.im|) : 1 / 4 ≤ ‖1 - z‖ ^ 2 := by
  rw [norm_one_sub_sq_on_ray (ray_sq_relation hz)]
  exact contourRayQuadratic_ge_quarter z.re

/-- Lemma 3.5 in squared-coordinate form, proved using its logarithmic
auxiliary function and its minimum at zero. -/
theorem inv_norm_genusFactor_le_exp_on_ray_sq {z : ℂ}
    (hz : z.re ^ 2 = 3 * z.im ^ 2) :
    ‖genusFactor z‖⁻¹ ≤ Real.exp ((z ^ 2).re / 2) := by
  have hq := norm_one_sub_sq_on_ray hz
  have hp : 0 < ‖1 - z‖ := by
    have hpos : 0 < ‖1 - z‖ ^ 2 := by
      rw [hq]
      exact contourRayQuadratic_pos z.re
    nlinarith [norm_nonneg (1 - z)]
  have hg : 0 < ‖genusFactor z‖ := by
    rw [genusFactor, norm_mul, Complex.norm_exp]
    exact mul_pos (Real.exp_pos _) hp
  have hlogq : Real.log (contourRayQuadratic z.re) = 2 * Real.log ‖1 - z‖ := by
    rw [← hq, Real.log_pow]
    norm_num
  have hlog : Real.log ‖genusFactor z‖ =
      z.re + (1 / 2 : ℝ) * Real.log (contourRayQuadratic z.re) := by
    rw [genusFactor, norm_mul, Complex.norm_exp,
      Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp, hlogq]
    ring
  have hreal : (z ^ 2).re / 2 = z.re ^ 2 / 3 := by
    simp only [pow_two, Complex.mul_re]
    nlinarith
  apply (Real.log_le_iff_le_exp (inv_pos.mpr hg)).mp
  rw [Real.log_inv, hlog, hreal]
  have hmin := contourRayLogBound_nonneg z.re
  dsimp [contourRayLogBound] at hmin
  linarith

/-- Assiotis–Li, Lemma 3.5: the inverse canonical-factor bound on the four
rays specified by the original absolute-value equation. -/
theorem inv_norm_genusFactor_le_exp_on_ray {z : ℂ}
    (hz : |z.re| = Real.sqrt 3 * |z.im|) :
    ‖genusFactor z‖⁻¹ ≤ Real.exp ((z ^ 2).re / 2) :=
  inv_norm_genusFactor_le_exp_on_ray_sq (ray_sq_relation hz)

/-- Assiotis–Li (3.3): the upper bound for an individual canonical factor. -/
theorem norm_genusFactor_le_exp (z : ℂ) :
    ‖genusFactor z‖ ≤ Real.exp (‖z‖ ^ 2 / 2) := by
  have hnorm : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have hb : ‖1 - z‖ ^ 2 ≤ Real.exp (-2 * z.re + ‖z‖ ^ 2) := by
    have h := Real.add_one_le_exp (-2 * z.re + ‖z‖ ^ 2)
    rw [hnorm]
    linarith
  have he (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
    simpa using (Real.exp_nat_mul a 2).symm
  have hs : ‖genusFactor z‖ ^ 2 ≤ (Real.exp (‖z‖ ^ 2 / 2)) ^ 2 := by
    calc
      ‖genusFactor z‖ ^ 2 = Real.exp (2 * z.re) * ‖1 - z‖ ^ 2 := by
        rw [genusFactor, norm_mul, mul_pow, Complex.norm_exp, he]
      _ ≤ Real.exp (2 * z.re) * Real.exp (-2 * z.re + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = Real.exp (‖z‖ ^ 2 / 2) ^ 2 := by
        rw [← Real.exp_add, he]
        congr 1
        ring
  nlinarith [norm_nonneg (genusFactor z), Real.exp_pos (‖z‖ ^ 2 / 2)]

/-- The first bound of (3.3) in its displayed sign convention. -/
theorem norm_one_add_mul_exp_neg_le_exp (z : ℂ) :
    ‖(1 + z) * Complex.exp (-z)‖ ≤ Real.exp (‖z‖ ^ 2 / 2) := by
  simpa [genusFactor, mul_comm] using norm_genusFactor_le_exp (-z)

end
end InfiniteDyson
