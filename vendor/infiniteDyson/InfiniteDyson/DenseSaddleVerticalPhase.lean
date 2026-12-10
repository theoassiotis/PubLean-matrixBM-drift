module

public import InfiniteDyson.DenseSaddleTruncations
public import InfiniteDyson.DenseSaddleCurve
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Finite vertical phase estimates in Assiotis–Li,
arXiv:2609.26386v1, §5.5, Lemma 5.10. Quantitative constants below are
uniform in the finite root set. Statements about the real logarithm
are restricted to genuinely nonzero polynomial values. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InfiniteDyson

/-- The nonnegative defect in the tangent-line bound for the logarithm. -/
def denseLogDefect (q : ℝ) : ℝ := q - 1 - Real.log q

theorem denseLogDefect_nonneg {q : ℝ} (hq : 0 < q) : 0 ≤ denseLogDefect q := by
  have hh := Real.log_le_sub_one_of_pos hq
  unfold denseLogDefect
  linarith

/-- A quantitative logarithmic tangent-line estimate, valid globally. -/
theorem denseLogDefect_quadratic {q : ℝ} (hq : 0 < q) :
    (q - 1) ^ 2 ≤ 2 * (q + 1) * denseLogDefect q := by
  let y := Real.sqrt q
  have hy : 0 < y := Real.sqrt_pos.mpr hq
  have hy2 : y ^ 2 = q := Real.sq_sqrt hq.le
  have hlog : Real.log q ≤ 2 * (y - 1) := by
    have hh := Real.log_le_sub_one_of_pos hy
    rw [show Real.log y = Real.log q / 2 by exact Real.log_sqrt hq.le] at hh
    linarith
  have hdef : (y - 1) ^ 2 ≤ denseLogDefect q := by
    unfold denseLogDefect
    nlinarith [hlog, hy2]
  have hpoly : (q - 1) ^ 2 ≤ 2 * (q + 1) * (y - 1) ^ 2 := by
    rw [← hy2]
    nlinarith [sq_nonneg ((y - 1) ^ 2)]
  exact hpoly.trans (mul_le_mul_of_nonneg_left hdef (by positivity))

/-- One finite root within distance `v` of the vertical line supplies a
uniform quadratic phase defect, for every nonnegative vertical height. -/
theorem denseLogDefect_near_root {d s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hd : d ^ 2 ≤ v ^ 2) (hD : 0 < d ^ 2 + s ^ 2) :
    (s - v) ^ 2 / (12 * v ^ 2) ≤
      denseLogDefect ((d ^ 2 + s ^ 2) / (d ^ 2 + v ^ 2)) := by
  let D := d ^ 2 + s ^ 2
  let E := d ^ 2 + v ^ 2
  let B := denseLogDefect (D / E)
  have hE : 0 < E := by dsimp [E]; positivity
  have hq : 0 < D / E := div_pos hD hE
  have hB : 0 ≤ B := denseLogDefect_nonneg hq
  have hscalar := denseLogDefect_quadratic hq
  have hscaled : (D - E) ^ 2 ≤ 2 * E * (D + E) * B := by
    have hh := mul_le_mul_of_nonneg_right hscalar (sq_nonneg E)
    convert hh using 1 <;> field_simp <;> ring
  have hEbound : E ≤ 2 * v ^ 2 := by dsimp [E]; linarith
  have hSum : D + E ≤ 3 * (s + v) ^ 2 := by
    dsimp [D, E]
    nlinarith [mul_nonneg hs hv.le, sq_nonneg s]
  have hupper : 2 * E * (D + E) * B ≤
      12 * v ^ 2 * (s + v) ^ 2 * B := by
    have hh := mul_le_mul hEbound hSum (by dsimp [D, E]; positivity) (by positivity : 0 ≤ 2 * v ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right hh hB]
  have hprod : (s - v) ^ 2 * (s + v) ^ 2 ≤
      (12 * v ^ 2 * B) * (s + v) ^ 2 := by
    have he : (D - E) ^ 2 = (s - v) ^ 2 * (s + v) ^ 2 := by dsimp [D, E]; ring
    nlinarith [hscaled, hupper, he]
  have hcancel := (mul_le_mul_iff_left₀ (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs hv))).mp hprod
  exact (div_le_iff₀ (by positivity : 0 < 12 * v ^ 2)).mpr (by nlinarith [hcancel])

variable {ι : Type*}

/-- The real vertical phase for a finite indexed root family, up to a
constant independent of the vertical height. Its genuine domain is
where every squared root-distance is positive. -/
def finiteDenseVerticalLogPhase (S : Finset ι) (a : ι → ℝ) (t u x s : ℝ) : ℝ :=
  ((u - x) ^ 2 - s ^ 2) / (2 * t) +
    ∑ j ∈ S, Real.log (finiteDenseSaddleDenom a u s j) / 2

theorem finiteDenseVerticalLogPhase_even (S : Finset ι) (a : ι → ℝ) (t u x s : ℝ) :
    finiteDenseVerticalLogPhase S a t u x (-s) = finiteDenseVerticalLogPhase S a t u x s := by
  simp [finiteDenseVerticalLogPhase, finiteDenseSaddleDenom]

/-- Exact derivative (5.24), at every genuinely defined phase point. -/
theorem hasDerivAt_finiteDenseVerticalLogPhase
    (S : Finset ι) (a : ι → ℝ) (t u x s : ℝ)
    (hD : ∀ j ∈ S, 0 < finiteDenseSaddleDenom a u s j) :
    HasDerivAt (finiteDenseVerticalLogPhase S a t u x)
      (s * (finiteDenseSaddleSum S a u s - 1 / t)) s := by
  have hquad : HasDerivAt (fun r : ℝ => ((u - x) ^ 2 - r ^ 2) / (2 * t)) (-s / t) s := by
    convert (((hasDerivAt_id s).pow 2).const_sub ((u - x) ^ 2)).div_const (2 * t) using 1 <;> simp <;> ring
  have hterm (j : ι) (hj : j ∈ S) :
      HasDerivAt (fun r : ℝ => Real.log (finiteDenseSaddleDenom a u r j) / 2)
        (s * (finiteDenseSaddleDenom a u s j)⁻¹) s := by
    have hd : HasDerivAt (fun r : ℝ => finiteDenseSaddleDenom a u r j) (2 * s) s := by
      convert ((hasDerivAt_id s).pow 2).const_add ((u - a j) ^ 2) using 1 <;> simp [finiteDenseSaddleDenom]
    convert (hd.log (hD j hj).ne').div_const 2 using 1
    simp only [div_eq_mul_inv]
    ring
  have hsum := HasDerivAt.sum (u := S) hterm
  have hh := hquad.add hsum
  convert hh using 1
  · funext r
    simp [finiteDenseVerticalLogPhase]
  · simp only [finiteDenseSaddleSum, mul_sub, Finset.mul_sum]
    ring

/-- The saddle equation converts the complete phase difference into a
sum of nonnegative logarithmic defects. -/
theorem finiteDenseVerticalLogPhase_gap_eq_defect_sum
    (S : Finset ι) (a : ι → ℝ) (t u x : ℝ) {v s : ℝ} (hv : 0 < v)
    (hs : ∀ j ∈ S, 0 < finiteDenseSaddleDenom a u s j)
    (hcritical : finiteDenseSaddleSum S a u v = 1 / t) :
    finiteDenseVerticalLogPhase S a t u x v - finiteDenseVerticalLogPhase S a t u x s =
      (∑ j ∈ S, denseLogDefect
        (finiteDenseSaddleDenom a u s j / finiteDenseSaddleDenom a u v j)) / 2 := by
  have hterm (j : ι) (hj : j ∈ S) :
      denseLogDefect (finiteDenseSaddleDenom a u s j / finiteDenseSaddleDenom a u v j) =
        (s ^ 2 - v ^ 2) * (finiteDenseSaddleDenom a u v j)⁻¹ +
          Real.log (finiteDenseSaddleDenom a u v j) - Real.log (finiteDenseSaddleDenom a u s j) := by
    have hvD := finiteDenseSaddleDenom_pos a u hv j
    unfold denseLogDefect
    rw [Real.log_div (hs j hj).ne' hvD.ne']
    unfold finiteDenseSaddleDenom
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [finiteDenseSaddleSum] at hcritical
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcritical]
  unfold finiteDenseVerticalLogPhase
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- The finite vertical phase has a quantitative global gap as soon as
there are `c*v²` actual roots within distance `v`. This proves (5.25)
directly, with constant `c/24`, on every genuine logarithm point. -/
theorem finiteDenseVerticalLogPhase_quadratic_gap
    [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (t u x : ℝ) {v c s : ℝ}
    (hv : 0 < v) (_hc : 0 ≤ c)
    (hcritical : finiteDenseSaddleSum S a u v = 1 / t)
    (hcount : c * v ^ 2 ≤ ((S.filter (fun j => |u - a j| ≤ v)).card : ℝ))
    (hs : ∀ j ∈ S, 0 < finiteDenseSaddleDenom a u s j) :
    (c / 24) * (|s| - v) ^ 2 ≤
      finiteDenseVerticalLogPhase S a t u x v - finiteDenseVerticalLogPhase S a t u x s := by
  let E := S.filter (fun j => |u - a j| ≤ v)
  let B := fun j => denseLogDefect
    (finiteDenseSaddleDenom a u s j / finiteDenseSaddleDenom a u v j)
  have hnonneg (j : ι) (hj : j ∈ S) : 0 ≤ B j :=
    denseLogDefect_nonneg (div_pos (hs j hj) (finiteDenseSaddleDenom_pos a u hv j))
  have hnear (j : ι) (hj : j ∈ E) : (|s| - v) ^ 2 / (12 * v ^ 2) ≤ B j := by
    have hjS := (Finset.mem_filter.mp hj).1
    have hjv := (Finset.mem_filter.mp hj).2
    have hd : (u - a j) ^ 2 ≤ v ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hjv 2
    have hsD : 0 < (u - a j) ^ 2 + |s| ^ 2 := by simpa [finiteDenseSaddleDenom] using hs j hjS
    simpa only [B, finiteDenseSaddleDenom, sq_abs] using
      denseLogDefect_near_root (abs_nonneg s) hv hd hsD
  have hsum : (E.card : ℝ) * ((|s| - v) ^ 2 / (12 * v ^ 2)) ≤ ∑ j ∈ S, B j := by
    calc
      _ = ∑ _j ∈ E, (|s| - v) ^ 2 / (12 * v ^ 2) := by simp
      _ ≤ ∑ j ∈ E, B j := Finset.sum_le_sum hnear
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hnonneg j hj)
  rw [finiteDenseVerticalLogPhase_gap_eq_defect_sum S a t u x hv hs hcritical]
  change (c / 24) * (|s| - v) ^ 2 ≤ (∑ j ∈ S, B j) / 2
  have hmul := mul_le_mul_of_nonneg_right hcount
    (by positivity : 0 ≤ (|s| - v) ^ 2 / (12 * v ^ 2))
  have heq : c * v ^ 2 * ((|s| - v) ^ 2 / (12 * v ^ 2)) = (c / 12) * (|s| - v) ^ 2 := by
    field_simp
  rw [heq] at hmul
  nlinarith [hmul, hsum]

/-- Beyond twice the saddle height, the finite resolvent has lost a
uniform amount. This is the quantitative step before (5.28). -/
theorem finiteDenseSaddleSum_tail_separation
    [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (u : ℝ) {v c s : ℝ}
    (hv : 0 < v) (hs : 2 * v ≤ s)
    (hcount : c * v ^ 2 ≤ ((S.filter (fun j => |u - a j| ≤ v)).card : ℝ)) :
    c / 4 ≤ finiteDenseSaddleSum S a u v - finiteDenseSaddleSum S a u s := by
  let E := S.filter (fun j => |u - a j| ≤ v)
  let B := fun j => (finiteDenseSaddleDenom a u v j)⁻¹ -
    (finiteDenseSaddleDenom a u s j)⁻¹
  have hsp : 0 < s := by linarith
  have hnonneg (j : ι) : 0 ≤ B j := by
    apply sub_nonneg.mpr
    apply (inv_le_inv₀ (finiteDenseSaddleDenom_pos a u hsp j)
      (finiteDenseSaddleDenom_pos a u hv j)).mpr
    unfold finiteDenseSaddleDenom
    nlinarith
  have hnear (j : ι) (hj : j ∈ E) : (4 * v ^ 2)⁻¹ ≤ B j := by
    have hdist := (Finset.mem_filter.mp hj).2
    have hd : (u - a j) ^ 2 ≤ v ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist 2
    have hvTerm : (2 * v ^ 2)⁻¹ ≤ (finiteDenseSaddleDenom a u v j)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (finiteDenseSaddleDenom_pos a u hv j)).mpr
      unfold finiteDenseSaddleDenom
      linarith
    have hsTerm : (finiteDenseSaddleDenom a u s j)⁻¹ ≤ (4 * v ^ 2)⁻¹ := by
      apply (inv_le_inv₀ (finiteDenseSaddleDenom_pos a u hsp j) (by positivity)).mpr
      unfold finiteDenseSaddleDenom
      nlinarith [sq_nonneg (u - a j)]
    have he : (2 * v ^ 2)⁻¹ - (4 * v ^ 2)⁻¹ = (4 * v ^ 2)⁻¹ := by field_simp; ring
    dsimp only [B]
    linarith
  have hsum : (E.card : ℝ) * (4 * v ^ 2)⁻¹ ≤ ∑ j ∈ S, B j := by
    calc
      _ = ∑ _j ∈ E, (4 * v ^ 2)⁻¹ := by simp
      _ ≤ ∑ j ∈ E, B j := Finset.sum_le_sum hnear
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => hnonneg j)
  have hmul := mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (4 * v ^ 2)⁻¹)
  have he : c * v ^ 2 * (4 * v ^ 2)⁻¹ = c / 4 := by field_simp
  rw [he] at hmul
  simpa only [B, finiteDenseSaddleSum, Finset.sum_sub_distrib] using hmul.trans hsum

/-- Equation (5.28) with an explicit constant, obtained by integrating
the exact derivative beyond twice the saddle height. -/
theorem finiteDenseVerticalLogPhase_tail_gap
    [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (t u x : ℝ) {v c s : ℝ}
    (hv : 0 < v) (hs : 2 * v ≤ s)
    (hcritical : finiteDenseSaddleSum S a u v = 1 / t)
    (hcount : c * v ^ 2 ≤ ((S.filter (fun j => |u - a j| ≤ v)).card : ℝ)) :
    finiteDenseVerticalLogPhase S a t u x s - finiteDenseVerticalLogPhase S a t u x (2 * v) ≤
      -(c / 8) * (s ^ 2 - 4 * v ^ 2) := by
  let F := fun r => finiteDenseVerticalLogPhase S a t u x r + (c / 8) * r ^ 2
  have hd (r : ℝ) (hr : 2 * v ≤ r) : HasDerivAt F
      (r * (finiteDenseSaddleSum S a u r - 1 / t) + (c / 4) * r) r := by
    have hrp : 0 < r := by linarith
    convert (hasDerivAt_finiteDenseVerticalLogPhase S a t u x r
      (fun j _ => finiteDenseSaddleDenom_pos a u hrp j)).add
      (((hasDerivAt_id r).pow 2).const_mul (c / 8)) using 1
    · rfl
    · simp
      ring
  have hanti : AntitoneOn F (Ici (2 * v)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro r hr
      exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr
      have hr' : 2 * v ≤ r := interior_subset hr
      exact (hd r hr').differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : 2 * v ≤ r := interior_subset hr
      rw [(hd r hr').deriv]
      have hh := finiteDenseSaddleSum_tail_separation S a u hv hr' hcount
      rw [hcritical] at hh
      have hrp : 0 ≤ r := by linarith
      have hm := mul_le_mul_of_nonneg_left hh hrp
      nlinarith
  have hh := hanti (show 2 * v ∈ Ici (2 * v) from le_rfl) hs hs
  dsimp only [F] at hh
  nlinarith

end InfiniteDyson
