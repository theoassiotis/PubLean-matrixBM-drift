module

public import InfiniteDyson.DenseWegnerGaussianQuadratic

/-! APSSS Claim 6.1: an actual noncentral rank-one weak-L1 estimate.
The cone event includes all singular denominators and hence also
controls the totalized quotient event away from its null zero set. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace InfiniteDyson

/-- Algebraic localization of the rank-one ratio to two short intervals. -/
theorem denseGaussianQuadratic_rankOne_localization {x a t : ℝ} (ht : 0 < t)
    (h : t*|x^2-a| ≤ |x|) :
    abs (|x| - Real.sqrt (max a 0)) ≤ 1/t := by
  let r := Real.sqrt (max a 0)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r^2 = max a 0 := Real.sq_sqrt (le_max_right _ _)
  have hDiff : |x^2-max a 0| ≤ |x^2-a| := by
    by_cases ha : a ≤ 0
    · rw [max_eq_right ha, sub_zero, abs_of_nonneg (sq_nonneg x)]
      exact (by linarith : x^2 ≤ x^2-a).trans (le_abs_self _)
    · rw [max_eq_left (le_of_not_ge ha)]
  have hFactor : abs (|x| - r) * |x| ≤ |x^2-a| := by
    calc
      _ ≤ abs (|x| - r) * (|x|+r) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |x^2-r^2| := by
        rw [← abs_of_nonneg (show 0 ≤ |x|+r by positivity), ← abs_mul]
        congr 1
        nlinarith [sq_abs x]
      _ ≤ _ := by rw [hrSq]; exact hDiff
  by_cases hx : x = 0
  · subst x
    have ha : a = 0 := by
      have hh : |a| ≤ 0 := by
        have := (mul_le_mul_iff_right₀ ht).mp (by simpa using h : t*|a| ≤ t*0)
        exact this
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    simpa [ha, r] using (one_div_pos.mpr ht).le
  · have hxp : 0 < |x| := abs_pos.mpr hx
    have hM : (abs (|x| - r)*t)*|x| ≤ 1*|x| := by
      calc
        _ = t*(abs (|x| - r)*|x|) := by ring
        _ ≤ t*|x^2-a| := mul_le_mul_of_nonneg_left hFactor ht.le
        _ ≤ _ := by simpa using h
    exact (le_div_iff₀ ht).mpr ((mul_le_mul_iff_left₀ hxp).mp hM)

/-- A Gaussian measure is dominated by its maximum density, retaining
the exact standard-normal normalization. -/
theorem denseGaussian_measure_le_density_volume (A : Set ℝ) :
    gaussianReal 0 1 A ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * volume A := by
  rw [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- APSSS Claim 6.1 with the exact universal coefficient `4/sqrt(2π)`.
All shifts `a,b` are arbitrary, and the estimate holds for every `t>0`. -/
theorem denseGaussianQuadratic_rankOne_cone_measure_le (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 1 {g : ℝ | t*|(g+b)^2-a| ≤ |g+b|} ≤
      ENNReal.ofReal ((4 / Real.sqrt (2*Real.pi))/t) := by
  let r := Real.sqrt (max a 0)
  let A := Icc (-r-b-1/t) (-r-b+1/t)
  let B := Icc (r-b-1/t) (r-b+1/t)
  have hSub : {g : ℝ | t*|(g+b)^2-a| ≤ |g+b|} ⊆ A ∪ B := by
    intro g hg
    have hh := abs_le.mp (denseGaussianQuadratic_rankOne_localization ht hg)
    by_cases hx : 0 ≤ g+b
    · right
      change r-b-1/t ≤ g ∧ g ≤ r-b+1/t
      rw [abs_of_nonneg hx] at hh
      exact ⟨by dsimp only [r]; linarith [hh.1], by dsimp only [r]; linarith [hh.2]⟩
    · left
      change -r-b-1/t ≤ g ∧ g ≤ -r-b+1/t
      rw [abs_of_neg (lt_of_not_ge hx)] at hh
      exact ⟨by dsimp only [r]; linarith [hh.2], by dsimp only [r]; linarith [hh.1]⟩
  calc
    _ ≤ gaussianReal 0 1 (A ∪ B) := measure_mono hSub
    _ ≤ gaussianReal 0 1 A + gaussianReal 0 1 B := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * volume A +
        ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * volume B :=
      add_le_add (denseGaussian_measure_le_density_volume A) (denseGaussian_measure_le_density_volume B)
    _ = _ := by
      rw [show volume A = ENNReal.ofReal (2/t) by dsimp only [A]; rw [Real.volume_Icc]; congr 1; ring,
        show volume B = ENNReal.ofReal (2/t) by dsimp only [B]; rw [Real.volume_Icc]; congr 1; ring,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Uniform scaled rank-one bound, the scalar input to APSSS (6.9). -/
theorem denseGaussianQuadratic_rankOne_scaled_measure_le (E a b : ℝ) (hE : E ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 1 {g : ℝ | t*|E*(g+b)^2-a| ≤ |E| * |g+b|} ≤
      ENNReal.ofReal ((4 / Real.sqrt (2*Real.pi))/t) := by
  have hEq (g : ℝ) : E*(g+b)^2-a = E*((g+b)^2-a/E) := by field_simp
  apply (measure_mono (show {g : ℝ | t*|E*(g+b)^2-a| ≤ |E| * |g+b|} ⊆
      {g : ℝ | t*|(g+b)^2-a/E| ≤ |g+b|} from ?_)).trans
    (denseGaussianQuadratic_rankOne_cone_measure_le (a/E) b ht)
  intro g hg
  change t*|(g+b)^2-a/E| ≤ |g+b|
  change t*|E*(g+b)^2-a| ≤ |E| * |g+b| at hg
  rw [hEq g, abs_mul] at hg
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hE)).mp
  convert hg using 1 <;> ring

end InfiniteDyson
