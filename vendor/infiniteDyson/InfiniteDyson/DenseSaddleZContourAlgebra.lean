module

public import InfiniteDyson.DenseSaddleZContourOutside

/-! Integrability and finite linearity of the literal saddle graph and
its closing chord, for the finite rational partial-fraction argument. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Interval BigOperators
namespace InfiniteDyson

/-- Absolute integrability on the two graphs and on the left chord. -/
def DenseSaddleZContourIntegrable (f : ℂ → ℂ) (H H' : ℝ → ℝ) (U R : ℝ) : Prop :=
  (∀ sign ∈ ({-1, 1} : Finset ℝ), IntervalIntegrable
    (fun u => denseSaddleGraphTangent H' sign u * f (denseSaddleGraphPoint H sign u)) volume U R) ∧
  IntervalIntegrable (fun r => (denseSaddleGraphPoint H (-1) U - denseSaddleGraphPoint H 1 U) *
    f (finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r)) volume 0 1

theorem denseSaddleZContourIntegral_congr {f g : ℂ → ℂ} {H H' : ℝ → ℝ} {U R : ℝ}
    (hUR : U ≤ R)
    (hGraph : ∀ sign ∈ ({-1, 1} : Finset ℝ), ∀ u ∈ Icc U R,
      f (denseSaddleGraphPoint H sign u) = g (denseSaddleGraphPoint H sign u))
    (hChord : ∀ r ∈ Icc (0 : ℝ) 1,
      f (finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r) =
      g (finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r)) :
    denseSaddleZContourIntegral f H H' U R = denseSaddleZContourIntegral g H H' U R := by
  have hCurve (sign : ℝ) (hsign : sign ∈ ({-1, 1} : Finset ℝ)) :
      denseSaddleCurveIntegral f (denseSaddleGraphPoint H sign) (denseSaddleGraphTangent H' sign) U R =
      denseSaddleCurveIntegral g (denseSaddleGraphPoint H sign) (denseSaddleGraphTangent H' sign) U R := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [hGraph sign hsign u (by simpa only [uIcc_of_le hUR] using hu)]
  have hSegment : finiteContourSegmentIntegral f (denseSaddleGraphPoint H 1 U)
      (denseSaddleGraphPoint H (-1) U) = finiteContourSegmentIntegral g
      (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [hChord r (by simpa only [uIcc_of_le zero_le_one] using hr)]
  unfold denseSaddleZContourIntegral
  rw [hCurve 1 (by simp), hCurve (-1) (by simp), hSegment]

/-- Integrability of a Cauchy transform when its pole misses all three
pieces of the finite contour. -/
theorem denseSaddleZContourIntegrable_cauchy {F : ℂ → ℂ} (hF : Continuous F)
    {H H' : ℝ → ℝ} {U R : ℝ} {ζ : ℂ} (hUR : U ≤ R)
    (hH : ContinuousOn H (Icc U R)) (hiH : IntervalIntegrable H' volume U R)
    (hGraph : ∀ sign ∈ ({-1, 1} : Finset ℝ), ∀ u ∈ Icc U R,
      denseSaddleGraphPoint H sign u ≠ ζ)
    (hChord : ∀ r ∈ Icc (0 : ℝ) 1,
      finiteContourSegment (denseSaddleGraphPoint H 1 U) (denseSaddleGraphPoint H (-1) U) r ≠ ζ) :
    DenseSaddleZContourIntegrable (fun z => F z / (z - ζ)) H H' U R := by
  constructor
  · intro sign hsign
    apply intervalIntegrable_denseSaddle_cauchy hF
      (by simpa only [uIcc_of_le hUR] using continuousOn_denseSaddleGraphPoint hH sign)
      (intervalIntegrable_denseSaddleGraphTangent hiH sign)
    intro u hu
    exact hGraph sign hsign u (by simpa only [uIcc_of_le hUR] using hu)
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul
    apply (hF.comp (by unfold finiteContourSegment; fun_prop)).continuousOn.div
      (by unfold finiteContourSegment; fun_prop)
    exact fun r hr => sub_ne_zero.mpr (hChord r hr)

/-- Finite sums and subtraction commute with the three oriented integrals. -/
theorem denseSaddleZContourIntegral_sum_sub {ι : Type*} [Fintype ι]
    {f : ι → ℂ → ℂ} {g : ℂ → ℂ} {H H' : ℝ → ℝ} {U R : ℝ}
    (hf : ∀ i, DenseSaddleZContourIntegrable (f i) H H' U R)
    (hg : DenseSaddleZContourIntegrable g H H' U R) :
    denseSaddleZContourIntegral (fun z => (∑ i, f i z) - g z) H H' U R =
      (∑ i, denseSaddleZContourIntegral (f i) H H' U R) -
        denseSaddleZContourIntegral g H H' U R := by
  have hlin {A B : ℝ} {α : ι → ℝ → ℂ} {β : ℝ → ℂ}
      (hα : ∀ i, IntervalIntegrable (α i) volume A B) (hβ : IntervalIntegrable β volume A B) :
      (∫ u in A..B, (∑ i, α i u) - β u) = (∑ i, ∫ u in A..B, α i u) - ∫ u in A..B, β u := by
    have hs : IntervalIntegrable (fun u => ∑ i, α i u) volume A B := by
      convert IntervalIntegrable.sum Finset.univ (fun i _ => hα i) using 1
      ext u
      exact (Finset.sum_apply u Finset.univ α).symm
    rw [intervalIntegral.integral_sub hs hβ]
    exact congrArg (fun z : ℂ => z - ∫ u in A..B, β u)
      (intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hα i))
  unfold denseSaddleZContourIntegral denseSaddleCurveIntegral finiteContourSegmentIntegral
  simp only [mul_sub, Finset.mul_sum]
  rw [hlin (fun i => (hf i).1 1 (by simp)) (hg.1 1 (by simp)),
    hlin (fun i => (hf i).2) hg.2,
    hlin (fun i => (hf i).1 (-1) (by simp)) (hg.1 (-1) (by simp))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end InfiniteDyson
