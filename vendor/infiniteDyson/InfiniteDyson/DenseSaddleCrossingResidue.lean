module

public import InfiniteDyson.DenseSaddleTailLength
public import InfiniteDyson.DenseSaddleZContour

/-! The integrated crossing residue in (5.41)–(5.42). The portion of the
positive boundary to the right of the shifted vertical line runs from
the lower saddle to the upper saddle. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace InfiniteDyson

theorem norm_denseSaddleGraphTangent_le (H' : ℝ → ℝ) {sign : ℝ}
    (hSign : |sign| = 1) (r : ℝ) : ‖denseSaddleGraphTangent H' sign r‖ ≤ 1 + |H' r| := by
  unfold denseSaddleGraphTangent
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, hSign]

/-- The real-abscissa indicator on the oriented two graphs integrates
to the difference of the two crossing points. This is the full reason
for the positive residue sign and the factor `v / (π*t)`. -/
theorem integral_denseSaddleGraphCrossing {H : ℝ → ℝ} {U u R : ℝ}
    (hU : U ≤ u) (huR : u ≤ R) (hCont : ContinuousOn H (Icc U R))
    (hDiff : ∀ r ∈ Ioo U R, DifferentiableAt ℝ H r)
    (hInt : IntervalIntegrable (deriv H) volume U R) (h0 : H R = 0) :
    (∫ r in U..R, if u < r then
        denseSaddleGraphTangent (deriv H) (-1) r - denseSaddleGraphTangent (deriv H) 1 r else 0) =
      (2 : ℂ) * Complex.I * (H u : ℂ) := by
  have hUR : U ≤ R := hU.trans huR
  let f := fun r : ℝ => denseSaddleGraphTangent (deriv H) (-1) r - denseSaddleGraphTangent (deriv H) 1 r
  have hSet : Ioc u R = Ioi u ∩ Ioc U R := by
    ext r
    constructor
    · intro hr
      exact ⟨hr.1, hU.trans_lt hr.1, hr.2⟩
    · exact fun hr => ⟨hr.1, hr.2.2⟩
  have hInd : (fun r => if u < r then f r else 0) = (Ioi u).indicator f := by
    funext r
    by_cases h : u < r
    · rw [ite_eq_left h, indicator_of_mem (show r ∈ Ioi u from h)]
    · rw [ite_eq_right h, indicator_of_notMem (show r ∉ Ioi u from h)]
  have hShift : (∫ r in U..R, if u < r then f r else 0) = ∫ r in u..R, f r := by
    rw [hInd, intervalIntegral.integral_of_le hUR, intervalIntegral.integral_of_le huR,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hSet]
  rw [hShift]
  have hIntSub : IntervalIntegrable (deriv H) volume u R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huR]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hUR).mp hInt).mono_set (Icc_subset_Icc_left hU)
  have hEq : f = fun r => (-2 * Complex.I) * ((deriv H r : ℝ) : ℂ) := by
    funext r
    unfold f denseSaddleGraphTangent
    push_cast
    ring
  rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huR
    (hCont.mono (Icc_subset_Icc_left hU))
    (fun r hr => (hDiff r ⟨hU.trans_lt hr.1, hr.2⟩).hasDerivAt) hIntSub, h0]
  push_cast
  ring

theorem denseSaddleGraphCrossing_normalization {t v : ℝ} (ht : t ≠ 0) :
    ((2 * (Real.pi : ℂ) * Complex.I) * (2 * Complex.I * (v : ℂ))) /
        ((2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (t : ℂ)) = (v / (Real.pi * t) : ℝ) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  push_cast
  field_simp [Complex.I_ne_zero]

end InfiniteDyson
