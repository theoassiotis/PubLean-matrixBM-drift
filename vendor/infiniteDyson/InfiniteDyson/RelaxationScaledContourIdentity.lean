module

public import InfiniteDyson.RelaxationScaledContourDeformation
public import InfiniteDyson.RelaxationScaledContourResidue
public import InfiniteDyson.RelaxationSaddleJoinBounds
public import InfiniteDyson.RelaxationSaddleRemainderLimit

/-! Exact saddle deformation of the existing long-time contour kernel,
Assiotis–Li, arXiv:2609.26386v1, Propositions 7.11 and 7.15. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- On every fixed space-time box, the actual source contour equals
the positive crossed residue plus the exact horizontal-saddle remainder.
There is no contour deformation or integrability premise. -/
theorem PowerCounting.eventually_longTimeContour_eq_crossedResidue_add_remainder
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, ∀ s X t Y : ℝ,
      |s| ≤ R → |X| ≤ R → |t| ≤ R → |Y| ≤ R →
      longTimeContour v a T s X t Y =
        relaxationCrossedResidue a ε T s X t Y + relaxationSaddleRemainder a ε T s X t Y := by
  filter_upwards [h.eventually_relaxationLength_bounds,
    h.eventually_exactSaddle_spec ε (h.saddlePointwiseLimit ε),
    h.eventually_relaxationTime_ge_half R,
    h.eventually_integrable_relaxationHorizontalSaddleIntegrand ε hR,
    h.eventually_analyticContourJoins_tendsto_zero ε hv hξ] with T hT hw htime hPhase hJoin
  intro s X t Y hs hX ht hY
  have hsT : 0 < relaxationTime a T s := (half_pos hT.1).trans_le (htime s hs)
  have htT : 0 < relaxationTime a T t := (half_pos hT.1).trans_le (htime t ht)
  have hL : 0 < relaxationLength a T := (h.1.1 _ hT.2.1).trans_le hT.2.2.1
  have hPhys := contourIntegral_difference_deformation_of_joins v
    (relaxationTime a T s) (sigma a T * X) (relaxationTime a T t) (sigma a T * Y)
    (H := relaxationLength a T * relaxationExactSaddle a ε T) (mul_pos hL hw.1)
    (by
      intro sign hsign
      have hsign' : |sign| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsign
        rcases hsign with rfl | rfl <;> norm_num
      exact hv.integrable_contourIntegrand hsT htT hsign' _ _)
    (by
      intro sign hsign
      have hsign' : |sign| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsign
        rcases hsign with rfl | rfl <;> norm_num
      have hH : sign * relaxationExactSaddle a ε T ≠ 0 := by
        apply mul_ne_zero _ hw.1.ne'
        intro hz
        rw [hz, abs_zero] at hsign'
        norm_num at hsign'
      have hscaled := h.integrable_horizontalContourCore_of_scaled ε hv hξ hT.1 hT.2.1 hsT htT
        hH X Y (hPhase s X t Y (sign * relaxationExactSaddle a ε T) hs hX ht hY (by
          rw [abs_mul, hsign', one_mul, abs_of_pos hw.1]))
      have heq : relaxationLength a T * (sign * relaxationExactSaddle a ε T) =
          sign * (relaxationLength a T * relaxationExactSaddle a ε T) := by ring
      simpa only [heq] using hscaled)
    (by
      intro sign hsign
      have hsign' : |sign| = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsign
        rcases hsign with rfl | rfl <;> norm_num
      exact hJoin s X t Y hsT htT sign hsign')
  have hHor := h.scaled_horizontal_difference_eq_remainder ε hv hξ hT.1 hT.2.1 hsT htT hw.1.ne' X Y
  have hResid := scaled_physicalCrossedResidue_eq a ε hT.1 hT.2.1 hsT htT X Y
  have hM : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
    · exact Complex.I_ne_zero
  dsimp only [longTimeContour]
  rw [hPhys]
  calc
    _ = (sigma a T : ℂ) *
      (horizontalContourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) (-(relaxationLength a T * relaxationExactSaddle a ε T)) -
      horizontalContourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) (relaxationLength a T * relaxationExactSaddle a ε T)) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) +
      (sigma a T : ℂ) * physicalCrossedResidue
        (relaxationLength a T * relaxationExactSaddle a ε T)
        (relaxationTime a T s) (sigma a T * X) (relaxationTime a T t) (sigma a T * Y) := by
        field_simp
    _ = _ := by rw [hHor, hResid]; ring

end InfiniteDyson
