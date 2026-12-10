module

public import InfiniteDyson.DenseSaddleTailCurve
public import InfiniteDyson.DenseSaddleCurveLength
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Length of the actual positive tail graphs used in Proposition 5.12.
The height stays uniformly positive up to the last source. Beyond that
source it decreases to zero, so this part has bounded total variation. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace InfiniteDyson

theorem denseSaddleHeight_le_sqrt_card (a : ℕ → ℝ) (N : ℕ) {t u : ℝ} (ht : 0 < t) :
    denseSaddleHeight a N t u ≤ Real.sqrt (t * (2 * (N : ℝ))) := by
  by_cases hv : 0 < denseSaddleHeight a N t u
  · let v := denseSaddleHeight a N t u
    have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_two_le_card a N u hv) ht.le
    rw [denseSaddleHeight_spec a N t u hv, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < v ^ 2), one_mul] at h
    exact Real.le_sqrt_of_sq_le h
  · exact (le_of_not_gt hv).trans (Real.sqrt_nonneg _)

theorem denseSaddleRightEdge_le_sqrt_card {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} {t R : ℝ} (ht : 0 < t) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1) :
    R - a N ≤ Real.sqrt (t * (2 * (N : ℝ))) := by
  have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_zero_rightEdge_le ha hR) ht.le
  rw [hEq, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hR)), one_mul] at h
  exact Real.le_sqrt_of_sq_le h

theorem le_denseSaddleHeight_of_near_root {a : ℕ → ℝ} {N j : ℕ} {t u : ℝ}
    (hN : 1 ≤ N) (hj : j ∈ Finset.range N) (ht : 0 < t)
    (hNear : |u - a (j + 1)| < Real.sqrt (t / 2)) :
    Real.sqrt (t / 2) ≤ denseSaddleHeight a N t u := by
  let v := denseSaddleHeight a N t u
  have hv : 0 < v := (denseSaddleHeight_pos_iff_positiveDomain a hN ht u).mpr
    (mem_denseSaddlePositiveDomain_of_near_root hj ht
      (hNear.trans_le (Real.sqrt_le_sqrt (by linarith))))
  have hSq := pow_lt_pow_left₀ hNear (abs_nonneg _) two_ne_zero
  rw [sq_abs, Real.sq_sqrt (by positivity)] at hSq
  have h := mul_le_mul_of_nonneg_left (denseSaddleResolvent_two_ge_root (a := a) hj u v) ht.le
  rw [denseSaddleHeight_spec a N t u hv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity : 0 < (u - a (j + 1)) ^ 2 + v ^ 2), one_mul] at h
  exact (Real.sqrt_le_iff.mpr ⟨hv.le, by linarith only [hSq, h]⟩)

/-- Near the sources the slope has the uniform bound from the finite
resolvent, and immediately to their right its absolute integral is the
single endpoint height. -/
theorem integrable_denseSaddleHeight_deriv_positiveTail {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    {t U R : ℝ} (ht : 0 < t) (hUm : a m ≤ U) (hUN : U ≤ a N) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1)
    (hTail : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R)
    (hGap : ∀ n ≥ m, a (n + 1) - a n < 2 * Real.sqrt (t / 2)) :
    let H := denseSaddleHeight a N t
    let S := Real.sqrt (t * (2 * (N : ℝ)))
    IntervalIntegrable (fun u => |deriv H u|) volume U R ∧
      (∫ u in U..R, (1 + |deriv H u|)) ≤ R - U +
        (a N - U) * (S / Real.sqrt (t / 2)) + S := by
  dsimp only
  let H := denseSaddleHeight a N t
  let S := Real.sqrt (t * (2 * (N : ℝ)))
  let C := S / Real.sqrt (t / 2)
  have hN1 : 1 ≤ N := by omega
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hCs : 0 ≤ C := div_nonneg hS (Real.sqrt_nonneg _)
  have h0 := denseSaddleHeight_rightEdge_eq_zero ha hN1 ht hR hEq
  have hCont := continuousOn_denseSaddleHeight_tail ha hN1 ht hR hEq hTail
  have hPos (u : ℝ) (hu : U ≤ u) (hr : u < R) : 0 < H u := by
    have hmem : u ∈ Ico U R := ⟨hu, hr⟩
    rw [← hTail] at hmem
    exact (denseSaddleHeight_pos_iff_positiveDomain a hN1 ht u).mpr hmem.1
  have hNear (u : ℝ) (hu : u ∈ Icc U (a N)) : |deriv H u| ≤ C := by
    obtain ⟨j, hj, hNear⟩ := exists_near_finite_root_of_small_gaps hm hN hGap ⟨hUm.trans hu.1, hu.2⟩
    have hLower := le_denseSaddleHeight_of_near_root hN1 hj ht hNear
    exact (denseSaddleHeight_deriv_le_card a hN1 ht (hPos u hu.1 (hu.2.trans_lt hR))).trans
      (div_le_div_of_nonneg_left hS (by positivity) hLower)
  have hIntLeft : IntervalIntegrable (fun u => |deriv H u|) volume U (a N) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hUN]
    have hMeas : Measurable (fun u => |deriv H u|) := continuous_abs.measurable.comp (measurable_deriv H)
    apply Integrable.of_bound hMeas.aestronglyMeasurable C
    exact (ae_restrict_mem measurableSet_Icc).mono (fun u hu => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hNear u hu)
  have hAbsLeft : (∫ u in U..a N, |deriv H u|) ≤ (a N - U) * C := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hUN hIntLeft (intervalIntegrable_const (c := C)) hNear
  have hRightDiff (u : ℝ) (hu : u ∈ Ioo (a N) R) : HasDerivAt (-H) (-deriv H u) u :=
    ((differentiableAt_denseSaddleHeight a hN1 ht (hPos u (hUN.trans hu.1.le) hu.2)).hasDerivAt).neg
  have hRightNonneg (u : ℝ) (hu : u ∈ Ioo (a N) R) : 0 ≤ -deriv H u := by
    refine neg_nonneg.mpr (denseSaddleHeight_deriv_nonpos_of_nodes a hN1 ht
      (hPos u (hUN.trans hu.1.le) hu.2) ?_)
    intro p hp
    rcases p with ⟨j, b⟩
    have hj : j < N := Finset.mem_range.mp ((Finset.mem_product.mp hp).1)
    have haJ := ha.1 (j + 1) (by omega)
    have haLe := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1) hN1 (by omega : j + 1 ≤ N)
    cases b <;> simp only [finiteDenseSaddlePairNodes, Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [hu.1, haJ, haLe]
  have hContRight : ContinuousOn (-H) (Icc (a N) R) :=
    hCont.neg.mono (Icc_subset_Icc_left hUN)
  have hIntRightSigned : IntervalIntegrable (fun u => -deriv H u) volume (a N) R := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · rwa [uIcc_of_le hR.le]
    · simpa only [min_eq_left hR.le, max_eq_right hR.le] using hRightDiff
    · simpa only [min_eq_left hR.le, max_eq_right hR.le] using hRightNonneg
  have hAbsEq : (fun u => |deriv H u|) =ᵐ[volume.restrict (uIoc (a N) R)] (fun u => -deriv H u) := by
    rw [uIoc_of_le hR.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun u hu => abs_of_nonpos (neg_nonneg.mp (hRightNonneg u hu)))
  have hIntRight : IntervalIntegrable (fun u => |deriv H u|) volume (a N) R :=
    hIntRightSigned.congr_ae hAbsEq.symm
  have hAbsRight : (∫ u in a N..R, |deriv H u|) = H (a N) := by
    rw [intervalIntegral.integral_congr_ae_restrict hAbsEq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hContRight hRightDiff hIntRightSigned]
    simp only [Pi.neg_apply, H, h0, neg_zero, zero_sub, neg_neg]
  have hInt := hIntLeft.trans hIntRight
  refine ⟨hInt, ?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const hInt,
    intervalIntegral.integral_add_adjacent_intervals hIntLeft hIntRight |>.symm,
    hAbsRight, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hRightBound : H (a N) ≤ S := denseSaddleHeight_le_sqrt_card a N ht
  linarith only [hAbsLeft, hRightBound]

end InfiniteDyson
