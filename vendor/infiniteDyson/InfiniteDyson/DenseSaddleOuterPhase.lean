module

public import InfiniteDyson.DenseSaddleTailCurve
public import InfiniteDyson.DenseSaddleCurveBoundaryMonotone
public import InfiniteDyson.DenseSaddleCurveQuadratic
public import InfiniteDyson.DenseSaddleVerticalPhaseGraph

/-! The outer phase gap and the exact reflected phase identity in
Assiotis–Li v1, (5.34) and (5.38). -/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace InfiniteDyson

theorem denseSaddlePairedPolynomial_neg (a : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    denseSaddlePairedPolynomial a N (-z) = denseSaddlePairedPolynomial a N z := by
  simp only [denseSaddlePairedPolynomial, neg_sq]

theorem denseSaddlePairedPolynomial_ne_zero_of_not_roots {a : ℕ → ℝ} {N : ℕ} {z : ℂ}
    (ha : ∀ j < N, a (j + 1) ≠ 0)
    (hPlus : ∀ j < N, z ≠ (a (j + 1) : ℂ))
    (hMinus : ∀ j < N, z ≠ -(a (j + 1) : ℂ)) :
    denseSaddlePairedPolynomial a N z ≠ 0 := by
  unfold denseSaddlePairedPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hjN := Finset.mem_range.mp hj
  have hA := Complex.ofReal_ne_zero.mpr (ha j hjN)
  intro he
  have hz : z ^ 2 / (a (j + 1) : ℂ) ^ 2 = 1 := (sub_eq_zero.mp he).symm
  have hsq := (div_eq_iff (pow_ne_zero 2 hA)).mp hz
  have hfac : (z - (a (j + 1) : ℂ)) * (z + (a (j + 1) : ℂ)) = 0 := by
    rw [one_mul] at hsq
    linear_combination hsq
  have hAdd : z + (a (j + 1) : ℂ) ≠ 0 := by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr (hMinus j hjN)
  exact (mul_ne_zero (sub_ne_zero.mpr (hPlus j hjN)) hAdd) hfac

theorem denseSaddlePairedPolynomial_ne_zero_of_im_ne_zero {a : ℕ → ℝ} {N : ℕ} {z : ℂ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hz : z.im ≠ 0) :
    denseSaddlePairedPolynomial a N z ≠ 0 := by
  apply denseSaddlePairedPolynomial_ne_zero_of_not_roots ha
  · intro j hj h
    exact hz (by rw [h, Complex.ofReal_im])
  · intro j hj h
    exact hz (by rw [h, Complex.neg_im, Complex.ofReal_im, neg_zero])

theorem denseSaddlePairedPolynomial_ne_zero_of_above {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} {z : ℂ} (hz : a N < z.re) : denseSaddlePairedPolynomial a N z ≠ 0 := by
  apply denseSaddlePairedPolynomial_ne_zero_of_not_roots (fun j _ => (ha.1 (j + 1) (by omega)).ne')
  · intro j hj he
    have hLe := ha.2.1.monotoneOn (by omega : 1 ≤ j + 1)
      (by omega : 1 ≤ N) (by omega : j + 1 ≤ N)
    rw [he, Complex.ofReal_re] at hz
    exact (not_le_of_gt hz) hLe
  · intro j hj he
    have hN := ha.1 N (by omega)
    have hJ := ha.1 (j + 1) (by omega)
    rw [he, Complex.neg_re, Complex.ofReal_re] at hz
    linarith only [hz, hN, hJ]

/-- Flipping the real coordinate gives the exact additional gap (2rx/t)
for the negative reflected contour. -/
theorem denseSaddleRealPhase_reflect_re (a : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ≠ 0)
    (x r s : ℝ) :
    denseSaddleRealPhase a N t x ((-r : ℝ) + Complex.I * (s : ℂ)) =
      denseSaddleRealPhase a N t x ((r : ℂ) + Complex.I * (s : ℂ)) + 2 * r * x / t := by
  rw [denseSaddleRealPhase_vertical, denseSaddleRealPhase_vertical]
  unfold denseSaddleVerticalPhase
  have he : ((-r : ℝ) : ℂ) + Complex.I * (s : ℂ) =
      -(starRingEnd ℂ ((r : ℂ) + Complex.I * (s : ℂ))) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he, denseSaddlePairedPolynomial_neg, denseSaddlePairedPolynomial_conj, Complex.norm_conj]
  field_simp
  ring

theorem continuousAt_denseSaddleBoundaryPhase_rightEdge {a : ℕ → ℝ}
    (ha : PositiveRootSequence a) {N : ℕ} (hN : 1 ≤ N) {t R : ℝ}
    (ht : 0 < t) (hR : a N < R) (hEq : t * denseSaddleResolvent a N 2 R 0 = 1) (x : ℝ) :
    ContinuousAt (denseSaddleBoundaryPhase a N t x) R := by
  let H := denseSaddleHeight a N t
  let P := denseSaddlePairedPolynomial a N
  let z := fun u : ℝ => (u : ℂ) + Complex.I * (H u : ℂ)
  have hH := continuousAt_denseSaddleHeight_rightEdge ha hN ht hR hEq
  have hZ : ContinuousAt z R :=
    Complex.continuous_ofReal.continuousAt.add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hH))
  have hP : Continuous P := by unfold P denseSaddlePairedPolynomial; fun_prop
  have hNe : P (z R) ≠ 0 := denseSaddlePairedPolynomial_ne_zero_of_above ha
    (by simpa [z, Complex.mul_re] using hR)
  unfold denseSaddleBoundaryPhase denseSaddleVerticalPhase
  change ContinuousAt (fun u => ((u - x) ^ 2 - H u ^ 2) / (2 * t) + Real.log ‖P (z u)‖) R
  apply ContinuousAt.add
  · exact (((continuousAt_id.sub continuousAt_const).pow 2).sub (hH.pow 2)).div_const _
  · exact ((hP.continuousAt.comp hZ).norm).log (norm_ne_zero_iff.mpr hNe)

/-- Once the local quadratic gap has been obtained at the separator,
it persists to the last point of the actual global tail contour. -/
theorem denseSaddleBoundaryPhase_outer_gap {a : ℕ → ℝ} (ha : PositiveRootSequence a)
    {N : ℕ} (hN : 1 ≤ N) {t x U R u r₀ κ : ℝ} (ht : 0 < t) (hR : a N < R)
    (hEq : t * denseSaddleResolvent a N 2 R 0 = 1)
    (hTail : denseSaddlePositiveDomain a N t ∩ Ici U = Ico U R)
    (hu : U ≤ u) (hur : u ≤ r₀) (hrR : r₀ < R) (hx : denseSaddleCurveMap a N t u = x)
    (hGap : κ * (r₀ - u) ^ 2 ≤ denseSaddleBoundaryPhase a N t x r₀ -
      denseSaddleBoundaryPhase a N t x u) :
    ∀ r ∈ Icc r₀ R, κ * (r₀ - u) ^ 2 ≤
      denseSaddleBoundaryPhase a N t x r - denseSaddleBoundaryPhase a N t x u := by
  let G := denseSaddleBoundaryPhase a N t x
  have hRoots (j : ℕ) (_ : j < N) : a (j + 1) ≠ 0 := (ha.1 (j + 1) (by omega)).ne'
  have hPos (r : ℝ) (hr : r ∈ Ico U R) : 0 < denseSaddleHeight a N t r := by
    rw [← hTail] at hr
    exact (denseSaddleHeight_pos_iff_positiveDomain a hN ht r).mpr hr.1
  have hMap := denseSaddleCurveMap_strictMonoOn a hN ht (convex_Ico U R) hPos
  have hMono : MonotoneOn G (Icc r₀ R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r₀ R)
    · intro r hr
      rcases lt_or_eq_of_le hr.2 with hrR' | rfl
      · exact (hasDerivAt_denseSaddleBoundaryPhase hRoots hN ht
          (hPos r ⟨hu.trans (hur.trans hr.1), hrR'⟩)).continuousAt.continuousWithinAt
      · exact (continuousAt_denseSaddleBoundaryPhase_rightEdge ha hN ht hR hEq x).continuousWithinAt
    · intro r hr
      have hr' : r ∈ Ioo r₀ R := by rwa [interior_Icc] at hr
      exact (hasDerivAt_denseSaddleBoundaryPhase hRoots hN ht
        (hPos r ⟨hu.trans (hur.trans hr'.1.le), hr'.2⟩)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hrTail : r ∈ Ico U R := ⟨hu.trans (hur.trans hr.1.le), hr.2⟩
      have huTail : u ∈ Ico U R := ⟨hu, hur.trans_lt hrR⟩
      change 0 ≤ deriv (denseSaddleBoundaryPhase a N t x) r
      rw [(hasDerivAt_denseSaddleBoundaryPhase hRoots hN ht (hPos r hrTail)).deriv]
      apply div_nonneg _ ht.le
      rw [← hx]
      exact sub_nonneg.mpr (hMap.monotoneOn huTail hrTail (hur.trans hr.1.le))
  intro r hr
  exact hGap.trans (sub_le_sub_right (hMono ⟨le_rfl, hrR.le⟩ hr hr.1) _)

end InfiniteDyson
