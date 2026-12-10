module

public import InfiniteDyson.RelaxationScaledContourIdentification
public import InfiniteDyson.RelaxationSaddleDeformation
public import InfiniteDyson.RelaxationSaddleRemainder

/-! Exact conversion between the physical capped deformation and the
horizontal-saddle/remainder and crossed-residue expressions of
Assiotis–Li, arXiv:2609.26386v1, Propositions 7.11 and 7.15. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- Exact scaling of the horizontal contribution through an arbitrary
nonreal height. The source inner Jacobian and normalization agree with
the checked saddle remainder. -/
theorem PowerCounting.scaled_horizontalContourIntegral_eq
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t H : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t)
    (hH : H ≠ 0) (X Y : ℝ) :
    (sigma a T : ℂ) *
      horizontalContourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) (relaxationLength a T * H) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℝ) : ℂ) /
        ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
        relaxationHorizontalSaddleIntegral a ε T s X t Y H := by
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (by positivity)
  let g : ℝ × ℝ → ℂ := fun p =>
    analyticContourCore v (relaxationTime a T s) (sigma a T * X)
      (relaxationTime a T t) (sigma a T * Y)
      (((relaxationLength a T * p.1 : ℝ) : ℂ) +
        Complex.I * ((relaxationLength a T * H : ℝ) : ℂ)) (relaxationLength a T * p.2)
  let f : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (relaxationScaledExponent a ε T s X t Y
      ((p.1 : ℂ) + Complex.I * (H : ℂ)) (Complex.I * (p.2 : ℂ))) /
      (Complex.I * (p.2 : ℂ) - ((p.1 : ℂ) + Complex.I * (H : ℂ)))
  have hae : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0})).mpr
    exact Eventually.of_forall (fun _ => Measure.ae_ne volume (0 : ℝ))
  have hid : (fun p => ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ) * g p) =ᵐ[volume]
      (fun p => ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) /
        (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) * f p) := by
    filter_upwards [hae] with p hp
    have hcore := h.scaled_analyticContourCore_eq_phase ε hv hξ hT hn hs ht X Y p.2
      (ζ := (p.1 : ℂ) + Complex.I * (H : ℂ)) (by simpa using hH) hp
    have hpoint : (relaxationLength a T : ℂ) * ((p.1 : ℂ) + Complex.I * (H : ℂ)) =
        ((relaxationLength a T * p.1 : ℝ) : ℂ) + Complex.I * ((relaxationLength a T * H : ℝ) : ℂ) := by
      push_cast
      ring
    simpa only [g, f, hpoint, mul_div_assoc] using hcore
  have hi := integral_congr_ae hid
  simp only [integral_const_mul] at hi
  have hNew : relaxationHorizontalSaddleIntegral a ε T s X t Y H =
      Complex.I * ∫ p : ℝ × ℝ, f p := by
    rw [relaxationHorizontalSaddleIntegral, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by dsimp [relaxationHorizontalSaddleIntegrand, f]; ring)
  rw [horizontalContourIntegral, integral_pair_comp_mul _ hL, hNew]
  change (sigma a T : ℂ) * ((relaxationLength a T : ℂ) ^ 2 * ∫ p, g p) / _ = _
  have hi' : (sigma a T : ℂ) * ((relaxationLength a T : ℂ) ^ 2 * ∫ p, g p) =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) /
        (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) * ∫ p, f p := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc] using hi
  rw [hi']
  have hnorm := relaxation_contour_normalization
    (Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℂ)
  push_cast at hnorm ⊢
  linear_combination
    (Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) * ∫ p, f p) * hnorm


/-- Absolute integrability on the physical horizontal contour follows
from absolute integrability of the exact scaled saddle amplitude. -/
theorem PowerCounting.integrable_horizontalContourCore_of_scaled
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t H : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t)
    (hH : H ≠ 0) (X Y : ℝ)
    (hPhase : Integrable (relaxationHorizontalSaddleIntegrand a ε T s X t Y H)) :
    Integrable (fun p : ℝ × ℝ =>
      analyticContourCore v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y)
        ((p.1 : ℂ) + Complex.I * ((relaxationLength a T * H : ℝ) : ℂ)) p.2) := by
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (by positivity)
  have hσ : 0 < sigma a T := by
    rw [(relaxationLength_sigma_identity a T hT hn).2.1]
    positivity
  have hscale : ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (mul_pos hσ (sq_pos_of_pos hL)))
  let C : ℂ := ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ)⁻¹ *
    ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) * (-Complex.I)
  apply (integrable_comp_smul_iff volume _ hL.ne').mp
  apply (hPhase.const_mul C).congr
  have hae : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0})).mpr
    exact Eventually.of_forall (fun _ => Measure.ae_ne volume (0 : ℝ))
  filter_upwards [hae] with p hp
  have hcore := h.scaled_analyticContourCore_eq_phase ε hv hξ hT hn hs ht X Y p.2
    (ζ := (p.1 : ℂ) + Complex.I * (H : ℂ)) (by simpa using hH) hp
  have hpoint : (relaxationLength a T : ℂ) * ((p.1 : ℂ) + Complex.I * (H : ℂ)) =
      ((relaxationLength a T * p.1 : ℝ) : ℂ) + Complex.I * ((relaxationLength a T * H : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hpoint] at hcore
  change C * relaxationHorizontalSaddleIntegrand a ε T s X t Y H p =
    analyticContourCore v (relaxationTime a T s) (sigma a T * X)
      (relaxationTime a T t) (sigma a T * Y)
      (((relaxationLength a T * p.1 : ℝ) : ℂ) + Complex.I * ((relaxationLength a T * H : ℝ) : ℂ))
      (relaxationLength a T * p.2)
  dsimp only [C, relaxationHorizontalSaddleIntegrand]
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  simp only [div_eq_mul_inv] at hcore ⊢
  have heq := congrArg (fun z : ℂ => ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ)⁻¹ * z) hcore
  simp only [← mul_assoc, inv_mul_cancel₀ hscale, one_mul] at heq
  rw [heq]
  simp only [mul_assoc, div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The signed physical horizontal contribution is exactly the source
saddle remainder, with no change in normalization. -/
theorem PowerCounting.scaled_horizontal_difference_eq_remainder
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t)
    (hw : relaxationExactSaddle a ε T ≠ 0) (X Y : ℝ) :
    (sigma a T : ℂ) *
      (horizontalContourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) (-(relaxationLength a T * relaxationExactSaddle a ε T)) -
      horizontalContourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) (relaxationLength a T * relaxationExactSaddle a ε T)) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      relaxationSaddleRemainder a ε T s X t Y := by
  have hm := h.scaled_horizontalContourIntegral_eq ε hv hξ hT hn hs ht (neg_ne_zero.mpr hw) X Y
  have hp := h.scaled_horizontalContourIntegral_eq ε hv hξ hT hn hs ht hw X Y
  rw [mul_neg] at hm
  unfold relaxationSaddleRemainder relaxationSaddlePrefactor
  linear_combination hm - hp

end InfiniteDyson
