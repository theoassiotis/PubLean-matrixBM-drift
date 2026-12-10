module

public import InfiniteDyson.RelaxationScaledContour
public import InfiniteDyson.RelaxationSymmetricProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Identification of the actual fixed contour with the scaled phase
in Lemma 7.14, Assiotis–Li, arXiv:2609.26386v1. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

 
def relaxationOldContourPoint (a : ℕ → ℝ) (T sign x : ℝ) : ℂ :=
  contourPoint sign (relaxationLength a T * x) / (relaxationLength a T : ℂ)

/-- The scaled old-contour phase integral includes the inner imaginary
Jacobian `i`, with the old contour's actual tangent. -/
def relaxationOldPhaseIntegrand (a : ℕ → ℝ) (ε : Bool)
    (T s X t Y sign : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * Complex.exp (relaxationScaledExponent a ε T s X t Y
    (relaxationOldContourPoint a T sign p.1) (Complex.I * (p.2 : ℂ))) /
    (Complex.I * (p.2 : ℂ) - relaxationOldContourPoint a T sign p.1) *
    contourTangent sign (relaxationLength a T * p.1)

/-- Universal two-dimensional real scaling, also valid for the total
Bochner integral convention outside the integrable case. -/
theorem integral_pair_comp_mul (f : ℝ × ℝ → ℂ) {L : ℝ} (hL : 0 < L) :
    ∫ p : ℝ × ℝ, f p = (L : ℂ) ^ 2 * ∫ p : ℝ × ℝ, f (L * p.1, L * p.2) := by
  have hh := Measure.integral_comp_smul_of_nonneg volume f L (hR := hL.le)
  simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd,
    Prod.smul_mk, smul_eq_mul, Complex.real_smul] at hh
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  change (∫ p : ℝ × ℝ, f (L * p.1, L * p.2)) = _ at hh
  rw [hh]
  push_cast
  field_simp

/-- Pointwise exact scaling of the actual analytic core, before the
old-contour tangent and the two-dimensional integral are restored. -/
theorem PowerCounting.scaled_analyticContourCore_eq_phase
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t)
    (X Y u : ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0) (hu : u ≠ 0) :
    ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ) *
      analyticContourCore v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y)
        ((relaxationLength a T : ℂ) * ζ) (relaxationLength a T * u) =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
      Complex.exp (relaxationScaledExponent a ε T s X t Y ζ (Complex.I * (u : ℂ))) /
        (Complex.I * (u : ℂ) - ζ) := by
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (by positivity)
  have hLC : (relaxationLength a T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hratio := h.canonical_ratio_eq_exp_relaxationLogPart ε hv hξ hn.ne' hL
    hζ (show (Complex.I * (u : ℂ)).im ≠ 0 by simpa using hu)
  have hheat := relaxation_scaled_heat_pair a hT hn s X t Y u ζ
  have hpref := relaxation_scaled_heat_prefactor a hT hn hs ht
  have hprefC : ((sigma a T * relaxationLength a T : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi * relaxationTime a T s) *
        Real.sqrt (2 * Real.pi * relaxationTime a T t) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast hpref
  have hphase := relaxation_scaled_phase_exponent a ε hT hn hs.ne' ht.ne' X Y ζ (Complex.I * (u : ℂ))
  unfold analyticContourCore
  have hden : Complex.I * ((relaxationLength a T * u : ℝ) : ℂ) -
      (relaxationLength a T : ℂ) * ζ =
      (relaxationLength a T : ℂ) * (Complex.I * (u : ℂ) - ζ) := by push_cast; ring
  have hnum : Complex.I * ((relaxationLength a T * u : ℝ) : ℂ) =
      (relaxationLength a T : ℂ) * (Complex.I * (u : ℂ)) := by push_cast; ring
  rw [hheat, hden, hnum, hratio, mul_inv]
  let A : ℂ := (criticalIndex a T : ℂ) / 2 *
        ((relaxationTimeRatio a T t : ℂ) * (Complex.I * (u : ℂ)) ^ 2 -
          (relaxationTimeRatio a T s : ℂ) * ζ ^ 2) -
        ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * (Complex.I * (u : ℂ)) +
        ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * ζ +
        (relaxationScaledConstant a T s X t Y : ℂ)
  let B : ℂ := (criticalIndex a T : ℂ) *
    (relaxationLogPart a ε T (Complex.I * (u : ℂ)) - relaxationLogPart a ε T ζ)
  have hExp : Complex.exp A * Complex.exp B =
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
        Complex.exp (relaxationScaledExponent a ε T s X t Y ζ (Complex.I * (u : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [A, B]
    have hlog (z : ℂ) : relaxationLogPart a ε T z = relaxationLogPhase a ε T z - z ^ 2 / 2 := by
      simp only [relaxationLogPart, relaxationLogPhase]
    rw [hlog, hlog]
    linear_combination hphase
  change ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ) *
    (((Real.sqrt (2 * Real.pi * relaxationTime a T s) *
      Real.sqrt (2 * Real.pi * relaxationTime a T t) : ℝ) : ℂ)⁻¹ * Complex.exp A *
      ((relaxationLength a T : ℂ)⁻¹ * (Complex.I * (u : ℂ) - ζ)⁻¹) * Complex.exp B) = _
  rw [div_eq_mul_inv]
  have hcoeff : ((sigma a T * relaxationLength a T ^ 2 : ℝ) : ℂ) *
      (relaxationLength a T : ℂ)⁻¹ = ((sigma a T * relaxationLength a T : ℝ) : ℂ) := by
    push_cast
    field_simp
  linear_combination
    (((Real.sqrt (2 * Real.pi * relaxationTime a T s) *
      Real.sqrt (2 * Real.pi * relaxationTime a T t) : ℝ) : ℂ)⁻¹ *
      Complex.exp A * Complex.exp B * (Complex.I * (u : ℂ) - ζ)⁻¹) * hcoeff +
    (Complex.exp A * Complex.exp B * (Complex.I * (u : ℂ) - ζ)⁻¹) * hprefC +
    (((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) : ℝ) : ℂ) *
      (Complex.I * (u : ℂ) - ζ)⁻¹) * hExp


theorem relaxationOldContourPoint_im_ne_zero (a : ℕ → ℝ) {T sign : ℝ}
    (hL : relaxationLength a T ≠ 0) (hsign : |sign| = 1) (x : ℝ) :
    (relaxationOldContourPoint a T sign x).im ≠ 0 := by
  rw [relaxationOldContourPoint, Complex.div_ofReal_im]
  apply div_ne_zero _ hL
  intro he
  have hh := one_le_abs_im_contourPoint hsign (relaxationLength a T * x)
  rw [he, abs_zero] at hh
  norm_num at hh

/-- The exact normalization converting real inner coordinates to the
source double-contour normalization `(2πi)⁻²`. -/
theorem relaxation_contour_normalization (r : ℂ) :
    (r / ((2 * Real.pi : ℝ) : ℂ)) /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      r / ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2) * Complex.I := by
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  field_simp

/-- Lemma 7.14 for one component of the exact existing `contourIntegral`.
The rescaled old contour is its literal pullback. -/
theorem PowerCounting.scaled_contourIntegral_eq_oldPhaseIntegral
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t sign : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t)
    (hsign : |sign| = 1) (X Y : ℝ) :
    (sigma a T : ℂ) *
      contourIntegral v (relaxationTime a T s) (sigma a T * X)
        (relaxationTime a T t) (sigma a T * Y) sign /
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℝ) : ℂ) /
        ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
        ∫ p : ℝ × ℝ, relaxationOldPhaseIntegrand a ε T s X t Y sign p := by
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (by positivity)
  have hLC : (relaxationLength a T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let g : ℝ × ℝ → ℂ := fun p =>
    contourIntegrand v (relaxationTime a T s) (sigma a T * X)
      (relaxationTime a T t) (sigma a T * Y) sign
      (relaxationLength a T * p.1) (relaxationLength a T * p.2)
  let f : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (relaxationScaledExponent a ε T s X t Y
      (relaxationOldContourPoint a T sign p.1) (Complex.I * (p.2 : ℂ))) /
      (Complex.I * (p.2 : ℂ) - relaxationOldContourPoint a T sign p.1) *
      contourTangent sign (relaxationLength a T * p.1)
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
      (relaxationOldContourPoint_im_ne_zero a hL.ne' hsign p.1) hp
    have hpoint : (relaxationLength a T : ℂ) * relaxationOldContourPoint a T sign p.1 =
        contourPoint sign (relaxationLength a T * p.1) := by
      unfold relaxationOldContourPoint
      exact mul_div_cancel₀ _ hLC
    rw [hpoint] at hcore
    dsimp only [g, f, contourIntegrand]
    linear_combination contourTangent sign (relaxationLength a T * p.1) * hcore
  have hi := integral_congr_ae hid
  simp only [integral_const_mul] at hi
  have hOld : (∫ p : ℝ × ℝ, relaxationOldPhaseIntegrand a ε T s X t Y sign p) =
      Complex.I * ∫ p : ℝ × ℝ, f p := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by dsimp [relaxationOldPhaseIntegrand, f]; ring)
  rw [contourIntegral_eq_integral_contourIntegrand,
    integral_pair_comp_mul _ hL, hOld]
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

/-- The full exact several-time scaling, with the lower component
minus the upper component and all source prefactors retained. -/
theorem PowerCounting.longTimeContour_eq_oldPhaseIntegral
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) (ε : Bool)
    {ξ : Configuration} {b : ℝ} {v : ExtendedInitial b} (hv : NaturalData ξ v)
    (hξ : ξ.mass = symmetricRootMeasure ε a) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t) (X Y : ℝ) :
    longTimeContour v a T s X t Y =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) : ℝ) : ℂ) /
        ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
        ((∫ p : ℝ × ℝ, relaxationOldPhaseIntegrand a ε T s X t Y (-1) p) -
          ∫ p : ℝ × ℝ, relaxationOldPhaseIntegrand a ε T s X t Y 1 p) := by
  have hm := h.scaled_contourIntegral_eq_oldPhaseIntegral ε hv hξ hT hn hs ht (by norm_num : |(-1 : ℝ)| = 1) X Y
  have hp := h.scaled_contourIntegral_eq_oldPhaseIntegral ε hv hξ hT hn hs ht (by norm_num : |(1 : ℝ)| = 1) X Y
  dsimp only [longTimeContour]
  linear_combination hm - hp

end InfiniteDyson
