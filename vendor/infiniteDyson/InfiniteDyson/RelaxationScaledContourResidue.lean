module

public import InfiniteDyson.RelaxationScaledContour
public import InfiniteDyson.RelaxationSaddleDeformation
public import InfiniteDyson.RelaxationSaddleRemainderResidue

/-! Exact identification of the crossed heat residue with the moving
Fourier integral in Assiotis–Li, arXiv:2609.26386v1, Proposition 7.15. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- Exact scaling of the heat residue density. The change `k ↦ -k`
is responsible for the source's final Fourier sign. -/
theorem scaled_heat_residue_pair (a : ℕ → ℝ) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t) (X Y k : ℝ) :
    ((sigma a T * relaxationLength a T : ℝ) : ℂ) *
      (heat (relaxationTime a T s) ((sigma a T * X : ℝ) : ℂ)
        (Complex.I * ((relaxationLength a T * k : ℝ) : ℂ)) *
      heat (relaxationTime a T t) (-Complex.I * ((sigma a T * Y : ℝ) : ℂ))
        ((relaxationLength a T * k : ℝ) : ℂ)) =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) /
        (2 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
      relaxationResidueFourierIntegrand (relaxationTimeRatio a T s) (relaxationTimeRatio a T t)
        ((s, X), (t, Y)) (-k) := by
  have hheat := relaxation_scaled_heat_pair a hT hn s X t Y k (Complex.I * (k : ℂ))
  have hpoint : (relaxationLength a T : ℂ) * (Complex.I * (k : ℂ)) =
      Complex.I * ((relaxationLength a T * k : ℝ) : ℂ) := by push_cast; ring
  rw [hpoint] at hheat
  rw [hheat]
  have hpref := relaxation_scaled_heat_prefactor a hT hn hs ht
  have hprefC : ((sigma a T * relaxationLength a T : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi * relaxationTime a T s) *
        Real.sqrt (2 * Real.pi * relaxationTime a T t) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) : ℝ) : ℂ) := by
    exact_mod_cast hpref
  have hsc := relaxationTimeRatio_sub_one a hT hn hs.ne'
  have htc := relaxationTimeRatio_sub_one a hT hn ht.ne'
  have hdiff := relaxationTimeRatio_time_difference a hT hn hs.ne' ht.ne'
  have hcoeff : (criticalIndex a T : ℝ) *
      (relaxationTimeRatio a T t - relaxationTimeRatio a T s) =
      -((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t) := by
    linear_combination htc - hsc - hdiff
  have hcoeffC : (criticalIndex a T : ℂ) *
      ((relaxationTimeRatio a T t : ℂ) - (relaxationTimeRatio a T s : ℂ)) =
      -(((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t : ℝ) : ℂ) := by
    exact_mod_cast hcoeff
  have hexp : (criticalIndex a T : ℂ) / 2 *
        ((relaxationTimeRatio a T t : ℂ) * (Complex.I * (k : ℂ)) ^ 2 -
          (relaxationTimeRatio a T s : ℂ) * (Complex.I * (k : ℂ)) ^ 2) -
        ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * (Complex.I * (k : ℂ)) +
        ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * (Complex.I * (k : ℂ)) +
        (relaxationScaledConstant a T s X t Y : ℂ) =
      (relaxationScaledConstant a T s X t Y : ℂ) +
        (((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t / 2 : ℝ) : ℂ) *
          ((-k : ℝ) : ℂ) ^ 2 +
        Complex.I * ((relaxationTimeRatio a T t * Y - relaxationTimeRatio a T s * X : ℝ) : ℂ) *
          ((-k : ℝ) : ℂ) := by
    simp only [mul_pow, Complex.I_sq]
    push_cast at hcoeffC ⊢
    linear_combination -(k : ℂ) ^ 2 / 2 * hcoeffC
  rw [hexp, show (relaxationScaledConstant a T s X t Y : ℂ) +
      (((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t / 2 : ℝ) : ℂ) * ((-k : ℝ) : ℂ) ^ 2 +
        Complex.I * ((relaxationTimeRatio a T t * Y - relaxationTimeRatio a T s * X : ℝ) : ℂ) * ((-k : ℝ) : ℂ) =
      (relaxationScaledConstant a T s X t Y : ℂ) +
        ((((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t / 2 : ℝ) : ℂ) * ((-k : ℝ) : ℂ) ^ 2 +
          Complex.I * ((relaxationTimeRatio a T t * Y - relaxationTimeRatio a T s * X : ℝ) : ℂ) * ((-k : ℝ) : ℂ)) by ring,
    Complex.exp_add]
  dsimp only [relaxationResidueFourierIntegrand, Prod.fst, Prod.snd]
  linear_combination
    (Complex.exp (relaxationScaledConstant a T s X t Y : ℂ) *
      Complex.exp ((((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t / 2 : ℝ) : ℂ) *
        ((-k : ℝ) : ℂ) ^ 2 +
        Complex.I * ((relaxationTimeRatio a T t * Y - relaxationTimeRatio a T s * X : ℝ) : ℂ) *
          ((-k : ℝ) : ℂ))) * hprefC

/-- One-dimensional scaling with its exact positive Jacobian. -/
theorem intervalIntegral_scaled (f : ℝ → ℂ) {L : ℝ} (hL : L ≠ 0) (a b : ℝ) :
    ∫ u in (L * a)..(L * b), f u = (L : ℂ) * ∫ k in a..b, f (L * k) := by
  rw [intervalIntegral.integral_comp_mul_left f hL]
  rw [Complex.real_smul]
  push_cast
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  field_simp


/-- The positive crossed heat residue of the actual deformation equals
exactly the source's Fourier residue, including the missing central
band and the final Fourier sign. -/
theorem scaled_physicalCrossedResidue_eq (a : ℕ → ℝ) (ε : Bool) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t) (X Y : ℝ) :
    (sigma a T : ℂ) *
      physicalCrossedResidue (relaxationLength a T * relaxationExactSaddle a ε T)
        (relaxationTime a T s) (sigma a T * X) (relaxationTime a T t) (sigma a T * Y) =
      relaxationCrossedResidue a ε T s X t Y := by
  have hL : 0 < relaxationLength a T := Real.sqrt_pos.mpr (by positivity)
  let Q : ℝ → ℂ := fun u =>
    heat (relaxationTime a T s) ((sigma a T * X : ℝ) : ℂ) (Complex.I * (u : ℂ)) *
      heat (relaxationTime a T t) (-Complex.I * ((sigma a T * Y : ℝ) : ℂ)) (u : ℂ)
  let F : ℝ → ℂ := relaxationResidueFourierIntegrand
    (relaxationTimeRatio a T s) (relaxationTimeRatio a T t) ((s, X), (t, Y))
  let C : ℂ := ((Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) /
        (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (relaxationScaledConstant a T s X t Y : ℂ)
  have hpoint (k : ℝ) : ((sigma a T * relaxationLength a T : ℝ) : ℂ) *
      Q (relaxationLength a T * k) = C * F (-k) :=
    scaled_heat_residue_pair a hT hn hs ht X Y k
  have hInt (α β : ℝ) : ((sigma a T * relaxationLength a T : ℝ) : ℂ) *
      (∫ k in α..β, Q (relaxationLength a T * k)) = C * ∫ k in α..β, F (-k) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun k _ => hpoint k)
  have hLo : -(relaxationLength a T * relaxationExactSaddle a ε T) =
      relaxationLength a T * (-relaxationExactSaddle a ε T) := by ring
  have hMinusOne : (-1 : ℝ) = relaxationLength a T * (-(relaxationLength a T)⁻¹) := by
    field_simp
  have hOne : (1 : ℝ) = relaxationLength a T * (relaxationLength a T)⁻¹ := by field_simp
  change (sigma a T : ℂ) *
    ((∫ u in -(relaxationLength a T * relaxationExactSaddle a ε T)..(-1 : ℝ), Q u) +
      ∫ u in (1 : ℝ)..(relaxationLength a T * relaxationExactSaddle a ε T), Q u) = _
  rw [hLo, hMinusOne, hOne, intervalIntegral_scaled Q hL.ne', intervalIntegral_scaled Q hL.ne']
  have heq : (sigma a T : ℂ) *
      ((relaxationLength a T : ℂ) * (∫ k in -relaxationExactSaddle a ε T..-(relaxationLength a T)⁻¹,
        Q (relaxationLength a T * k)) +
      (relaxationLength a T : ℂ) * (∫ k in (relaxationLength a T)⁻¹..relaxationExactSaddle a ε T,
        Q (relaxationLength a T * k))) =
      C * ((∫ k in -relaxationExactSaddle a ε T..-(relaxationLength a T)⁻¹, F (-k)) +
        ∫ k in (relaxationLength a T)⁻¹..relaxationExactSaddle a ε T, F (-k)) := by
    have h₁ := hInt (-relaxationExactSaddle a ε T) (-(relaxationLength a T)⁻¹)
    have h₂ := hInt ((relaxationLength a T)⁻¹) (relaxationExactSaddle a ε T)
    push_cast at h₁ h₂
    linear_combination h₁ + h₂
  rw [heq, intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_neg]
  simp only [neg_neg]
  dsimp only [relaxationCrossedResidue, C, F]
  push_cast
  ring

end InfiniteDyson
