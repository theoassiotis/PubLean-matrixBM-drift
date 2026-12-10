module

public import InfiniteDyson.RelaxationAnalyticReduction
public import InfiniteDyson.RelaxationSaddleCurvatureLimit

/-! Exact multitime algebra for Assiotis–Li, arXiv:2609.26386v1,
Lemma 7.14 and the residue calculation in Proposition 7.15. These
identities retain the actual source time and spatial scales. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace InfiniteDyson

/-- The exact time ratio in §7.8. -/
def relaxationTimeRatio (a : ℕ → ℝ) (T τ : ℝ) : ℝ :=
  T / relaxationTime a T τ

/-- The perturbation of the equal-time phase in (7.35). -/
def relaxationTimePerturbation (a : ℕ → ℝ) (T s X t Y : ℝ) (ζ ω : ℂ) : ℂ :=
  -((t * relaxationTimeRatio a T t : ℝ) : ℂ) / 2 * ω ^ 2 +
    ((s * relaxationTimeRatio a T s : ℝ) : ℂ) / 2 * ζ ^ 2 -
    ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * ω +
    ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * ζ

/-- The full exponent in (7.35), using the existing logarithmic phase. -/
def relaxationScaledExponent (a : ℕ → ℝ) (ε : Bool) (T s X t Y : ℝ) (ζ ω : ℂ) : ℂ :=
  (criticalIndex a T : ℂ) * (relaxationLogPhase a ε T ω - relaxationLogPhase a ε T ζ) +
    relaxationTimePerturbation a T s X t Y ζ ω

/-- The spatially constant exponent in Lemma 7.14. -/
def relaxationScaledConstant (a : ℕ → ℝ) (T s X t Y : ℝ) : ℝ :=
  (relaxationTimeRatio a T t * Y ^ 2 - relaxationTimeRatio a T s * X ^ 2) /
    (2 * (criticalIndex a T : ℝ))

theorem relaxationTimeRatio_eq (a : ℕ → ℝ) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) (τ : ℝ) :
    relaxationTimeRatio a T τ = (1 + τ / (criticalIndex a T : ℝ))⁻¹ := by
  rw [relaxationTimeRatio, relaxationTime, (relaxationLength_sigma_identity a T hT hn).2.2]
  have hn' : (criticalIndex a T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : T + T / (criticalIndex a T : ℝ) * τ = T * (1 + τ / (criticalIndex a T : ℝ)) := by ring
  rw [he, div_mul_eq_div_mul_one_div, div_self hT.ne', one_mul]
  simp only [one_div]

theorem relaxationTimeRatio_sub_one (a : ℕ → ℝ) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {τ : ℝ} (hτ : relaxationTime a T τ ≠ 0) :
    (criticalIndex a T : ℝ) * (relaxationTimeRatio a T τ - 1) =
      -τ * relaxationTimeRatio a T τ := by
  have hn' : (criticalIndex a T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := (relaxationLength_sigma_identity a T hT hn).2.2
  unfold relaxationTimeRatio
  have he : relaxationTime a T τ = T + T / (criticalIndex a T : ℝ) * τ := by rw [relaxationTime, hs]
  rw [he] at hτ ⊢
  have hnt : (criticalIndex a T : ℝ) + τ ≠ 0 := by
    intro hz
    apply hτ
    have heq : T + T / (criticalIndex a T : ℝ) * τ = T / (criticalIndex a T : ℝ) * ((criticalIndex a T : ℝ) + τ) := by field_simp
    rw [heq, hz, mul_zero]
  field_simp [hn', hT.ne', hnt]
  ring

theorem relaxationTimeRatio_time_difference (a : ℕ → ℝ) {T : ℝ} (hT : 0 < T)
    (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : relaxationTime a T s ≠ 0) (ht : relaxationTime a T t ≠ 0) :
    t * relaxationTimeRatio a T t - s * relaxationTimeRatio a T s =
      (t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t := by
  have hn' : (criticalIndex a T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := (relaxationLength_sigma_identity a T hT hn).2.2
  unfold relaxationTimeRatio
  simp only [relaxationTime, hσ] at hs ht ⊢
  have hns : (criticalIndex a T : ℝ) + s ≠ 0 := by
    intro hz
    apply hs
    have heq : T + T / (criticalIndex a T : ℝ) * s = T / (criticalIndex a T : ℝ) * ((criticalIndex a T : ℝ) + s) := by field_simp
    rw [heq, hz, mul_zero]
  have hnt : (criticalIndex a T : ℝ) + t ≠ 0 := by
    intro hz
    apply ht
    have heq : T + T / (criticalIndex a T : ℝ) * t = T / (criticalIndex a T : ℝ) * ((criticalIndex a T : ℝ) + t) := by field_simp
    rw [heq, hz, mul_zero]
  field_simp [hn', hT.ne', hns, hnt]
  ring

/-- At the crossing pole the full large phase cancels exactly. -/
theorem relaxationScaledExponent_diagonal (a : ℕ → ℝ) (ε : Bool)
    (T s X t Y k : ℝ) :
    relaxationScaledExponent a ε T s X t Y (Complex.I * (k : ℂ)) (Complex.I * (k : ℂ)) =
      ((t * relaxationTimeRatio a T t - s * relaxationTimeRatio a T s : ℝ) : ℂ) / 2 * (k : ℂ) ^ 2 +
        Complex.I * ((relaxationTimeRatio a T s * X - relaxationTimeRatio a T t * Y : ℝ) : ℂ) * (k : ℂ) := by
  simp only [relaxationScaledExponent, sub_self, mul_zero, zero_add,
    relaxationTimePerturbation, Complex.ofReal_sub, Complex.ofReal_mul,
    mul_pow, Complex.I_sq]
  ring

/-- The exact several-time residue exponent, before the symmetric change
of variable `k ↦ -k`. -/
theorem relaxationScaledExponent_diagonal_time_difference (a : ℕ → ℝ) (ε : Bool)
    {T : ℝ} (hT : 0 < T) (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : relaxationTime a T s ≠ 0) (ht : relaxationTime a T t ≠ 0) (X Y k : ℝ) :
    relaxationScaledExponent a ε T s X t Y (Complex.I * (k : ℂ)) (Complex.I * (k : ℂ)) =
      (((t - s) * relaxationTimeRatio a T s * relaxationTimeRatio a T t : ℝ) : ℂ) / 2 * (k : ℂ) ^ 2 +
        Complex.I * ((relaxationTimeRatio a T s * X - relaxationTimeRatio a T t * Y : ℝ) : ℂ) * (k : ℂ) := by
  rw [relaxationScaledExponent_diagonal,
    relaxationTimeRatio_time_difference a hT hn hs ht]

/-- The two heat exponents after the literal scaling `z=Lζ`, `w=Lω`.
This is the quadratic identity in the proof of Lemma 7.14. -/
theorem relaxation_scaled_quadratic_exponent (a : ℕ → ℝ) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) (s X t Y : ℝ) (ζ ω : ℂ) :
    (((relaxationLength a T : ℂ) * ω - ((sigma a T * Y : ℝ) : ℂ)) ^ 2 /
      (2 * (relaxationTime a T t : ℂ)) -
    ((relaxationLength a T : ℂ) * ζ - ((sigma a T * X : ℝ) : ℂ)) ^ 2 /
      (2 * (relaxationTime a T s : ℂ))) =
      (criticalIndex a T : ℂ) / 2 *
        ((relaxationTimeRatio a T t : ℂ) * ω ^ 2 -
          (relaxationTimeRatio a T s : ℂ) * ζ ^ 2) -
      ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * ω +
      ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * ζ +
      (relaxationScaledConstant a T s X t Y : ℂ) := by
  have hnR : (criticalIndex a T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL : relaxationLength a T ^ 2 = T * (criticalIndex a T : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hLS : relaxationLength a T * sigma a T = T := by
    rw [(relaxationLength_sigma_identity a T hT hn).2.1]
    exact mul_div_cancel₀ T (by
      apply ne_of_gt
      exact Real.sqrt_pos.mpr (by positivity))
  have hS := (relaxationLength_sigma_identity a T hT hn).2.2
  have hLC : (relaxationLength a T : ℂ) ^ 2 = (T : ℂ) * (criticalIndex a T : ℂ) := by exact_mod_cast hL
  have hLSC : (relaxationLength a T : ℂ) * (sigma a T : ℂ) = (T : ℂ) := by exact_mod_cast hLS
  have hSC : (sigma a T : ℂ) ^ 2 = (T : ℂ) / (criticalIndex a T : ℂ) := by exact_mod_cast hS
  simp only [relaxationTimeRatio, relaxationScaledConstant, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  push_cast
  linear_combination (ω ^ 2 / (2 * (relaxationTime a T t : ℂ)) -
      ζ ^ 2 / (2 * (relaxationTime a T s : ℂ))) * hLC +
    (-ω * (Y : ℂ) / (relaxationTime a T t : ℂ) +
      ζ * (X : ℂ) / (relaxationTime a T s : ℂ)) * hLSC +
    ((Y : ℂ) ^ 2 / (2 * (relaxationTime a T t : ℂ)) -
      (X : ℂ) ^ 2 / (2 * (relaxationTime a T s : ℂ))) * hSC

/-- Separation into the actual equal-time phase and the source time
perturbation. The logarithmic root contribution is retained verbatim. -/
theorem relaxation_scaled_phase_exponent (a : ℕ → ℝ) (ε : Bool) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : relaxationTime a T s ≠ 0) (ht : relaxationTime a T t ≠ 0)
    (X Y : ℝ) (ζ ω : ℂ) :
    (criticalIndex a T : ℂ) / 2 *
      ((relaxationTimeRatio a T t : ℂ) * ω ^ 2 -
        (relaxationTimeRatio a T s : ℂ) * ζ ^ 2) +
      (criticalIndex a T : ℂ) *
        ((relaxationLogPhase a ε T ω - ω ^ 2 / 2) -
          (relaxationLogPhase a ε T ζ - ζ ^ 2 / 2)) -
      ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * ω +
      ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * ζ =
      relaxationScaledExponent a ε T s X t Y ζ ω := by
  have hsc : (criticalIndex a T : ℂ) * ((relaxationTimeRatio a T s : ℂ) - 1) =
      -(s : ℂ) * (relaxationTimeRatio a T s : ℂ) := by
    exact_mod_cast relaxationTimeRatio_sub_one a hT hn hs
  have htc : (criticalIndex a T : ℂ) * ((relaxationTimeRatio a T t : ℂ) - 1) =
      -(t : ℂ) * (relaxationTimeRatio a T t : ℂ) := by
    exact_mod_cast relaxationTimeRatio_sub_one a hT hn ht
  simp only [relaxationScaledExponent, relaxationTimePerturbation, Complex.ofReal_mul]
  linear_combination ω ^ 2 / 2 * htc - ζ ^ 2 / 2 * hsc


theorem relaxationTimeRatio_pos (a : ℕ → ℝ) {T τ : ℝ} (hT : 0 < T)
    (hτ : 0 < relaxationTime a T τ) : 0 < relaxationTimeRatio a T τ := div_pos hT hτ

theorem relaxationTimeRatio_le_two (a : ℕ → ℝ) {T τ : ℝ} (hT : 0 < T)
    (hτ : T / 2 ≤ relaxationTime a T τ) : relaxationTimeRatio a T τ ≤ 2 := by
  have hp : 0 < relaxationTime a T τ := lt_of_lt_of_le (by linarith) hτ
  exact (div_le_iff₀ hp).mpr (by linarith)

/-- Exact multitime square-root normalization in Lemma 7.14. -/
theorem relaxation_scaled_heat_prefactor (a : ℕ → ℝ) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) {s t : ℝ}
    (hs : 0 < relaxationTime a T s) (ht : 0 < relaxationTime a T t) :
    sigma a T * relaxationLength a T /
      (Real.sqrt (2 * Real.pi * relaxationTime a T s) *
        Real.sqrt (2 * Real.pi * relaxationTime a T t)) =
      Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) / (2 * Real.pi) := by
  have hLS : sigma a T * relaxationLength a T = T := by
    rw [(relaxationLength_sigma_identity a T hT hn).2.1]
    exact div_mul_cancel₀ T (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hR : Real.sqrt (relaxationTimeRatio a T s * relaxationTimeRatio a T t) =
      T / (Real.sqrt (relaxationTime a T s) * Real.sqrt (relaxationTime a T t)) := by
    unfold relaxationTimeRatio
    rw [div_mul_div_comm, Real.sqrt_div (mul_self_nonneg T),
      Real.sqrt_mul_self hT.le, Real.sqrt_mul hs.le]
  rw [hLS, hR, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have heq : Real.sqrt (2 * Real.pi) * Real.sqrt (relaxationTime a T s) *
      (Real.sqrt (2 * Real.pi) * Real.sqrt (relaxationTime a T t)) =
      2 * Real.pi * (Real.sqrt (relaxationTime a T s) * Real.sqrt (relaxationTime a T t)) := by
    calc
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
        (Real.sqrt (relaxationTime a T s) * Real.sqrt (relaxationTime a T t)) := by ring
      _ = _ := by rw [hsq]
  rw [heq]
  ring

/-- Product of the two actual heat factors at arbitrary scaled contour
points. The inner argument `ω=iu` is recorded explicitly. -/
theorem relaxation_scaled_heat_pair (a : ℕ → ℝ) {T : ℝ}
    (hT : 0 < T) (hn : 0 < criticalIndex a T) (s X t Y u : ℝ) (ζ : ℂ) :
    heat (relaxationTime a T s) ((sigma a T * X : ℝ) : ℂ)
      ((relaxationLength a T : ℂ) * ζ) *
    heat (relaxationTime a T t) (-Complex.I * ((sigma a T * Y : ℝ) : ℂ))
      ((relaxationLength a T * u : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * relaxationTime a T s) *
        Real.sqrt (2 * Real.pi * relaxationTime a T t) : ℝ) : ℂ)⁻¹ *
      Complex.exp ((criticalIndex a T : ℂ) / 2 *
        ((relaxationTimeRatio a T t : ℂ) * (Complex.I * (u : ℂ)) ^ 2 -
          (relaxationTimeRatio a T s : ℂ) * ζ ^ 2) -
        ((relaxationTimeRatio a T t * Y : ℝ) : ℂ) * (Complex.I * (u : ℂ)) +
        ((relaxationTimeRatio a T s * X : ℝ) : ℂ) * ζ +
        (relaxationScaledConstant a T s X t Y : ℂ)) := by
  have he := relaxation_scaled_quadratic_exponent a hT hn s X t Y ζ (Complex.I * (u : ℂ))
  unfold heat
  simp only [Complex.ofReal_mul, mul_inv] at he ⊢
  have hinner : -(-Complex.I * ((sigma a T * Y : ℝ) : ℂ) -
      ((relaxationLength a T * u : ℝ) : ℂ)) ^ 2 =
      ((relaxationLength a T : ℂ) * (Complex.I * (u : ℂ)) -
        ((sigma a T * Y : ℝ) : ℂ)) ^ 2 := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [Complex.ofReal_mul] at hinner
  rw [hinner]
  have houter : -(((sigma a T * X : ℝ) : ℂ) - (relaxationLength a T : ℂ) * ζ) ^ 2 =
      -((relaxationLength a T : ℂ) * ζ - ((sigma a T * X : ℝ) : ℂ)) ^ 2 := by ring
  simp only [Complex.ofReal_mul] at houter
  rw [houter]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  rw [← he]
  ring

end InfiniteDyson
