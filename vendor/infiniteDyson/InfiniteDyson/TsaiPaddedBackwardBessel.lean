module

public import InfiniteDyson.TsaiPaddedGapLimit
public import InfiniteDyson.TsaiStationaryGapDensityComparison
public import InfiniteDyson.TsaiStationaryGapDensityBessel

/-! The common short-window Bessel control in Tsai,
arXiv:1405.6692v3, (5.13)–(5.14). The elapsed drivers are the actual
increments of the original Brownian family. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal

namespace InfiniteDyson

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Particles Ω}

/-- A single shifted Bessel family gives both the coordinatewise backward
caps and the eventual small signed average of those caps on a short window. -/
theorem BrownianFamily.ae_common_small_bessel_control
    (hB : BrownianFamily P F B) {β : ℝ} (hβ : 1 ≤ β)
    (X : ℕ → Particles Ω) (s T h : Time) {a : ℝ}
    (ha : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) + Real.sqrt (2 * β * (h : ℝ)) < a)
    (hComp : ∀ (Q : Particles Ω),
      (∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
        (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω)
        (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) →
      ∀ᵐ ω ∂P, ∀ n i u, u ∈ Icc s T →
        X n i T ω - X n i u ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h) :
    ∀ᵐ ω ∂P, ∃ A : ℤ → ℝ, (∀ i, 0 ≤ A i) ∧
      (∀ n i u, u ∈ Icc s T → X n i T ω - X n i u ω ≤ A i) ∧
      ∃ M : ℕ, ∀ j : ℤ, M ≤ j.natAbs → j ≠ 0 → gapAverage A 1 j ≤ a := by
  classical
  let hBs := hB.deterministicShift s
  choose Q hQa hQ using fun i => exists_zero_bessel_gap hBs β hβ i
  have hSmall := hBs.ae_eventually_signed_besselPrefix_average_le (zero_le_one.trans hβ) Q hQa hQ h ha
  filter_upwards [hSmall, hComp Q hQ, ae_all_iff.mpr hQ] with ω hSmall hComp hQω
  refine ⟨fun i => besselPrefixSup (fun t => Q i t ω) 0 h, ?_, hComp, hSmall⟩
  intro i
  change 0 ≤ besselPrefixSup (fun t => Q i t ω) 0 h
  rw [besselPrefixSup_zero_eq_compactPrefixAbs (hQω i).1.2.1]
  exact compactPrefixAbs_nonneg (hQω i).1.1 h

/-- Common caps for the positive forced equations of the lagged iteration.
The density of each preceding row supplies continuity of its compression. -/
theorem ae_tsaiGapIterates_small_bessel_control
    (hB : BrownianFamily P F B) {β ρ : ℝ} (hβ : 1 ≤ β) (hρ : 0 < ρ)
    {x : ℤ → ℝ} {X : ℕ → Particles Ω}
    (hX : ∀ᵐ ω ∂P,
      TsaiGapIterates β x (fun i t => B (i + 1) t ω - B i t ω) (fun n i t => X n i t ω) ∧
      ∀ n, UniformGapLowerDensity ρ (fun t i => X n i t ω))
    (s T h : Time) (hsT : s ≤ T) (hTh : T - s ≤ h) {a : ℝ}
    (ha : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) + Real.sqrt (2 * β * (h : ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ A : ℤ → ℝ, (∀ i, 0 ≤ A i) ∧
      (∀ n i u, u ∈ Icc s T → X n i T ω - X n i u ω ≤ A i) ∧
      ∃ M : ℕ, ∀ j : ℤ, M ≤ j.natAbs → j ≠ 0 → gapAverage A 1 j ≤ a := by
  apply hB.ae_common_small_bessel_control hβ X s T h ha
  intro Q hQ
  let C : ℕ → ℤ → Ω → ℝ → Time → ℝ
    | 0, _, _, _, _ => 0
    | n + 1, i, ω, y, t => tsaiGapCompression i y (fun j => X n j t ω)
  have hPath (n : ℕ) : ∀ᵐ ω ∂P, ∀ i,
      Continuous (fun t => X n i t ω) ∧ (∀ t, 0 < X n i t ω) ∧
      Continuous (fun t => C n i ω (X n i t ω) t) ∧ (∀ t, 0 ≤ C n i ω (X n i t ω) t) ∧
      TsaiForcedGapEquation β (x i) (fun t => B (i + 1) t ω - B i t ω)
        (fun t => X n i t ω) (C n i ω) := by
    filter_upwards [hX] with ω hω
    obtain ⟨hIter, hD⟩ := hω
    intro i
    refine ⟨hIter.continuous n i, hIter.positive n i, ?_⟩
    cases n with
    | zero => exact ⟨continuous_const, fun _ => le_rfl, hIter.free i⟩
    | succ n =>
      exact ⟨(hD n).continuous_tsaiGapCompression hρ (fun t j => hIter.positive n j t)
        (hIter.continuous n) (fun t => (hIter.positive (n + 1) i t).le) (hIter.continuous (n + 1) i) i,
        fun t => tsaiGapCompression_nonneg (fun j => (hIter.positive n j t).le)
          (hIter.positive (n + 1) i t).le i, hIter.step n i⟩
  have hEach (n : ℕ) := ae_tsaiForcedGapEquation_elapsed_bessel_control
    (zero_le_one.trans hβ) (hPath n) s T h hsT hTh Q hQ
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  exact fun n i u hu => hω n u hu i

/-- The same short-window caps apply to an array of genuine gap
solutions, for example after each positive floor has been solved. -/
theorem ae_lowerDensityGapSolutions_small_bessel_control
    (hB : BrownianFamily P F B) {β : ℝ} (hβ : 1 ≤ β)
    {x : ℕ → ℤ → ℝ} {ρ : ℕ → ℝ} {X : ℕ → Particles Ω}
    (hX : ∀ n, LowerDensityGapSolution P F B (X n) β (ρ n) (x n))
    (s T h : Time) (hsT : s ≤ T) (hTh : T - s ≤ h) {a : ℝ}
    (ha : 4 * brownianPrefixMeanConstant * Real.sqrt (h : ℝ) + Real.sqrt (2 * β * (h : ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ A : ℤ → ℝ, (∀ i, 0 ≤ A i) ∧
      (∀ n i u, u ∈ Icc s T → X n i T ω - X n i u ω ≤ A i) ∧
      ∃ M : ℕ, ∀ j : ℤ, M ≤ j.natAbs → j ≠ 0 → gapAverage A 1 j ≤ a := by
  apply hB.ae_common_small_bessel_control hβ X s T h ha
  intro Q hQ
  have hEach (n : ℕ) := (hX n).ae_elapsed_bessel_comparison
    (zero_le_one.trans hβ) s T h hsT hTh Q hQ
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  exact fun n i u hu => hω n i u hu T ⟨hu.2, le_rfl⟩

end InfiniteDyson

end
