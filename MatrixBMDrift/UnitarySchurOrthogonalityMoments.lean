module

public import MatrixBMDrift.GramOrbitWeight
public import MatrixBMDrift.UnitarySchurOrthogonality
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Exact Taylor moments of the actual unitary orbital exponential

Compactness supplies the uniform exponential majorant, so convergence and the
sum-integral interchange are proved here, rather than supplied as assumptions.
This isolates an analytic input of the higher-rank Schur route. The remaining
moment evaluations and Schur-character identification are separate obligations.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace MatrixBMDrift.CompactHaarSchur
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Taylor expansion commutes with integration for every continuous real function on a compact
probability space; compactness supplies all domination hypotheses. -/
theorem hasSum_integral_exp_moments (f : X → ℝ) (hf : Continuous f) :
    HasSum (fun r : ℕ => (∫ x, f x ^ r ∂μ) / (r.factorial : ℝ))
      (∫ x, Real.exp (f x) ∂μ) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let C : ℝ := max M 0
  have hbound (x : X) : ‖f x‖ ≤ C := (hM _ (Set.mem_range_self x)).trans (le_max_left _ _)
  have h := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun r : ℕ => fun x => f x ^ r / (r.factorial : ℝ))
    (f := fun x => Real.exp (f x)) (fun r _ => C ^ r / (r.factorial : ℝ))
    (fun r => ((hf.pow r).div_const _).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · simpa only [integral_div] using h
  · intro r
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound x) _)
        (Nat.cast_nonneg _)
  · exact Filter.Eventually.of_forall fun _ => Real.summable_pow_div_factorial C
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (f x)

/-- The exact integral Taylor series, with the factorial outside each moment integral. -/
theorem integral_exp_eq_tsum_moments (f : X → ℝ) (hf : Continuous f) :
    (∫ x, Real.exp (f x) ∂μ) =
      ∑' r : ℕ, (∫ x, f x ^ r ∂μ) / (r.factorial : ℝ) :=
  (hasSum_integral_exp_moments μ f hf).tsum_eq.symm

/-- Absolute convergence of the integrated Taylor coefficients follows from the same compact
majorant, independently of any evaluation of the moments. -/
theorem summable_norm_integral_exp_moments (f : X → ℝ) (hf : Continuous f) :
    Summable (fun r : ℕ => ‖(∫ x, f x ^ r ∂μ) / (r.factorial : ℝ)‖) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let C : ℝ := max M 0
  apply (Real.summable_pow_div_factorial C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  rw [← integral_div]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _x : X, C ^ r / (r.factorial : ℝ) ∂μ := by
      apply integral_mono
      · exact (((hf.pow r).div_const _).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact integrable_const _
      · intro x
        dsimp only
        rw [norm_div, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) ((hM _ (Set.mem_range_self x)).trans
          (le_max_left _ _)) _
    _ = C ^ r / (r.factorial : ℝ) := by simp

/-- The real trace whose exponential is the single-unitary orbital weight. -/
def orbitTrace {k n : ℕ} (M A : CMatrix k n) (U : Matrix.unitaryGroup (Fin k) ℂ) : ℝ :=
  ((Mᴴ * ((U : CMatrix k k) * A)).trace).re

lemma continuous_orbitTrace {k n : ℕ} (M A : CMatrix k n) :
    Continuous (orbitTrace M A) := by
  unfold orbitTrace Matrix.trace
  fun_prop

/-- A literal real trace moment under the repository's Haar probability measure. -/
def unitaryOrbitMoment {k n : ℕ} (M A : CMatrix k n) (r : ℕ) : ℝ :=
  ∫ U, orbitTrace M A U ^ r ∂unitaryHaar k

/-- The actual single-unitary exponential average is the convergent sum of its Haar moments. -/
theorem hasSum_unitaryOrbitWeight {k n : ℕ} (M A : CMatrix k n) :
    HasSum (fun r : ℕ => unitaryOrbitMoment M A r / (r.factorial : ℝ))
      (unitaryOrbitWeight M A) := by
  exact hasSum_integral_exp_moments (unitaryHaar k) (orbitTrace M A) (continuous_orbitTrace M A)

/-- An exact Taylor-series consumer for the existing actual orbital weight. -/
theorem unitaryOrbitWeight_eq_tsum_moments {k n : ℕ} (M A : CMatrix k n) :
    unitaryOrbitWeight M A =
      ∑' r : ℕ, unitaryOrbitMoment M A r / (r.factorial : ℝ) :=
  (hasSum_unitaryOrbitWeight M A).tsum_eq.symm

theorem summable_norm_unitaryOrbitMoment {k n : ℕ} (M A : CMatrix k n) :
    Summable (fun r : ℕ => ‖unitaryOrbitMoment M A r / (r.factorial : ℝ)‖) :=
  summable_norm_integral_exp_moments (unitaryHaar k) _ (continuous_orbitTrace M A)

/-- The real trace in the rectangular double-unitary integral. -/
def doubleOrbitTrace {k n : ℕ} (M A : CMatrix k n)
    (p : Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  ((Mᴴ * ((p.1 : CMatrix k k) * A * (p.2 : CMatrix n n))).trace).re

lemma continuous_doubleOrbitTrace {k n : ℕ} (M A : CMatrix k n) :
    Continuous (doubleOrbitTrace M A) := by
  unfold doubleOrbitTrace Matrix.trace
  fun_prop

/-- A literal double-unitary Haar trace moment, with independent Haar probabilities. -/
def doubleUnitaryOrbitMoment {k n : ℕ} (M A : CMatrix k n) (r : ℕ) : ℝ :=
  ∫ p, doubleOrbitTrace M A p ^ r ∂unitaryHaarPair k n

/-- Absolute convergence for the rectangular double-unitary Taylor coefficients. -/
theorem summable_norm_doubleUnitaryOrbitMoment {k n : ℕ} (M A : CMatrix k n) :
    Summable (fun r : ℕ => ‖doubleUnitaryOrbitMoment M A r / (r.factorial : ℝ)‖) :=
  summable_norm_integral_exp_moments (unitaryHaarPair k n) _ (continuous_doubleOrbitTrace M A)

/-- The double-unitary exponential integral is the convergent Haar-moment series. -/
theorem hasSum_doubleUnitaryOrbitExponential {k n : ℕ} (M A : CMatrix k n) :
    HasSum (fun r : ℕ => doubleUnitaryOrbitMoment M A r / (r.factorial : ℝ))
      (∫ p, Real.exp (doubleOrbitTrace M A p) ∂unitaryHaarPair k n) :=
  hasSum_integral_exp_moments (unitaryHaarPair k n) _ (continuous_doubleOrbitTrace M A)

/-- Fubini identifies the product-Haar series with the literal iterated group integral. -/
theorem doubleUnitaryOrbitExponential_eq_tsum_moments {k n : ℕ} (M A : CMatrix k n) :
    (∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) * A *
      (V : CMatrix n n))).trace).re) ∂unitaryHaar n ∂unitaryHaar k) =
        ∑' r : ℕ, doubleUnitaryOrbitMoment M A r / (r.factorial : ℝ) := by
  have hi : Integrable (fun p => Real.exp (doubleOrbitTrace M A p))
      ((unitaryHaar k).prod (unitaryHaar n)) :=
    (continuous_doubleOrbitTrace M A).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ U, ∫ V, Real.exp (doubleOrbitTrace M A (U, V)) ∂unitaryHaar n ∂unitaryHaar k) = _
  rw [← integral_prod _ hi]
  exact (hasSum_doubleUnitaryOrbitExponential M A).tsum_eq.symm

/-- The central unitary `-I` reverses the real trace. -/
theorem orbitTrace_negUnitary_mul {k n : ℕ} (M A : CMatrix k n)
    (U : Matrix.unitaryGroup (Fin k) ℂ) :
    orbitTrace M A ((-1) * U) = -orbitTrace M A U := by
  simp [orbitTrace, Unitary.coe_neg]

/-- All odd real trace moments vanish by exact Haar left invariance under `-I`. -/
theorem unitaryOrbitMoment_eq_zero_of_odd {k n r : ℕ} (M A : CMatrix k n) (hr : Odd r) :
    unitaryOrbitMoment M A r = 0 := by
  have H := integral_unitaryHaar_mul_left k (-1)
    (fun U => orbitTrace M A U ^ r)
  simp_rw [orbitTrace_negUnitary_mul, hr.neg_pow] at H
  rw [integral_neg] at H
  change -unitaryOrbitMoment M A r = unitaryOrbitMoment M A r at H
  linarith

/-- Left multiplication by the central unitary `-I` also reverses the double trace. -/
theorem doubleOrbitTrace_negUnitary_mul {k n : ℕ} (M A : CMatrix k n)
    (p : Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin n) ℂ) :
    doubleOrbitTrace M A (((-1) * p.1), p.2) = -doubleOrbitTrace M A p := by
  simp [doubleOrbitTrace, Unitary.coe_neg]

/-- Odd real trace moments vanish for the literal independent double-Haar law. -/
theorem doubleUnitaryOrbitMoment_eq_zero_of_odd {k n r : ℕ} (M A : CMatrix k n) (hr : Odd r) :
    doubleUnitaryOrbitMoment M A r = 0 := by
  have H := integral_mul_left_eq_self (μ := unitaryHaarPair k n)
    (fun p => doubleOrbitTrace M A p ^ r) ((-1), 1)
  have hp (p : Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin n) ℂ) :
      ((-1), 1) * p = (((-1) * p.1), p.2) := by
    ext <;> simp
  simp_rw [hp] at H
  simp_rw [doubleOrbitTrace_negUnitary_mul, hr.neg_pow] at H
  rw [integral_neg] at H
  change -doubleUnitaryOrbitMoment M A r = doubleUnitaryOrbitMoment M A r at H
  linarith

private theorem tsum_eq_tsum_even_of_odd_eq_zero (f : ℕ → ℝ) (hs : Summable f)
    (ho : ∀ r, f (2 * r + 1) = 0) : (∑' r, f r) = ∑' r, f (2 * r) := by
  have he := hs.comp_injective (show Function.Injective (fun r : ℕ => 2 * r) from by
    intro i j hij; dsimp only at hij; omega)
  have ho' := hs.comp_injective (show Function.Injective (fun r : ℕ => 2 * r + 1) from by
    intro i j hij; dsimp only at hij; omega)
  have h := tsum_even_add_odd he ho'
  simpa only [ho, tsum_zero, add_zero] using h.symm

/-- The actual single orbital exponential has a convergent even-moment expansion. -/
theorem unitaryOrbitWeight_eq_tsum_even_moments {k n : ℕ} (M A : CMatrix k n) :
    unitaryOrbitWeight M A =
      ∑' r : ℕ, unitaryOrbitMoment M A (2 * r) / ((2 * r).factorial : ℝ) := by
  rw [unitaryOrbitWeight_eq_tsum_moments]
  apply tsum_eq_tsum_even_of_odd_eq_zero _ (hasSum_unitaryOrbitWeight M A).summable
  intro r
  rw [unitaryOrbitMoment_eq_zero_of_odd M A (show Odd (2 * r + 1) from ⟨r, rfl⟩), zero_div]

/-- The literal double group integral has a convergent even-moment expansion. -/
theorem doubleUnitaryOrbitExponential_eq_tsum_even_moments {k n : ℕ} (M A : CMatrix k n) :
    (∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) * A *
      (V : CMatrix n n))).trace).re) ∂unitaryHaar n ∂unitaryHaar k) =
        ∑' r : ℕ, doubleUnitaryOrbitMoment M A (2 * r) / ((2 * r).factorial : ℝ) := by
  rw [doubleUnitaryOrbitExponential_eq_tsum_moments]
  apply tsum_eq_tsum_even_of_odd_eq_zero _ (hasSum_doubleUnitaryOrbitExponential M A).summable
  intro r
  rw [doubleUnitaryOrbitMoment_eq_zero_of_odd M A (show Odd (2 * r + 1) from ⟨r, rfl⟩), zero_div]

@[simp]
theorem unitaryOrbitMoment_zero {k n : ℕ} (M A : CMatrix k n) :
    unitaryOrbitMoment M A 0 = 1 := by
  simp [unitaryOrbitMoment]

@[simp]
theorem doubleUnitaryOrbitMoment_zero {k n : ℕ} (M A : CMatrix k n) :
    doubleUnitaryOrbitMoment M A 0 = 1 := by
  simp [doubleUnitaryOrbitMoment]

theorem unitaryOrbitMoment_even_nonneg {k n : ℕ} (M A : CMatrix k n) (r : ℕ) :
    0 ≤ unitaryOrbitMoment M A (2 * r) :=
  integral_nonneg fun _U => (even_two_mul r).pow_nonneg _

theorem doubleUnitaryOrbitMoment_even_nonneg {k n : ℕ} (M A : CMatrix k n) (r : ℕ) :
    0 ≤ doubleUnitaryOrbitMoment M A (2 * r) :=
  integral_nonneg fun _p => (even_two_mul r).pow_nonneg _

/-- Exact Haar symmetry and the positive even-moment expansion imply the normalized bound one. -/
theorem one_le_unitaryOrbitWeight {k n : ℕ} (M A : CMatrix k n) :
    1 ≤ unitaryOrbitWeight M A := by
  rw [unitaryOrbitWeight_eq_tsum_even_moments]
  have hs := (hasSum_unitaryOrbitWeight M A).summable.comp_injective
    (show Function.Injective (fun r : ℕ => 2 * r) from by
      intro i j hij; dsimp only at hij; omega)
  have H := hs.le_tsum 0 (fun j _ => div_nonneg (unitaryOrbitMoment_even_nonneg M A j)
    (Nat.cast_nonneg _))
  simpa using H

/-- The independent double-unitary exponential integral has the same normalized bound one. -/
theorem one_le_doubleUnitaryOrbitExponential {k n : ℕ} (M A : CMatrix k n) :
    1 ≤ ∫ U, ∫ V, Real.exp (((Mᴴ * ((U : CMatrix k k) * A *
      (V : CMatrix n n))).trace).re) ∂unitaryHaar n ∂unitaryHaar k := by
  rw [doubleUnitaryOrbitExponential_eq_tsum_even_moments]
  have hs := (hasSum_doubleUnitaryOrbitExponential M A).summable.comp_injective
    (show Function.Injective (fun r : ℕ => 2 * r) from by
      intro i j hij; dsimp only at hij; omega)
  have H := hs.le_tsum 0 (fun j _ => div_nonneg (doubleUnitaryOrbitMoment_even_nonneg M A j)
    (Nat.cast_nonneg _))
  simpa using H

/-- The complex conjugation trace factor in an arbitrary unitary representation. -/
def conjugationTrace {d q : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (A B : CMatrix q q) (g : Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  Matrix.trace (B * ((τ g : CMatrix q q) * A * star (τ g : CMatrix q q)))

lemma continuous_conjugationTrace {d q : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hτ : Continuous fun g => (τ g : CMatrix q q)) (A B : CMatrix q q) :
    Continuous (conjugationTrace τ A B) :=
  (continuous_const.matrix_mul ((hτ.matrix_mul continuous_const).matrix_mul hτ.star)).matrix_trace

/-- The conjugation factor has an absolutely justified exponential moment series. -/
theorem hasSum_unitaryHaar_conjugationTrace_exp {d q : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hτ : Continuous fun g => (τ g : CMatrix q q)) (A B : CMatrix q q) :
    HasSum (fun r : ℕ =>
      (∫ g, (conjugationTrace τ A B g).re ^ r ∂unitaryHaar d) / (r.factorial : ℝ))
      (∫ g, Real.exp (conjugationTrace τ A B g).re ∂unitaryHaar d) :=
  hasSum_integral_exp_moments (unitaryHaar d) _ (Complex.continuous_re.comp (continuous_conjugationTrace τ hτ A B))

/-- The linear coefficient in that actual exponential series is evaluated by checked Schur
averaging. Higher moment coefficients remain separate representation-theoretic inputs. -/
theorem integral_unitaryHaar_conjugationTrace_re {d q : ℕ}
    (τ : Matrix.unitaryGroup (Fin d) ℂ →* Matrix.unitaryGroup (Fin q) ℂ)
    (hτ : Continuous fun g => (τ g : CMatrix q q))
    [Representation.IsIrreducible (representation τ)] (A B : CMatrix q q) :
    (∫ g, (conjugationTrace τ A B g).re ∂unitaryHaar d) =
      (Matrix.trace A * Matrix.trace B / (q : ℂ)).re := by
  have hi := (continuous_conjugationTrace τ hτ A B).integrable_of_hasCompactSupport
    (μ := unitaryHaar d) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ g, conjugationTrace τ A B g ∂unitaryHaar d).re := integral_re hi
    _ = _ := congrArg Complex.re (unitaryHaar_integral_trace_conjugation d τ hτ A B)

end
end MatrixBMDrift.CompactHaarSchur
