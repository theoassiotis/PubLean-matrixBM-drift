module

public import MatrixBMDrift.GramSection
public import MatrixBMDrift.GramUnitaryOrbit
public import MatrixBMDrift.UnitaryHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set









@[expose] public section

open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal Matrix ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- The exponential integrand on the actual ambient unitary group. -/
def unitaryOrbitExponential {k n : ℕ} (M A : CMatrix k n)
    (U : Matrix.unitaryGroup (Fin k) ℂ) : ℝ :=
  Real.exp ((Mᴴ * ((U : CMatrix k k) * A)).trace).re

/-- Averaging a matrix exponential over its left unitary orbit. -/
def unitaryOrbitWeight {k n : ℕ} (M A : CMatrix k n) : ℝ :=
  ∫ U, unitaryOrbitExponential M A U ∂unitaryHaar k

/-- The actual orbital exponential weight on the full PSD state space. -/
def gramOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) : ℝ :=
  unitaryOrbitWeight M (gramSection hkn X)

theorem continuous_unitaryOrbitExponential {k n : ℕ} (M A : CMatrix k n) :
    Continuous (unitaryOrbitExponential M A) := by
  unfold unitaryOrbitExponential Matrix.trace
  fun_prop

theorem integrable_unitaryOrbitExponential {k n : ℕ} (M A : CMatrix k n) :
    Integrable (unitaryOrbitExponential M A) (unitaryHaar k) := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    (ContinuousOn.integrableOn_compact isCompact_univ
      (continuous_unitaryOrbitExponential M A).continuousOn :
      IntegrableOn (unitaryOrbitExponential M A) Set.univ (unitaryHaar k))

theorem unitaryOrbitWeight_pos {k n : ℕ} (M A : CMatrix k n) :
    0 < unitaryOrbitWeight M A :=
  integral_exp_pos (integrable_unitaryOrbitExponential M A)

theorem continuous_unitaryOrbitWeight {k n : ℕ} (M : CMatrix k n) :
    Continuous (unitaryOrbitWeight M) := by
  have : LocallyCompactSpace (CMatrix k n) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin n → ℂ))
  have : FirstCountableTopology (CMatrix k n) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin n → ℂ))
  have hc : Continuous (Function.uncurry (fun A => unitaryOrbitExponential M A)) := by
    unfold Function.uncurry unitaryOrbitExponential Matrix.trace
    fun_prop
  change Continuous (fun A => ∫ U, unitaryOrbitExponential M A U ∂unitaryHaar k)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := unitaryHaar k) hc isCompact_univ)

theorem continuous_gramOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Continuous (gramOrbitWeight hkn M) :=
  (continuous_unitaryOrbitWeight M).comp (continuous_gramSection hkn)

@[fun_prop]
theorem measurable_gramOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Measurable (gramOrbitWeight hkn M) :=
  (continuous_gramOrbitWeight hkn M).measurable

theorem gramOrbitWeight_pos {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    0 < gramOrbitWeight hkn M X :=
  unitaryOrbitWeight_pos M (gramSection hkn X)

/-- Haar right invariance makes the average independent of the chosen
matrix representative of a Gram fibre. -/
theorem unitaryOrbitWeight_eq_of_gram_eq {k n : ℕ} (M : CMatrix k n)
    {A B : CMatrix k n} (h : Aᴴ * A = Bᴴ * B) :
    unitaryOrbitWeight M A = unitaryOrbitWeight M B := by
  obtain ⟨R, hR⟩ := exists_unitaryGroup_mul_eq_of_gram_eq h
  rw [← hR]
  unfold unitaryOrbitWeight
  have he (U : Matrix.unitaryGroup (Fin k) ℂ) :
      unitaryOrbitExponential M ((R : CMatrix k k) * A) U =
        unitaryOrbitExponential M A (U * R) := by
    unfold unitaryOrbitExponential
    congr 3
    change Mᴴ * ((U : CMatrix k k) * ((R : CMatrix k k) * A)) =
      Mᴴ * (((U : CMatrix k k) * (R : CMatrix k k)) * A)
    rw [Matrix.mul_assoc]
  simp_rw [he]
  exact (integral_unitaryHaar_mul_right k R (unitaryOrbitExponential M A)).symm

/-- At an actual Gram matrix, one may use the original rectangular matrix
inside the orbital integral. -/
theorem gramOrbitWeight_gram {k n : ℕ} (hkn : n ≤ k) (M A : CMatrix k n) :
    gramOrbitWeight hkn M (gram A) = unitaryOrbitWeight M A := by
  apply unitaryOrbitWeight_eq_of_gram_eq
  exact congrArg Subtype.val (gram_gramSection hkn (gram A))

@[simp]
theorem unitaryOrbitWeight_zero {k n : ℕ} (M : CMatrix k n) :
    unitaryOrbitWeight M 0 = 1 := by
  simp [unitaryOrbitWeight, unitaryOrbitExponential]

@[simp]
theorem gramOrbitWeight_zero {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    gramOrbitWeight hkn M ⟨0, Matrix.PosSemidef.zero⟩ = 1 := by
  have hzero : (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) = gram (0 : CMatrix k n) := by
    apply Subtype.ext
    simp [gram]
  rw [hzero, gramOrbitWeight_gram, unitaryOrbitWeight_zero]

/-- The Bochner orbital weight agrees exactly with the nonnegative density
integral used in the likelihood calculation. -/
theorem ofReal_unitaryOrbitWeight {k n : ℕ} (M A : CMatrix k n) :
    ENNReal.ofReal (unitaryOrbitWeight M A) =
      ∫⁻ U, ENNReal.ofReal (unitaryOrbitExponential M A U) ∂unitaryHaar k :=
  ofReal_integral_eq_lintegral_ofReal (integrable_unitaryOrbitExponential M A)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem ofReal_gramOrbitWeight {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (X : PSDMatrix n) :
    ENNReal.ofReal (gramOrbitWeight hkn M X) =
      ∫⁻ U, ENNReal.ofReal
        (Real.exp ((Mᴴ * ((U : CMatrix k k) * gramSection hkn X)).trace).re) ∂unitaryHaar k :=
  ofReal_unitaryOrbitWeight M (gramSection hkn X)

end
end MatrixBMDrift
