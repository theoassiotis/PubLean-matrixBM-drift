module

public import MatrixBMDrift.UnitaryHaar
public import CauchyMoments.CayleyHaar
public import CauchyMoments.WeylIntegration
public import CauchyMoments.CircularEigenangles












@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MatrixBMDrift.UnitaryWeyl
open CauchyMoments

/-- Conjugacy invariance on the actual matrix unitary group. -/
def IsClassFunction {n : ℕ} {E : Type*}
    (f : Matrix.unitaryGroup (Fin n) ℂ → E) : Prop :=
  ∀ U V, f (U * V * star U) = f V

/-- The actual Cayley map sends the normalized endpoint Hermitian density to
our independently defined normalized Haar probability. -/
theorem measurePreserving_cayley (n : ℕ) :
    MeasurePreserving hermitianCayley (hermitianCauchyBaseMeasure n) (unitaryHaar n) :=
  measurePreserving_hermitianCayley_haar n (unitaryHaar n)

/-- Nonnegative Haar integration in the actual full-measure Cayley chart. -/
theorem lintegral_cayley (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f U ∂unitaryHaar n) =
      ∫⁻ H, ENNReal.ofReal (hermitianCauchyBaseDensity n H) * f (hermitianCayley H)
        ∂hermitianEntryMeasure n :=
  lintegral_haarProbability_cayley n (unitaryHaar n) f hf

/-- The weighted Cayley pullback of a class function is a Hermitian class function. -/
theorem classFunction_weighted_cayley {n : ℕ}
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ≥0∞) (hclass : IsClassFunction f) :
    HermitianClassFunction (fun H =>
      ENNReal.ofReal (hermitianCauchyBaseDensity n H) * f (hermitianCayley H)) := by
  intro U H
  dsimp only
  rw [hermitianCauchyBaseDensity_conjugate, hermitianCayley_conjugate, hclass U]

/-- Unitary Weyl integration in labeled real Cayley coordinates. No spectral
formula, normalizer, or Jacobian remains as a premise. -/
theorem lintegral_eq_cayley_spectral (n : ℕ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℝ≥0∞) (hf : Measurable f)
    (hclass : IsClassFunction f) :
    (∫⁻ U, f U ∂unitaryHaar n) =
      ENNReal.ofReal (cauchyWeylAngularConstant n) *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((eigenvalueVandermonde x)^2) *
          (ENNReal.ofReal (hermitianCauchyBaseDensity n (hermitianDiagonal x)) *
            f (hermitianCayley (hermitianDiagonal x))) := by
  rw [lintegral_cayley n f hf]
  exact lintegral_hermitianEntryMeasure_eq_spectral n _
    (((continuous_hermitianCauchyBaseDensity n).measurable.ennreal_ofReal).mul
      (hf.comp (continuous_hermitianCayley n).measurable))
    (classFunction_weighted_cayley f hclass)

end MatrixBMDrift.UnitaryWeyl
