module
public import MatrixBMDrift.UnitaryWeylCayley
public import MatrixBMDrift.UnitaryPolynomialRepresentationInterpolation
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Actual scalar Haar probability and torus monomial orthogonality -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators
namespace MatrixBMDrift.UnitaryWeyl

instance compactSpace_complexUnitary : CompactSpace (unitary ℂ) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_unitary (R := ℂ))
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right,
    CStarRing.norm_of_mem_unitary hz] using (le_refl (1 : ℝ))

/-- Normalized scalar Haar probability, on actual complex unitary scalars. -/
def scalarHaar : Measure (unitary ℂ) := Measure.haarMeasure ⊤
deriving Measure.IsHaarMeasure

instance scalarHaar_isProbabilityMeasure : IsProbabilityMeasure scalarHaar :=
  ⟨Measure.haarMeasure_self⟩

/-- Independent normalized scalar Haar variables. -/
def torusHaar (n : ℕ) : Measure (Fin n → unitary ℂ) := Measure.pi (fun _ => scalarHaar)
deriving IsProbabilityMeasure

/-- A monomial in the actual unitary scalar coordinates. -/
def torusMonomial {n : ℕ} (a : Fin n → ℕ) (z : Fin n → unitary ℂ) : ℂ :=
  ∏ i, (z i : ℂ)^(a i)

theorem continuous_torusMonomial {n : ℕ} (a : Fin n → ℕ) :
    Continuous (torusMonomial a) := by
  unfold torusMonomial
  exact continuous_finsetProd _ (fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).pow _)

theorem integrable_torusMonomial_mul_star {n : ℕ} (a b : Fin n → ℕ) :
    Integrable (fun z => torusMonomial a z * star (torusMonomial b z)) (torusHaar n) :=
  ((continuous_torusMonomial a).mul (continuous_torusMonomial b).star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma scalar_pow_mul_star_pow_self (m : ℕ) (z : unitary ℂ) :
    (z : ℂ)^m * star ((z : ℂ)^m) = 1 := by
  rw [star_pow, ← mul_pow]
  simp only [← Unitary.coe_star, Unitary.coe_mul_star_self, one_pow]

/-- Exact scalar monomial orthogonality for normalized Haar probability. -/
theorem integral_scalar_pow_mul_star_pow (m n : ℕ) :
    (∫ z : unitary ℂ, (z : ℂ)^m * star ((z : ℂ)^n) ∂scalarHaar) =
      if m = n then 1 else 0 := by
  classical
  by_cases hmn : m = n
  · subst n
    simp only [scalar_pow_mul_star_pow_self, integral_const, probReal_univ, one_smul,
      ↓reduceIte]
  · rw [ite_eq_right hmn]
    let I : ℂ := ∫ z : unitary ℂ, (z : ℂ)^m * star ((z : ℂ)^n) ∂scalarHaar
    change I = 0
    by_contra hI
    have hz (z : unitary ℂ) : (z : ℂ)^m * star ((z : ℂ)^n) = 1 := by
      have h := integral_mul_left_eq_self (μ := scalarHaar)
        (fun w : unitary ℂ => (w : ℂ)^m * star ((w : ℂ)^n)) z
      have he : (fun w : unitary ℂ => ((z * w : unitary ℂ) : ℂ)^m *
          star (((z * w : unitary ℂ) : ℂ)^n)) =
          (fun w : unitary ℂ => ((z : ℂ)^m * star ((z : ℂ)^n)) *
            ((w : ℂ)^m * star ((w : ℂ)^n))) := by
        funext w
        simp only [Submonoid.coe_mul, mul_pow, star_mul]
        ring
      rw [he, integral_const_mul] at h
      change (_ : ℂ) * I = I at h
      exact (mul_right_cancel₀ hI (h.trans (one_mul I).symm))
    have hp : (X^m - X^n : Polynomial ℂ) = 0 :=
      UnitaryPolynomialRepresentation.polynomial_eq_zero_of_unit_circle _ (by
        intro z hz'
        let u := CauchyMoments.scalarUnitaryOfNormSq z hz'
        have h := congrArg (fun w : ℂ => w * z^n) (hz u)
        change z^m * star (z^n) * z^n = 1 * z^n at h
        have hs : star (z^n) * z^n = 1 := by
          exact (mul_comm _ _).trans (scalar_pow_mul_star_pow_self n u)
        simp only [mul_assoc, hs, mul_one, one_mul] at h
        simpa using sub_eq_zero.mpr h)
    have hx : (X^m : Polynomial ℂ) = X^n := sub_eq_zero.mp hp
    exact hmn (by simpa using congrArg Polynomial.natDegree hx)

/-- Monomials are orthonormal under independent actual scalar Haar coordinates. -/
theorem integral_torusMonomial_mul_star {n : ℕ} (a b : Fin n → ℕ) :
    (∫ z, torusMonomial a z * star (torusMonomial b z) ∂torusHaar n) =
      if a = b then 1 else 0 := by
  classical
  have he : (fun z : Fin n → unitary ℂ => torusMonomial a z * star (torusMonomial b z)) =
      (fun z => ∏ i, (z i : ℂ)^(a i) * star ((z i : ℂ)^(b i))) := by
    funext z
    simp only [torusMonomial, star_prod, Finset.prod_mul_distrib]
  rw [he, torusHaar]
  rw [integral_fintype_prod_eq_prod (fun i (z : unitary ℂ) =>
    (z : ℂ)^(a i) * star ((z : ℂ)^(b i)))]
  simp only [integral_scalar_pow_mul_star_pow]
  by_cases hab : a = b
  · simp [hab]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end MatrixBMDrift.UnitaryWeyl
