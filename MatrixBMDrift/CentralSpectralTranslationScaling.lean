module

public import MatrixBMDrift.CentralSpectralTranslationDensity

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

theorem dividedDerivative_comp_const_mul {r : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (c z : ℝ) :
    dividedDerivative r (fun a => f (c*a)) z =
      c^r * dividedDerivative r f (c*z) := by
  unfold dividedDerivative
  rw [congrFun (iteratedDeriv_comp_const_mul
    (hf.of_le (by exact_mod_cast le_top)) c) z]
  ring

theorem confluenceOrder_const_mul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x : Row n) (i : Fin n) :
    confluenceOrder (fun j => c*x j) i = confluenceOrder x i := by
  classical
  simp only [confluenceOrder, mul_right_inj' hc]

/-- Scalar change of the nodes in the confluent Vandermonde, with the row-jet
factors retained explicitly. This avoids counting equal-coordinate pairs. -/
theorem crossBlockVandermonde_const_mul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Row n) :
    (∏ i, c ^ confluenceOrder x i) * crossBlockVandermonde (fun i => c*x i) =
      (∏ j : Fin n, c^j.val) * crossBlockVandermonde x := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dividedDerivative (confluenceOrder x i) (fun a => (c*a)^j.val) (x i)
  have hleft : A.det = (∏ i, c ^ confluenceOrder x i) *
      crossBlockVandermonde (fun i => c*x i) := by
    have hjet (i j : Fin n) : A i j = c^confluenceOrder x i *
        dividedDerivative (confluenceOrder (fun i => c*x i) i)
          (fun a => a^j.val) (c*x i) := by
      dsimp only [A, Matrix.of_apply]
      rw [confluenceOrder_const_mul hc]
      exact dividedDerivative_comp_const_mul (f := fun a => a^j.val) (by fun_prop) c (x i)
    have he : A = Matrix.of (fun i j : Fin n => c^confluenceOrder x i *
        (Matrix.of fun i j : Fin n => dividedDerivative (confluenceOrder (fun i => c*x i) i)
          (fun a => a^j.val) (c*x i)) i j) := by ext; apply hjet
    rw [he, Matrix.det_mul_column, det_dividedDerivative_monomials]
  have hright : A.det = (∏ j : Fin n, c^j.val) * crossBlockVandermonde x := by
    have hjet (i j : Fin n) : A i j = c^j.val *
        dividedDerivative (confluenceOrder x i) (fun a => a^j.val) (x i) := by
      dsimp only [A, Matrix.of_apply]
      simp_rw [mul_pow]
      unfold dividedDerivative
      rw [iteratedDeriv_const_mul_field, mul_div_assoc]
    have he : A = Matrix.of (fun i j : Fin n => c^j.val *
        (Matrix.of fun i j : Fin n => dividedDerivative (confluenceOrder x i)
          (fun a => a^j.val) (x i)) i j) := by ext; apply hjet
    rw [he, Matrix.det_mul_row, det_dividedDerivative_monomials]
  exact hleft.symm.trans hright

/-- A dilation in the first argument of a double alternant has the same
degree at repeated nodes as at distinct nodes. -/
theorem doubleAlternant_comp_const_mul_left {n : ℕ} (f : ℝ → ℝ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (x y : Row n)
    (hf : ∀ j : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a => dividedDerivative (confluenceOrder y j) (f a) (y j))) :
    doubleAlternant (fun a z => f (c*a) z) x y =
      (∏ j : Fin n, c^j.val) * doubleAlternant f (fun i => c*x i) y := by
  have hjet (i j : Fin n) :
      dividedDerivative (confluenceOrder x i)
        (fun a => dividedDerivative (confluenceOrder y j) (f (c*a)) (y j)) (x i) =
      c^confluenceOrder x i * dividedDerivative (confluenceOrder (fun i => c*x i) i)
        (fun a => dividedDerivative (confluenceOrder y j) (f a) (y j)) (c*x i) := by
    rw [confluenceOrder_const_mul hc, dividedDerivative_comp_const_mul (hf j)]
  rw [doubleAlternant, doubleAlternant]
  simp_rw [hjet]
  have hdet := Matrix.det_mul_column (fun i => c^confluenceOrder x i)
    (Matrix.of fun i j : Fin n => dividedDerivative (confluenceOrder (fun i => c*x i) i)
      (fun a => dividedDerivative (confluenceOrder y j) (f a) (y j)) (c*x i))
  simp only [Matrix.of_apply] at hdet
  rw [hdet]
  have hV := crossBlockVandermonde_const_mul hc x
  field_simp [crossBlockVandermonde_ne_zero x,
    crossBlockVandermonde_ne_zero y, crossBlockVandermonde_ne_zero (fun i => c*x i)]
  convert congrArg (fun z => (Matrix.of fun i j : Fin n =>
    dividedDerivative (confluenceOrder (fun i => c*x i) i)
      (fun a => dividedDerivative (confluenceOrder y j) (f a) (y j)) (c*x i)).det * z) hV
    using 1 <;> ring

/-- A differentiated Bessel column is smooth in its spectral parameter. -/
theorem contDiff_dividedDerivative_besselSeries_mul {ν : ℝ} (hν : 0 ≤ ν)
    (z : ℝ) (r : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a => dividedDerivative r (fun y => besselSeries ν (a*y)) z) := by
  have hjet (a : ℝ) : dividedDerivative r (fun y => besselSeries ν (a*y)) z =
      (a/2)^r * besselSeries (ν+r) (a*z) / (r.factorial : ℝ) := by
    have hfun : (fun y => besselSeries ν (a*y)) = besselPhi ν (a/2) := by
      funext y
      unfold besselPhi
      congr 1
      ring
    rw [hfun, dividedDerivative, iteratedDeriv_besselPhi hν]
    unfold besselPhi
    rw [show 2 * (a/2) * z = a*z by ring]
  simp_rw [hjet]
  exact ((by fun_prop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : ℝ => (a/2)^r)).mul
    ((contDiff_besselSeries (show 0 ≤ ν+(r : ℝ) by positivity)).comp
      (by fun_prop))).div_const _

theorem doubleAlternant_besselSeries_time_scale {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x y : Row n) :
    doubleAlternant (fun a z => besselSeries ν (a*z/(t : ℝ)^2)) x y =
      (∏ j : Fin n, ((t : ℝ)^2)⁻¹ ^ j.val) *
        doubleAlternant (fun a z => besselSeries ν (a*z))
          (fun i => ((t : ℝ)^2)⁻¹ * x i) y := by
  have hc : ((t : ℝ)^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (ne_of_gt ht))
  have he : (fun a z : ℝ => besselSeries ν (a*z/(t : ℝ)^2)) =
      fun a z => besselSeries ν ((((t : ℝ)^2)⁻¹ * a)*z) := by
    funext a z
    congr 1
    ring
  rw [he]
  exact doubleAlternant_comp_const_mul_left (fun a z => besselSeries ν (a*z)) hc x y
    (fun j => contDiff_dividedDerivative_besselSeries_mul hν (y j) _)

theorem centralSpectralTranslationNormalization_eq_time_scale (ν : ℝ) (t : Time) (n : ℕ) :
    centralSpectralTranslationNormalization ν t n =
      (∏ j : Fin n, ((t : ℝ)^2)⁻¹ ^ j.val) *
        (∏ j : Fin n, doubleBesselZeroCoefficient ν j.val) := by
  unfold centralSpectralTranslationNormalization
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [inv_pow]
  ring

/-- Gram matrices scale quadratically under real multiplication. -/
theorem gram_real_smul_val {k n : ℕ} (r : ℝ) (A : CMatrix k n) :
    (gram (r • A)).val = r^2 • (gram A).val := by
  simp only [gram, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, pow_two]

def centralSpectralScaledRow {n : ℕ} (t : Time) (x : ClosedChamber n) : ClosedChamber n :=
  ⟨fun i => ((t : ℝ)^2)⁻¹ * x.val i,
    ⟨fun i => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (x.property.1 i),
      fun _ _ hij => mul_le_mul_of_nonneg_left (x.property.2 hij)
        (inv_nonneg.mpr (sq_nonneg _))⟩⟩

theorem ascendingEigenvalues_scaled_gramSection {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (x : ClosedChamber n) :
    ascendingEigenvalues (gram ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x))) =
      centralSpectralScaledRow t x := by
  have hG : gram ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) =
      spectralDiagonal (centralSpectralScaledRow t x) := by
    apply Subtype.ext
    rw [gram_real_smul_val, gram_gramSection]
    ext i j
    simp only [spectralDiagonal, centralSpectralScaledRow, Matrix.smul_apply,
      Matrix.diagonal_apply, inv_pow]
    split_ifs <;> simp_all
  rw [hG, ascendingEigenvalues_spectralDiagonal]

/-- The usual unscaled double-unitary evaluation implies exactly the scaled
evaluation needed by the Gaussian translation, including every multiplicity. -/
theorem scaled_spectralOrbit_evaluation_of_evaluation {k n : ℕ} (hkn : n ≤ k)
    (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (horbit : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val =
          (∏ j : Fin n, doubleBesselZeroCoefficient ((k - n : ℕ) : ℝ) j.val) *
            spectralOrbitWeight hkn M y) (y : ClosedChamber n) :
    doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z/(t : ℝ)^2))
      x.val y.val = centralSpectralTranslationNormalization ((k - n : ℕ) : ℝ) t n *
        spectralOrbitWeight hkn ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) y := by
  rw [doubleAlternant_besselSeries_time_scale (Nat.cast_nonneg _) t ht,
    centralSpectralTranslationNormalization_eq_time_scale]
  have hs := horbit ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) y
  rw [ascendingEigenvalues_scaled_gramSection] at hs
  change _ * doubleAlternant _ (centralSpectralScaledRow t x).val y.val = _
  rw [hs, mul_assoc]

/-- The only analytic inputs for all central spectral transitions are the
origin spectral law and the standard double-unitary Bessel evaluation. -/
theorem centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hzero : HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t (0 : Row n)))
    (horbit : ∀ (M : CMatrix k n) (y : ClosedChamber n),
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val =
          (∏ j : Fin n, doubleBesselZeroCoefficient ((k - n : ℕ) : ℝ) j.val) *
            spectralOrbitWeight hkn M y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) :=
  centralSpectralSemigroup_hasDensityOn_of_origin_and_scaled_orbit hkn t ht x hzero
    (scaled_spectralOrbit_evaluation_of_evaluation hkn t ht x horbit)

/-- The value at the zero endpoint forces the exact double-unitary constant.
Thus an evaluation with an unspecified constant suffices for all transitions. -/
theorem spectralOrbit_evaluation_constant_eq {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) {c : ℝ}
    (hformula : ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    c = ∏ j : Fin n, doubleBesselZeroCoefficient ((k - n : ℕ) : ℝ) j.val := by
  have h := hformula (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))
  rw [spectralOrbitWeight_zero, mul_one, ascendingEigenvalues_zero_for_normalization,
    doubleAlternant_besselSeries_zero_right (Nat.cast_nonneg _)] at h
  exact h.symm

/-- The central density consumer with exactly the orbital-evaluation interface
already used by the full spectral Doob-transform theorem. -/
theorem centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit_evaluations
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hzero : HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t (0 : Row n)))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) := by
  apply centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit hkn t ht x hzero
  intro M y
  obtain ⟨c, _, hc⟩ := horbit M
  simpa only [spectralOrbit_evaluation_constant_eq hkn M hc] using hc y

/-- Theorem 1.1 reduced along the Gaussian-translation route to the origin
central law, the double-unitary evaluation, and positive-time interiority. -/
theorem theorem11_of_origin_spectral_law_orbit_and_interiority
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hzero : ∀ (t : Time), 0 < t → HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t (0 : Row n)))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z))
        (ascendingEigenvalues (gram M)).val y.val = c * spectralOrbitWeight hkn M y)
    (hinterior : ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
      IsComplexMatrixBrownian P B → ∀ᵐ ω ∂P, ∀ t : Time, 0 < t →
        (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n) :
    theorem11Statement k n (Ω := Ω) :=
  theorem11_of_spectral_evaluations_and_interiority hkn
    (fun t ht x => centralSpectralSemigroup_hasDensityOn_of_origin_and_orbit_evaluations
      hkn t ht x (hzero t ht) horbit) horbit hinterior

end
end MatrixBMDrift
