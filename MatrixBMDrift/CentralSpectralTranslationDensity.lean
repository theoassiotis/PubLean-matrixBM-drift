module

public import MatrixBMDrift.CentralSpectralTranslation
public import MatrixBMDrift.ConfluentAlternant
import MatrixBMDrift.ConditionedLimit

/-!
# The confluent determinant in the translated central kernel

These identities use the specified divided derivatives at every repeated
starting coordinate. No limiting statement on distinct starts is assumed.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- The zero-start coefficient in the Bessel normalization at time `t`. -/
def centralSpectralTranslationNormalization (ν : ℝ) (t : Time) (n : ℕ) : ℝ :=
  ∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val

theorem centralSpectralTranslationNormalization_pos {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (n : ℕ) :
    0 < centralSpectralTranslationNormalization ν t n := by
  apply Finset.prod_pos
  intro i _
  exact div_pos (doubleBesselZeroCoefficient_pos hν _) (pow_pos (sq_pos_of_pos ht) _)

/-- Factoring the BESQ exponential from the row jets gives the double
alternant with the original starting coordinates and time-scaled argument.
This identity includes all multiplicities in the starting row. -/
theorem centralSpectralDensity_eq_doubleAlternant {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) {x y : Row n} (hx : Monotone x) (hy : StrictMono y) :
    centralSpectralDensity ν t x y =
      Real.exp (-(∑ i, x i) / (2 * (t : ℝ))) *
        (∏ j : Fin n, (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ))^ν *
          Real.exp (-y j / (2 * (t : ℝ)))) *
        crossBlockVandermonde y ^ 2 *
        doubleAlternant (fun a z => besselSeries ν (a*z/(t : ℝ)^2)) x y := by
  let w : Fin n → ℝ := fun j =>
    (2 * (t : ℝ))⁻¹ * (y j / (t : ℝ))^ν * Real.exp (-y j / (2 * (t : ℝ)))
  let e : ℝ → ℝ := fun z => Real.exp (-z / (2 * (t : ℝ)))
  let g : Fin n → ℝ → ℝ := fun j z => besselSeries ν (z*y j/(t : ℝ)^2)
  have hp (j : Fin n) : (fun z => besqDensity ν t z (y j)) =
      fun z => e z * (w j * g j z) := by
    funext z
    unfold besqDensity
    dsimp only [e, g, w]
    rw [show -(z + y j) / (2 * (t : ℝ)) =
      -z / (2 * (t : ℝ)) + -y j / (2 * (t : ℝ)) by ring, Real.exp_add]
    ring
  have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e := by dsimp [e]; fun_prop
  have hg (j : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) :=
    (contDiff_besselSeries hν).comp (by fun_prop)
  have hjet (i j : Fin n) :
      dividedDerivative (confluenceOrder x i) (fun z => w j * g j z) (x i) =
        w j * dividedDerivative (confluenceOrder x i) (g j) (x i) := by
    unfold dividedDerivative
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  have hd := det_dividedDerivative_mul hx e (fun j z => w j * g j z) he
    (fun j => contDiff_const.mul (hg j))
  have hexp : (∏ i, e (x i)) = Real.exp (-(∑ i, x i) / (2 * (t : ℝ))) := by
    dsimp only [e]
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  rw [centralSpectralDensity]
  simp_rw [hp]
  rw [hd, hexp]
  simp_rw [hjet]
  have hW := Matrix.det_mul_row w (Matrix.of fun i j : Fin n =>
    dividedDerivative (confluenceOrder x i) (g j) (x i))
  simp only [Matrix.of_apply] at hW
  rw [hW]
  rw [doubleAlternant]
  simp only [confluenceOrder_eq_zero_of_injective hy.injective, dividedDerivative_zero]
  have hΔ : crossBlockVandermonde y ≠ 0 := (crossBlockVandermonde_pos hy).ne'
  dsimp only [w, g]
  field_simp [crossBlockVandermonde_ne_zero x, hΔ]

/-- Exact origin-to-all-start density identity, including repeated-start jets. -/
theorem centralSpectralDensity_eq_origin_mul_doubleAlternant {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) (ht : 0 < t) {x y : Row n}
    (hx : Monotone x) (hy : StrictMono y) :
    centralSpectralDensity ν t x y =
      centralSpectralDensity ν t (0 : Row n) y *
        (Real.exp (-(∑ i, x i) / (2 * (t : ℝ))) *
          doubleAlternant (fun a z => besselSeries ν (a*z/(t : ℝ)^2)) x y /
            centralSpectralTranslationNormalization ν t n) := by
  rw [centralSpectralDensity_eq_doubleAlternant hν t hx hy,
    centralSpectralDensity_zero hν t hy]
  change _ = centralSpectralTranslationNormalization ν t n * _ * _ * _
  field_simp [(centralSpectralTranslationNormalization_pos hν t ht n).ne']

/-- Inserting the origin central law and the exact time-scaled double-unitary
evaluation yields the central density at every closed starting spectrum.
Both remaining analytic inputs are displayed in full. -/
theorem centralSpectralSemigroup_hasDensityOn_of_origin_and_scaled_orbit
    {k n : ℕ} (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n)
    (hzero : HasDensityOn
      (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t (0 : Row n)))
    (horbit : ∀ y : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a*z/(t : ℝ)^2))
        x.val y.val = centralSpectralTranslationNormalization ((k - n : ℕ) : ℝ) t n *
          spectralOrbitWeight hkn ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) y) :
    HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val) := by
  let ν : ℝ := ((k - n : ℕ) : ℝ)
  have hν : 0 ≤ ν := Nat.cast_nonneg _
  let g (y : ClosedChamber n) := Real.exp (-(∑ i, x.val i) / (2 * (t : ℝ))) *
    spectralOrbitWeight hkn ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) y
  let e : ClosedChamber n → Row n := Subtype.val
  let G := Function.extend e g (fun _ => 0)
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (isClosed_closedChamber n).measurableSet
  have hg : Measurable g :=
    (measurable_spectralOrbitWeight hkn _).const_mul _
  have hG : Measurable G := he.measurable_extend hg measurable_const
  have hGe y : G (e y) = g y := he.injective.extend_apply _ _ _
  have hg0 y : 0 ≤ g y := mul_nonneg (Real.exp_nonneg _)
    (spectralOrbitWeight_pos hkn _ y).le
  have hG0 y : 0 ≤ G y := by
    by_cases h : y ∈ Set.range e
    · obtain ⟨z, rfl⟩ := h
      rw [hGe]
      exact hg0 z
    · change 0 ≤ Function.extend e g (fun _ => 0) y
      rw [Function.extend_apply' g _ _ h]
  rw [centralSpectralSemigroup_kernel_withDensity_origin_trace hkn t ht x]
  change HasDensityOn ((((centralSpectralSemigroup hkn).kernel t
    (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))).withDensity
      (fun y => ENNReal.ofReal (g y))).map e) _ _ _
  simp_rw [← hGe]
  rw [map_withDensity_comp _ e he.measurable _ hG.ennreal_ofReal]
  apply (hzero.withDensity_mul hG hG0).congr_ae
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  let z : ClosedChamber n := ⟨y, ⟨fun i => (hy.1 i).le, hy.2.monotone⟩⟩
  change centralSpectralDensity ν t (0 : Row n) (e z) * G (e z) =
    centralSpectralDensity ν t x.val (e z)
  rw [hGe, centralSpectralDensity_eq_origin_mul_doubleAlternant hν t ht x.property.2 hy.2,
    horbit z]
  dsimp only [g]
  rw [mul_div_assoc, mul_div_cancel_left₀ _
    (centralSpectralTranslationNormalization_pos hν t ht n).ne']

end
end MatrixBMDrift
