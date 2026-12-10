module

public import MatrixBMDrift.BesqVandermondeMoments
public import MatrixBMDrift.ConditionedLimit
public import MatrixBMDrift.ConditionedSpectral
public import MatrixBMDrift.BesqDeterminantPositivity

/-! Ordered Andréief and polynomial moments prove harmonicity of the
Vandermonde for the ordinary BESQ Karlin--McGregor determinant. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

/-- The monomial moment matrix has the original Vandermonde determinant. -/
theorem det_besqDensity_monomial_integrals {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Row n) (hx : ∀ i, 0 ≤ x i) :
    (Matrix.of fun i (j : Fin n) =>
      ∫ y in Ioi (0 : ℝ), besqDensity ν t (x i) y * y^j.val).det =
      InterlacingDiffusions.vandermonde x := by
  simp_rw [integral_besqDensity_monomial hν (hx _) t ht]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j : Fin n => besqMomentPolynomial (ν + 1) (2 * (t : ℝ)) j.val)
    (fun j => besqMomentPolynomial_natDegree _ _ _)
    (fun j => besqMomentPolynomial_monic _ _ _)).symm

/-- The product of the BESQ determinant and Vandermonde is absolutely
integrable on the positive ordered chamber. -/
theorem integrableOn_besqDensity_det_mul_vandermonde {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Row n) (hx : ∀ i, 0 ≤ x i) :
    IntegrableOn (fun y : Row n =>
      (Matrix.of fun i j => besqDensity ν t (x i) (y j)).det *
        InterlacingDiffusions.vandermonde y) (positiveChamber n) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hInt (i j : Fin n) : Integrable (fun y => besqDensity ν t (x i) y * y^j.val) μ :=
    integrableOn_besqDensity_monomial hν (hx i) t ht j.val
  have hI := InterlacingDiffusions.integrableOn_ordered_andreief μ
    (fun i => besqDensity ν t (x i)) (fun j y => y^j.val) hInt
  have hMeas : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (positiveChamber n) :=
    restrict_pi_orderedIn (Ioi (0 : ℝ)) n
  change Integrable _ ((Measure.pi (fun _ : Fin n => μ)).restrict
    (InterlacingDiffusions.strictChamber n)) at hI
  rw [hMeas] at hI
  have hV (y : Row n) : (Matrix.of fun i (j : Fin n) => y j ^ i.val).det =
      InterlacingDiffusions.vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simpa only [hV, IntegrableOn] using hI

/-- The exact ordered-chamber harmonicity identity. The scalar kernel is the
literal equation (2), and no scalar moment or determinant integral is assumed. -/
theorem integral_besqDensity_det_mul_vandermonde {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (x : Row n) (hx : ∀ i, 0 ≤ x i) :
    (∫ y in positiveChamber n,
      (Matrix.of fun i j => besqDensity ν t (x i) (y j)).det *
        InterlacingDiffusions.vandermonde y) =
      InterlacingDiffusions.vandermonde x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hInt (i j : Fin n) : Integrable (fun y => besqDensity ν t (x i) y * y^j.val) μ :=
    integrableOn_besqDensity_monomial hν (hx i) t ht j.val
  have hE := InterlacingDiffusions.integral_ordered_andreief μ
    (fun i => besqDensity ν t (x i)) (fun j y => y^j.val) hInt
  have hMeas : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (positiveChamber n) :=
    restrict_pi_orderedIn (Ioi (0 : ℝ)) n
  rw [hMeas] at hE
  have hV (y : Row n) : (Matrix.of fun i (j : Fin n) => y j ^ i.val).det =
      InterlacingDiffusions.vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hV] at hE
  exact hE.trans (det_besqDensity_monomial_integrals hν t ht x hx)

/-- On distinct rows the source's cross-block convention is the ordinary
Vandermonde. The distinction at repeated rows is retained. -/
theorem crossBlockVandermonde_eq_vandermonde_of_injective {n : ℕ} {x : Row n}
    (hx : Function.Injective x) :
    crossBlockVandermonde x = InterlacingDiffusions.vandermonde x := by
  classical
  rw [crossBlockVandermonde, InterlacingDiffusions.vandermonde_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  constructor
  · exact And.left
  · intro hij
    exact ⟨hij, fun he => hij.ne (hx he)⟩

/-- The interior central spectral formula is the conservative Vandermonde
transform of the ordinary BESQ determinant. -/
theorem centralSpectralDensity_eq_vandermonde_ratio {n : ℕ} (ν : ℝ) (t : Time)
    {x y : Row n} (hx : StrictMono x) (hy : StrictMono y) :
    centralSpectralDensity ν t x y =
      ((Matrix.of fun i j => besqDensity ν t (x i) (y j)).det *
        InterlacingDiffusions.vandermonde y) / InterlacingDiffusions.vandermonde x := by
  rw [centralSpectralDensity_of_strictMono ν t hx,
    crossBlockVandermonde_eq_vandermonde_of_injective hx.injective,
    crossBlockVandermonde_eq_vandermonde_of_injective hy.injective, mul_comm]

private theorem centralSpectralDensity_ae_ratio {n : ℕ} (ν : ℝ) (t : Time)
    {x : Row n} (hx : StrictMono x) :
    centralSpectralDensity ν t x =ᵐ[volume.restrict (positiveChamber n)]
      (fun y => ((Matrix.of fun i j => besqDensity ν t (x i) (y j)).det *
        InterlacingDiffusions.vandermonde y) / InterlacingDiffusions.vandermonde x) := by
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  exact centralSpectralDensity_eq_vandermonde_ratio ν t hx hy.2

/-- Absolute integrability of the source's central density on the chamber. -/
theorem integrableOn_centralSpectralDensity_of_strictMono {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) {x : Row n} (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    IntegrableOn (centralSpectralDensity ν t x) (positiveChamber n) :=
  ((integrableOn_besqDensity_det_mul_vandermonde hν t ht x hx0).div_const _).congr
    (centralSpectralDensity_ae_ratio ν t hx).symm

/-- Unit total mass for equation (1), for distinct nonnegative initial spectra.
This includes a zero first coordinate and requires no matrix spectral law. -/
theorem integral_centralSpectralDensity_eq_one_of_strictMono {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) {x : Row n} (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    (∫ y in positiveChamber n, centralSpectralDensity ν t x y) = 1 := by
  rw [integral_congr_ae (centralSpectralDensity_ae_ratio ν t hx), integral_div,
    integral_besqDensity_det_mul_vandermonde hν t ht x hx0,
    div_self (InterlacingDiffusions.vandermonde_pos hx).ne']

/-- The literal central spectral density defines a probability measure on the
positive ordered chamber from every distinct nonnegative starting row. -/
theorem isProbabilityMeasure_centralSpectralDensity_of_strictMono {n : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (t : Time) (ht : 0 < t) {x : Row n}
    (hx : StrictMono x) (hx0 : ∀ i, 0 ≤ x i) :
    IsProbabilityMeasure (densityOn volume (positiveChamber n) (centralSpectralDensity ν t x)) where
  measure_univ := by
    rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_centralSpectralDensity_of_strictMono hν t ht hx hx0),
      integral_centralSpectralDensity_eq_one_of_strictMono hν t ht hx hx0]
    · simp
    · filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
      rw [centralSpectralDensity_eq_vandermonde_ratio ν t hx hy.2]
      exact (div_pos (mul_pos
        (det_besqDensity_pos_of_nonneg_start hν t ht x y hx hy.2 hx0 hy.1)
        (InterlacingDiffusions.vandermonde_pos hy.2))
        (InterlacingDiffusions.vandermonde_pos hx)).le

end MatrixBMDrift
