module

public import MatrixBMDrift.BesqVandermonde
public import MatrixBMDrift.BesselEntranceNormalization

/-! Gamma Hankel determinants and exact mass of the confluent BESQ entrance
at the zero spectrum, via ordered Andréief. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal Topology BigOperators

namespace MatrixBMDrift

private theorem gamma_shift_nat {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) = (ascPochhammer ℝ m).eval a * Real.Gamma a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : a + (m : ℝ) ≠ 0),
      ih, ascPochhammer_succ_eval]
    ring

private theorem integrableOn_gamma_monomial {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℕ) :
    IntegrableOn (fun y => gammaPDFReal a r y * y^m) (Ioi (0 : ℝ)) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun y => gammaPDFReal a r y * y^m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (gammaPDFReal_nonneg ha hr y) (pow_nonneg hy.le m)
  refine ⟨((measurable_gammaPDFReal a r).mul (measurable_id.pow_const m)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hn]
  have he : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r y * y^m)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^m) * gammaPDF a r y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg hy.le m)]
    rfl
  rw [he, lintegral_gammaPDF_moment ha hr]
  exact ENNReal.ofReal_lt_top

private theorem integral_gamma_monomial {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (m : ℕ) :
    (∫ y in Ioi (0 : ℝ), gammaPDFReal a r y * y^m) =
      Real.Gamma (a + m) / (Real.Gamma a * r^m) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun y => gammaPDFReal a r y * y^m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (gammaPDFReal_nonneg ha hr y) (pow_nonneg hy.le m)
  rw [integral_eq_lintegral_of_nonneg_ae hn (integrableOn_gamma_monomial ha hr m).aestronglyMeasurable]
  have he : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r y * y^m)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y^m) * gammaPDF a r y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [mul_comm, ENNReal.ofReal_mul (pow_nonneg hy.le m)]
    rfl
  rw [he, lintegral_gammaPDF_moment ha hr, ENNReal.toReal_ofReal (by positivity)]

private theorem vandermonde_shifted_naturals (n : ℕ) (a : ℝ) :
    InterlacingDiffusions.vandermonde (fun i : Fin n => a + (i.val : ℝ)) =
      ∏ i : Fin n, (i.val.factorial : ℝ) := by
  have he : (fun i : Fin n => a + (i.val : ℝ)) = fun i : Fin n => (i.val : ℝ) + a := by
    funext i
    ring
  rw [he, InterlacingDiffusions.vandermonde, Matrix.det_vandermonde_add]
  cases n with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    have hp : (∏ i : Fin (n+1), i.val.factorial) = n.superFactorial := by
      simpa only [Fin.prod_univ_eq_prod_range] using Nat.prod_range_succ_factorial n
    exact_mod_cast hp.symm

/-- The exact ordered gamma-Vandermonde normalization, per polynomial degree. -/
def gammaVandermondeNormalizer (a r : ℝ) (n : ℕ) : ℝ :=
  ∏ i : Fin n, ((i.val.factorial : ℝ) * Real.Gamma (a + i.val) /
    (Real.Gamma a * r^(2*i.val)))

theorem gammaVandermondeNormalizer_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    0 < gammaVandermondeNormalizer a r n := by
  unfold gammaVandermondeNormalizer
  exact Finset.prod_pos fun i _ => by positivity

/-- The gamma Hankel moment determinant is evaluated by monic rising
factorials; all scalar moments and their convergence are checked. -/
theorem det_gamma_monomial_integrals {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    (Matrix.of fun (i j : Fin n) =>
      ∫ y in Ioi (0 : ℝ), gammaPDFReal a r y * y^(i.val+j.val)).det =
      gammaVandermondeNormalizer a r n := by
  let C (i : Fin n) := Real.Gamma (a + i.val) / (Real.Gamma a * r^i.val)
  let D (j : Fin n) := r⁻¹^j.val
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (ascPochhammer ℝ j.val).eval (a + i.val)
  have he (i j : Fin n) :
      (∫ y in Ioi (0 : ℝ), gammaPDFReal a r y * y^(i.val+j.val)) = C i * (D j * A i j) := by
    rw [integral_gamma_monomial ha hr]
    dsimp [C,D,A]
    rw [Nat.cast_add, ← add_assoc, gamma_shift_nat (by positivity), pow_add, inv_pow]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', hr.ne']
  simp_rw [he]
  have hD : (Matrix.of fun i j => D j * A i j).det = (∏ j, D j) * A.det :=
    Matrix.det_mul_row D A
  have hC : (Matrix.of fun i j => C i * (D j * A i j)).det =
      (∏ i, C i) * (Matrix.of fun i j => D j * A i j).det :=
    Matrix.det_mul_column C _
  rw [hC, hD, ← mul_assoc]
  have hA : A.det = ∏ i : Fin n, (i.val.factorial : ℝ) := by
    have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin n => a + (i.val : ℝ)) (fun j : Fin n => ascPochhammer ℝ j.val)
      (fun j => ascPochhammer_natDegree ℝ j.val) (fun j => monic_ascPochhammer ℝ j.val)
    exact h.symm.trans (vandermonde_shifted_naturals n a)
  rw [hA, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  unfold gammaVandermondeNormalizer
  apply Finset.prod_congr rfl
  intro i _
  dsimp [C,D]
  rw [inv_pow, pow_mul, pow_two]
  field_simp
  ring

/-- The unnormalized ordered Laguerre weight with gamma probability factors. -/
def gammaVandermondeWeight {n : ℕ} (a r : ℝ) (y : Row n) : ℝ :=
  (∏ j, gammaPDFReal a r (y j)) * InterlacingDiffusions.vandermonde y ^ 2

theorem gammaVandermonde_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    IntegrableOn (gammaVandermondeWeight (n := n) a r) (positiveChamber n) ∧
      (∫ y in positiveChamber n, gammaVandermondeWeight a r y) =
        gammaVandermondeNormalizer a r n := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f (i : Fin n) (y : ℝ) := gammaPDFReal a r y * y^i.val
  let g (j : Fin n) (y : ℝ) := y^j.val
  have hPair (i j : Fin n) : (fun y => f i y * g j y) =
      fun y => gammaPDFReal a r y * y^(i.val+j.val) := by
    funext y
    simp only [f,g,pow_add]
    ring
  have hInt (i j : Fin n) : Integrable (fun y => f i y * g j y) μ := by
    rw [hPair]
    exact integrableOn_gamma_monomial ha hr _
  have hMeas : (Measure.pi (fun _ : Fin n => μ)).restrict
      (InterlacingDiffusions.strictChamber n) =
      (volume : Measure (Row n)).restrict (positiveChamber n) := restrict_pi_orderedIn (Ioi 0) n
  have hI := InterlacingDiffusions.integrableOn_ordered_andreief μ f g hInt
  have hE := InterlacingDiffusions.integral_ordered_andreief μ f g hInt
  change Integrable _ ((Measure.pi (fun _ : Fin n => μ)).restrict
    (InterlacingDiffusions.strictChamber n)) at hI
  rw [hMeas] at hI hE
  have hG (y : Row n) : (Matrix.of fun i j => g i (y j)).det =
      InterlacingDiffusions.vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  have hF (y : Row n) : (Matrix.of fun i j => f i (y j)).det =
      (∏ j, gammaPDFReal a r (y j)) * InterlacingDiffusions.vandermonde y := by
    have he : (Matrix.of fun i j => f i (y j)) =
        Matrix.of (fun i j => gammaPDFReal a r (y j) * g i (y j)) := rfl
    have hd : (Matrix.of fun i j => gammaPDFReal a r (y j) * g i (y j)).det =
        (∏ j, gammaPDFReal a r (y j)) * (Matrix.of fun i j => g i (y j)).det :=
      Matrix.det_mul_row (fun j => gammaPDFReal a r (y j)) (Matrix.of fun i j => g i (y j))
    rw [he, hd, hG]
  have hFG (y : Row n) : (Matrix.of fun i j => f i (y j)).det *
      (Matrix.of fun i j => g i (y j)).det = gammaVandermondeWeight a r y := by
    rw [hF,hG,gammaVandermondeWeight]
    ring
  simp_rw [hFG] at hI hE
  have hM : (Matrix.of fun i j : Fin n => ∫ y, f i y * g j y ∂μ).det =
      gammaVandermondeNormalizer a r n := by
    simp_rw [hPair]
    exact det_gamma_monomial_integrals ha hr n
  exact ⟨hI, hE.trans hM⟩

private theorem besq_zero_weight_eq_gamma {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    (2 * (t : ℝ))⁻¹ * (y / (t : ℝ))^ν * Real.exp (-y / (2 * (t : ℝ))) =
      ((2 : ℝ)^ν * Real.Gamma (ν+1)) * gammaPDFReal (ν+1) ((2*(t : ℝ))⁻¹) y := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  rw [gammaPDFReal, ite_eq_left hy.le,
    show ν+1-1=ν by ring, Real.inv_rpow (by positivity : 0 ≤ 2*(t : ℝ)),
    Real.rpow_add (by positivity : 0 < 2*(t : ℝ)), Real.rpow_one,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.le,
    Real.div_rpow hy.le hτ.le,
    show -((2*(t : ℝ))⁻¹*y) = -y/(2*(t : ℝ)) by ring]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν).ne',
    (Real.rpow_pos_of_pos hτ ν).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < ν+1)).ne', hτ.ne']

private theorem besq_zero_coefficient_eq_inverse_norm {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) (i : ℕ) :
    (doubleBesselZeroCoefficient ν i / ((t : ℝ)^2)^i) *
      ((2 : ℝ)^ν * Real.Gamma (ν+1)) =
      ((i.factorial : ℝ) * Real.Gamma ((ν+1) + i) /
        (Real.Gamma (ν+1) * ((2*(t : ℝ))⁻¹)^(2*i)))⁻¹ := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : besselSeries (ν+i) 0 = 1 / ((2 : ℝ)^(ν+i) * Real.Gamma (ν+i+1)) :=
    by simpa only [besselPhi, mul_zero] using besselPhi_zero (ν+i) 0
  rw [doubleBesselZeroCoefficient, hs, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast, show ν+(i : ℝ)+1=(ν+1)+(i : ℝ) by ring,
    inv_div, inv_pow, mul_pow,
    show (2 : ℝ)^(2*i) = (2^i)^2 by rw [Nat.mul_comm 2 i, pow_mul],
    show (t : ℝ)^(2*i) = ((t : ℝ)^i)^2 by rw [Nat.mul_comm 2 i, pow_mul],
    show ((t : ℝ)^2)^i = ((t : ℝ)^i)^2 by rw [← pow_mul, Nat.mul_comm 2 i, pow_mul]]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < (ν+1)+(i : ℝ))).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < ν+1)).ne', hτ.ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]

/-- The source's exact confluent zero-start density is the normalized ordered
Laguerre gamma weight. -/
theorem centralSpectralDensity_zero_eq_gammaVandermonde {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) {y : Row n} (hy : y ∈ positiveChamber n) :
    centralSpectralDensity ν t (0 : Row n) y =
      gammaVandermondeWeight (ν+1) ((2*(t : ℝ))⁻¹) y /
        gammaVandermondeNormalizer (ν+1) ((2*(t : ℝ))⁻¹) n := by
  rw [centralSpectralDensity_zero hν t hy.2,
    crossBlockVandermonde_eq_vandermonde_of_injective hy.2.injective]
  simp_rw [besq_zero_weight_eq_gamma hν t ht (hy.1 _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hCoeff : (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val) *
      ((2 : ℝ)^ν * Real.Gamma (ν+1))^n =
      (gammaVandermondeNormalizer (ν+1) ((2*(t : ℝ))⁻¹) n)⁻¹ := by
    have hc : ((2 : ℝ)^ν * Real.Gamma (ν+1))^n =
        ∏ _i : Fin n, ((2 : ℝ)^ν * Real.Gamma (ν+1)) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    simp_rw [besq_zero_coefficient_eq_inverse_norm hν t ht]
    rw [Finset.prod_inv_distrib]
    rfl
  dsimp only [gammaVandermondeWeight]
  rw [show (∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val) *
      (((2 : ℝ)^ν * Real.Gamma (ν+1))^n *
        ∏ j, gammaPDFReal (ν+1) ((2*(t : ℝ))⁻¹) (y j)) =
      ((∏ i : Fin n, doubleBesselZeroCoefficient ν i.val / ((t : ℝ)^2)^i.val) *
        ((2 : ℝ)^ν * Real.Gamma (ν+1))^n) *
        ∏ j, gammaPDFReal (ν+1) ((2*(t : ℝ))⁻¹) (y j) by ring, hCoeff]
  ring

/-- Absolute integrability of the literal confluent zero-start density. -/
theorem integrableOn_centralSpectralDensity_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) :
    IntegrableOn (centralSpectralDensity ν t (0 : Row n)) (positiveChamber n) := by
  have hi := (gammaVandermonde_integral (by linarith : 0 < ν+1)
    (by positivity : 0 < (2*(t : ℝ))⁻¹) n).1.div_const
    (gammaVandermondeNormalizer (ν+1) ((2*(t : ℝ))⁻¹) n)
  apply hi.congr
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  exact (centralSpectralDensity_zero_eq_gammaVandermonde hν t ht hy).symm

/-- Exact unit mass at the zero spectrum in every rank, including the
confluent starting row; this is the ordered Laguerre entrance normalization. -/
theorem integral_centralSpectralDensity_zero_eq_one {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) :
    (∫ y in positiveChamber n, centralSpectralDensity ν t (0 : Row n) y) = 1 := by
  have he : centralSpectralDensity ν t (0 : Row n) =ᵐ[volume.restrict (positiveChamber n)]
      (fun y => gammaVandermondeWeight (ν+1) ((2*(t : ℝ))⁻¹) y /
        gammaVandermondeNormalizer (ν+1) ((2*(t : ℝ))⁻¹) n) := by
    filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
    exact centralSpectralDensity_zero_eq_gammaVandermonde hν t ht hy
  rw [integral_congr_ae he, integral_div,
    (gammaVandermonde_integral (by linarith : 0 < ν+1) (by positivity) n).2,
    div_self (gammaVandermondeNormalizer_pos (by linarith : 0 < ν+1) (by positivity) n).ne']

/-- The exact equation (1) entrance density at zero is a probability law. -/
theorem isProbabilityMeasure_centralSpectralDensity_zero {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (t : Time) (ht : 0 < t) :
    IsProbabilityMeasure (densityOn volume (positiveChamber n)
      (centralSpectralDensity ν t (0 : Row n))) where
  measure_univ := by
    rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_centralSpectralDensity_zero hν t ht),
      integral_centralSpectralDensity_zero_eq_one hν t ht]
    · simp
    · filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
      rw [centralSpectralDensity_zero_eq_gammaVandermonde hν t ht hy]
      apply div_nonneg
      · unfold gammaVandermondeWeight
        exact mul_nonneg (Finset.prod_nonneg fun j _ => gammaPDFReal_nonneg (by linarith) (by positivity) _)
          (sq_nonneg _)
      · exact (gammaVandermondeNormalizer_pos (by linarith : 0 < ν+1) (by positivity) n).le

end MatrixBMDrift
