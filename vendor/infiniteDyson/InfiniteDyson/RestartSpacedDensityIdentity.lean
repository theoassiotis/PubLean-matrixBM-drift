module

public import InfiniteDyson.RestartSpacedProducts
public import InfiniteDyson.RestartSpacedGaussian
public import InfiniteDyson.FiniteGaussianContourDual

/-! Exact polynomial/Gaussian realization of (6.17) and its completed-square
form. The Gaussian tilt gives the line shift without an additional contour premise. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal BigOperators Classical Topology

namespace InfiniteDyson

/-- The unregularized polynomial centered at a particle. -/
def spacedCenteredPolynomial (X : Finset ℝ) (a : ℝ) : ℂ[X] :=
  ∏ c ∈ X.erase a, (1 - Polynomial.C (((c - a : ℝ) : ℂ)⁻¹) * Polynomial.X)

/-- The source reciprocal statistic `H_a`. -/
def spacedReciprocalH (X : Finset ℝ) (a : ℝ) : ℝ :=
  ∑ c ∈ X.erase a, (c - a)⁻¹

theorem spacedCenteredPolynomial_eval (X : Finset ℝ) (a : ℝ) (z : ℂ) :
    (spacedCenteredPolynomial X a).eval z =
      ∏ c ∈ X.erase a, (1 - z / ((c - a : ℝ) : ℂ)) := by
  simp only [spacedCenteredPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro c hc
  simp only [div_eq_mul_inv, mul_comm]

theorem spacedReciprocalH_eq_neg_drift (X : Finset ℝ) {a : ℝ} (ha : a ∈ X) :
    spacedReciprocalH X a = -spacedReciprocalDrift X a := by
  unfold spacedReciprocalH spacedReciprocalDrift
  rw [← Finset.sum_erase_add _ _ ha]
  simp only [sub_self, inv_zero, add_zero, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← inv_neg]
  congr 1
  ring

/-- Definition 6.19's exact regularization identity. -/
theorem spacedRegularizedProduct_eq_exp_mul_polynomial (X : Finset ℝ) (a : ℝ) (z : ℂ) :
    spacedRegularizedProduct X a z =
      Complex.exp ((spacedReciprocalH X a : ℂ) * z) *
        (spacedCenteredPolynomial X a).eval z := by
  rw [spacedRegularizedProduct, spacedCenteredPolynomial_eval]
  simp only [genusFactor, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  simp only [spacedReciprocalH, Complex.ofReal_sum, Complex.ofReal_inv,
    div_eq_mul_inv, mul_comm]
  rw [Finset.mul_sum]

/-- The finite density in (6.17), in Gaussian probability normalization. -/
def spacedFiniteDensity (X : Finset ℝ) (t : ℝ≥0) (x : ℝ) : ℂ :=
  ∑ a ∈ X, (gaussianPDFReal a t x : ℂ) *
    ∫ y : ℝ, (spacedCenteredPolynomial X a).eval
      (((x - a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t

/-- The exact completed-square line shift in Proposition 6.20, for each particle. -/
theorem spaced_density_summand_eq_shifted (X : Finset ℝ) {a : ℝ} (ha : a ∈ X)
    (t : ℝ≥0) (ht : t ≠ 0) (x : ℝ) :
    (gaussianPDFReal a t x : ℂ) *
        (∫ y : ℝ, (spacedCenteredPolynomial X a).eval
          (((x - a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t) =
      (gaussianPDFReal (spacedShiftedCenter X t a) t x : ℂ) *
        ∫ y : ℝ, spacedRegularizedProduct X a
          (((x - spacedShiftedCenter X t a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t := by
  let H := spacedReciprocalH X a
  let q := x - spacedShiftedCenter X t a
  let P := spacedCenteredPolynomial X a
  have hq : q = x - a + (t : ℝ) * H := by
    dsimp [q, H, spacedShiftedCenter]
    rw [spacedReciprocalH_eq_neg_drift X ha]
    ring
  have hInt : (∫ y : ℝ, spacedRegularizedProduct X a
      ((q : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t) =
      Complex.exp ((H : ℂ) * q) * Complex.exp (-((H : ℂ) ^ 2 * t / 2)) *
        ∫ y : ℝ, P.eval (((x - a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t := by
    have htilt := integral_imaginary_gaussian_tilt t (-H) P (q : ℂ)
    have he (y : ℝ) : spacedRegularizedProduct X a ((q : ℂ) + Complex.I * (y : ℂ)) =
        Complex.exp ((H : ℂ) * q) *
          (Complex.exp (-Complex.I * ((-H : ℝ) : ℂ) * (y : ℂ)) *
            P.eval ((q : ℂ) + Complex.I * (y : ℂ))) := by
      rw [spacedRegularizedProduct_eq_exp_mul_polynomial]
      dsimp [P, H]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he]
    rw [integral_const_mul, htilt]
    have harg : (q : ℂ) + ((-H : ℝ) : ℂ) * t = ((x - a : ℝ) : ℂ) := by
      rw [hq]
      push_cast
      ring
    rw [harg]
    push_cast
    rw [neg_sq]
    ring
  rw [hInt]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have he : (-((x - spacedShiftedCenter X t a : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) +
      (H : ℂ) * q - (H : ℂ) ^ 2 * t / 2 =
        -((x - a : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)) := by
    change -(q : ℂ) ^ 2 / (2 * (t : ℂ)) + (H : ℂ) * q - (H : ℂ) ^ 2 * t / 2 = _
    rw [hq]
    push_cast
    field_simp
    ring
  simp only [gaussianPDFReal_def, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hExp : Complex.exp (-((x - spacedShiftedCenter X t a : ℝ) : ℂ) ^ 2 /
      (2 * (t : ℂ))) * Complex.exp ((H : ℂ) * q) *
      Complex.exp (-((H : ℂ) ^ 2 * t / 2)) =
      Complex.exp (-((x - a : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
  rw [← hExp]
  dsimp only [P]
  ring

/-- The completed-square finite density formula in Proposition 6.20. -/
theorem spacedFiniteDensity_eq_shifted (X : Finset ℝ) (t : ℝ≥0) (ht : t ≠ 0) (x : ℝ) :
    spacedFiniteDensity X t x =
      ∑ a ∈ X, (gaussianPDFReal (spacedShiftedCenter X t a) t x : ℂ) *
        ∫ y : ℝ, spacedRegularizedProduct X a
          (((x - spacedShiftedCenter X t a : ℝ) : ℂ) + Complex.I * (y : ℂ)) ∂gaussianReal 0 t := by
  exact Finset.sum_congr rfl fun a ha => spaced_density_summand_eq_shifted X ha t ht x

/-- The centered product is exactly the real-node Lagrange polynomial. -/
theorem spacedCenteredPolynomial_eval_eq_lagrange {n : ℕ} (a : Fin n → ℝ)
    (ha : Function.Injective a) (i : Fin n) (z : ℂ) :
    (spacedCenteredPolynomial (Finset.univ.image a) (a i)).eval (z - (a i : ℂ)) =
      (Lagrange.basis Finset.univ (fun j => (a j : ℂ)) i).eval z := by
  rw [spacedCenteredPolynomial_eval, finiteLagrange_eval]
  symm
  apply Finset.prod_bij (fun j _ => a j)
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp [Finset.mem_erase, ha.ne hj]
  · intro j hj k hk he
    exact ha he
  · intro c hc
    obtain ⟨hci, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨j, Finset.mem_erase.mpr ⟨fun he => hci (congrArg a he), Finset.mem_univ _⟩, rfl⟩
  · intro j hj
    have hij : a j ≠ a i := ha.ne (Finset.ne_of_mem_erase hj)
    have hijC : (a j : ℂ) - (a i : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun he => hij (Complex.ofReal_injective he))
    have hjiC : (a i : ℂ) - (a j : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hijC))
    push_cast
    field_simp [hijC, hjiC]
    ring

/-- The density used above is the diagonal of the checked finite β=2
heat-dual kernel; the finite set formulation does not add a density premise. -/
theorem finiteGaussianHeatDualKernel_diagonal_eq_spacedFiniteDensity
    {n : ℕ} (a : Fin n → ℝ) (ha : Function.Injective a) (t : ℝ≥0) (x : ℝ) :
    finiteGaussianHeatDualKernel a t x t x = spacedFiniteDensity (Finset.univ.image a) t x := by
  unfold finiteGaussianHeatDualKernel spacedFiniteDensity
  simp only [lt_self_iff_false, ite_false, sub_zero]
  rw [Finset.sum_image (fun i _ j _ he => ha he)]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [← integral_finiteLagrange_imaginary_gaussian]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [← spacedCenteredPolynomial_eval_eq_lagrange a ha i]
    congr 1
    push_cast
    ring

end InfiniteDyson
