module

public import InfiniteDyson.FiniteDysonContourIdentification
public import InfiniteDyson.FiniteComplexBrownianDrift
public import InfiniteDyson.FiniteGaussianBiorthogonality

/-! The inner Gaussian contour transform in Lemma 2.20 and Proposition 2.21
is exactly the inverse heat polynomial transform used in finite Gaussian
biorthogonality. This is an ordinary Gaussian tilt identity; the octagonal
fixed-contour geometry is closed in `FiniteDysonContourIdentification`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped NNReal BigOperators Polynomial

namespace InfiniteDyson
noncomputable section

/-- Exact pointwise tilt factorization of the complex inner heat factor. -/
theorem heat_inner_eq_gaussian_tilt (v : ℝ≥0) (hv : v ≠ 0) (y u : ℝ) :
    heat v (-Complex.I * (y : ℂ)) (u : ℂ) =
      Complex.exp ((y : ℂ) ^ 2 / (2 * (v : ℂ))) *
        ((gaussianPDFReal 0 v u : ℂ) *
          Complex.exp (-Complex.I * ((y / (v : ℝ) : ℝ) : ℂ) * (u : ℂ))) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have he : -(-Complex.I * (y : ℂ) - (u : ℂ)) ^ 2 / (2 * (v : ℂ)) =
      (y : ℂ) ^ 2 / (2 * (v : ℂ)) +
        ((-(u ^ 2) / (2 * (v : ℝ)) : ℝ) : ℂ) +
        (-Complex.I * ((y / (v : ℝ) : ℝ) : ℂ) * (u : ℂ)) := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [heat, he, Complex.exp_add, Complex.exp_add]
  simp only [gaussianPDFReal_def, sub_zero, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp]
  ring

/-- The exact inner heat integral is the inverse heat transform evaluated at
real `y`; the oscillatory tilt shifts the polynomial by `+y`. -/
theorem integral_heat_inner_polynomial_eq_imaginaryGaussianPolynomialTransform
    (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) (P : ℂ[X]) :
    (∫ u : ℝ, heat v (-Complex.I * (y : ℂ)) (u : ℂ) *
      P.eval (Complex.I * (u : ℂ))) =
      (imaginaryGaussianPolynomialTransform v P).eval (y : ℂ) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hden :
      (∫ u : ℝ, heat v (-Complex.I * (y : ℂ)) (u : ℂ) * P.eval (Complex.I * (u : ℂ))) =
      Complex.exp ((y : ℂ) ^ 2 / (2 * (v : ℂ))) *
        ∫ u : ℝ, Complex.exp (-Complex.I * ((y / (v : ℝ) : ℝ) : ℂ) * (u : ℂ)) *
          P.eval ((0 : ℂ) + Complex.I * (u : ℂ)) ∂gaussianReal 0 v := by
    rw [← integral_const_mul, integral_gaussianReal_eq_integral_smul hv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      dsimp only
      rw [heat_inner_eq_gaussian_tilt v hv]
      simp only [Complex.real_smul, zero_add]
      ring)
  rw [hden, integral_imaginary_gaussian_tilt]
  have hshift : (0 : ℂ) + ((y / (v : ℝ) : ℝ) : ℂ) * v = (y : ℂ) := by
    push_cast
    field_simp
    simp
  simp_rw [hshift]
  rw [← mul_assoc, ← Complex.exp_add]
  have hcancel : (y : ℂ) ^ 2 / (2 * (v : ℂ)) -
      (((y / (v : ℝ) : ℝ) : ℂ) ^ 2 * v / 2) = 0 := by
    push_cast
    field_simp
    ring
  rw [← sub_eq_add_neg, hcancel, Complex.exp_zero, one_mul,
    integral_polynomial_imaginary_gaussian]

/-- Real arguments of the source heat kernel have exactly Mathlib's Gaussian
PDF normalization. This identity also holds for the totalized zero variance. -/
theorem heat_real_eq_gaussianPDFReal (v : ℝ≥0) (x z : ℝ) :
    heat v (x : ℂ) (z : ℂ) = (gaussianPDFReal z v x : ℂ) := by
  simp only [heat, gaussianPDFReal_def, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_ofNat]

/-- The negative transition term has the same ordering and variance as the
source fixed-contour kernel. -/
theorem backwardHeat_eq_gaussianPDFReal (s t : ℝ≥0) (x y : ℝ) :
    backwardHeat s x t y =
      if t < s then (gaussianPDFReal y (s - t) x : ℂ) else 0 := by
  unfold backwardHeat
  simp only [NNReal.coe_lt_coe]
  split_ifs with h
  · rw [← NNReal.coe_sub h.le]
    exact heat_real_eq_gaussianPDFReal (s - t) x y
  · rfl

/-- The finite fixed-contour kernel equals the Gaussian heat/dual-polynomial
split kernel, with precisely the negative backward transition. Distinct real
nodes may include zero. -/
theorem finiteProductKernel_eq_gaussian_dual (I : Finset ℤ) (a : ℤ → ℝ)
    (ha : Set.InjOn a (I : Set ℤ)) (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    finiteProductKernel I a s x t y =
      (∑ i : I, (gaussianPDFReal (a i) s x : ℂ) *
        (imaginaryGaussianPolynomialTransform t
          (Lagrange.basis univ (fun j : I => (a j : ℂ)) i)).eval (y : ℂ)) -
      (if t < s then (gaussianPDFReal y (s - t) x : ℂ) else 0) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have htR : (0 : ℝ) < t := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  rw [finiteProductKernel_eq_heat_lagrange_basis I a ha hsR htR]
  simp_rw [integral_heat_inner_polynomial_eq_imaginaryGaussianPolynomialTransform t ht,
    heat_real_eq_gaussianPDFReal, backwardHeat_eq_gaussianPDFReal]



theorem ExtendedInitial.extendedKernel_eq_gaussian_dual_of_naturalData {b : ℝ}
    (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (a : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I a)
    (ha : Set.InjOn a (I : Set ℤ)) (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    extendedKernel v s x t y =
      (∑ i : I, (gaussianPDFReal (a i) s x : ℂ) *
        (imaginaryGaussianPolynomialTransform t
          (Lagrange.basis univ (fun j : I => (a j : ℂ)) i)).eval (y : ℂ)) -
      (if t < s then (gaussianPDFReal y (s - t) x : ℂ) else 0) := by
  rw [v.extendedKernel_eq_finiteProductKernel_of_naturalData ξ hNat I a hmass]
  exact finiteProductKernel_eq_gaussian_dual I a ha s t hs ht x y

/-- Lagrange interpolation is invariant under an exact relabelling of its
finite nodes; no distinctness assumption is needed for this algebraic fact. -/
theorem lagrange_basis_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : κ → ℂ) (i : ι) :
    Lagrange.basis univ (fun j => a (e j)) i = Lagrange.basis univ a (e i) := by
  unfold Lagrange.basis
  apply Finset.prod_equiv e
  · intro j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_congr e.injective.eq_iff.symm
  · intro j hj
    rfl

/-- The actual finite Gaussian heat/dual kernel, with source argument order
`(s,x;t,y)` and the negative backward transition. -/
def finiteGaussianHeatDualKernel {n : ℕ} (a : Fin n → ℝ)
    (s : ℝ≥0) (x : ℝ) (t : ℝ≥0) (y : ℝ) : ℂ :=
  (∑ i : Fin n, (gaussianPDFReal (a i) s x : ℂ) *
    (imaginaryGaussianPolynomialTransform t
      (Lagrange.basis univ (fun j => (a j : ℂ)) i)).eval (y : ℂ)) -
    (if t < s then (gaussianPDFReal y (s - t) x : ℂ) else 0)

/-- Exact enumeration bridge from integer-labelled finite configurations to
the `Fin n` Gaussian heat/dual kernel. -/
theorem finiteProductKernel_eq_finiteGaussianHeatDualKernel
    (I : Finset ℤ) (a : ℤ → ℝ) (ha : Set.InjOn a (I : Set ℤ))
    {n : ℕ} (e : Fin n ≃ I) (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    finiteProductKernel I a s x t y =
      finiteGaussianHeatDualKernel (fun i => a (e i)) s x t y := by
  rw [finiteProductKernel_eq_gaussian_dual I a ha s t hs ht x y,
    finiteGaussianHeatDualKernel]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [lagrange_basis_reindex e (fun j : I => (a j : ℂ)) i]

/-- Source-facing exact natural-data equality with the finite Gaussian dual
kernel in any chosen finite enumeration. -/
theorem ExtendedInitial.extendedKernel_eq_finiteGaussianHeatDualKernel_of_naturalData
    {b : ℝ} (v : ExtendedInitial b) (ξ : Configuration) (hNat : NaturalData ξ v)
    (I : Finset ℤ) (a : ℤ → ℝ) (hmass : ξ.mass = countingMeasure I a)
    (ha : Set.InjOn a (I : Set ℤ)) {n : ℕ} (e : Fin n ≃ I)
    (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    extendedKernel v s x t y =
      finiteGaussianHeatDualKernel (fun i => a (e i)) s x t y := by
  rw [v.extendedKernel_eq_finiteProductKernel_of_naturalData ξ hNat I a hmass]
  exact finiteProductKernel_eq_finiteGaussianHeatDualKernel I a ha e s t hs ht x y

end
end InfiniteDyson
