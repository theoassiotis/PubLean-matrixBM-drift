module

public import InfiniteDyson.FiniteComplexBrownianDeterminant
public import InfiniteDyson.FiniteGaussianIncrements
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Actual Gaussian common-drift identities for the finite complex Brownian
representation. Completing the square proves real tilt; analyticity of
polynomial-weighted Gaussian MGFs extends it to complex tilt. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped NNReal ENNReal BigOperators Polynomial Topology

namespace InfiniteDyson
noncomputable section

theorem gaussianPDFReal_common_drift (v : ℝ≥0) (hv : v ≠ 0) (c y : ℝ) :
    gaussianPDFReal (c * v) v y =
      Real.exp (c * y - c ^ 2 * v / 2) * gaussianPDFReal 0 v y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have he : -(y - c * (v : ℝ)) ^ 2 / (2 * v) =
      (c * y - c ^ 2 * v / 2) + (-(y - 0) ^ 2 / (2 * v)) := by
    field_simp
    ring
  simp only [gaussianPDFReal_def, he, Real.exp_add]
  ring

/-- Scalar real Gaussian exponential tilt, with the Brownian variance
parameter and the resulting common drift displayed explicitly. -/
theorem integral_real_gaussian_tilt (v : ℝ≥0) (c : ℝ) (g : ℝ → ℂ)
    (hg : AEStronglyMeasurable g (gaussianReal (c * v) v)) :
    (∫ y : ℝ, (Real.exp (c * y) : ℂ) * g y ∂gaussianReal 0 v) =
      (Real.exp (c ^ 2 * v / 2) : ℂ) *
        ∫ y : ℝ, g (c * v + y) ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · simp [hv]
  have hmean : (gaussianReal 0 v).map (fun y : ℝ => c * v + y) = gaussianReal (c * v) v := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v) (c * v)
  rw [← integral_map (by fun_prop) (by simpa only [hmean] using hg), hmean]
  simp_rw [integral_gaussianReal_eq_integral_smul hv, Complex.real_smul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [gaussianPDFReal_common_drift v hv]
    push_cast
    have he : Real.exp (c ^ 2 * (v : ℝ) / 2) * Real.exp (c * y - c ^ 2 * v / 2) =
        Real.exp (c * y) := by rw [← Real.exp_add]; congr 1; ring
    have heC : (Real.exp (c ^ 2 * (v : ℝ) / 2) : ℂ) *
        (Real.exp (c * y - c ^ 2 * v / 2) : ℂ) = (Real.exp (c * y) : ℂ) := by exact_mod_cast he
    push_cast at heC
    rw [← heC]
    ring

def gaussianRealShiftPolynomial (v : ℝ≥0) (p : ℂ[X]) : ℂ[X] :=
  (imaginaryGaussianPolynomialTransform v (p.comp (C (-Complex.I) * X))).comp (C Complex.I * X)

theorem gaussianRealShiftPolynomial_eval (v : ℝ≥0) (p : ℂ[X]) (a : ℂ) :
    (gaussianRealShiftPolynomial v p).eval a =
      ∫ y : ℝ, p.eval (a + (y : ℂ)) ∂gaussianReal 0 v := by
  rw [gaussianRealShiftPolynomial, Polynomial.eval_comp,
    ← integral_polynomial_imaginary_gaussian v]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    ring_nf
    simp

def gaussianExpPolynomialIntegral (v : ℝ≥0) (p : ℂ[X]) (z : ℂ) : ℂ :=
  ∫ y : ℝ, Complex.exp (z * (y : ℂ)) * p.eval (y : ℂ) ∂gaussianReal 0 v

theorem integrable_gaussian_exp_polynomial (v : ℝ≥0) (p : ℂ[X]) (z : ℂ) :
    Integrable (fun y : ℝ => Complex.exp (z * (y : ℂ)) * p.eval (y : ℂ)) (gaussianReal 0 v) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply integrable_finsetSum
  intro k hk
  have h := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 v) (z := z) (by simp) k
  convert h.const_mul (p.coeff k) using 1
  funext y
  dsimp only [id_eq]
  ring

theorem gaussianExpPolynomialIntegral_eq_sum (v : ℝ≥0) (p : ℂ[X]) (z : ℂ) :
    gaussianExpPolynomialIntegral v p z =
      ∑ k ∈ p.support, p.coeff k * iteratedDeriv k (complexMGF id (gaussianReal 0 v)) z := by
  unfold gaussianExpPolynomialIntegral
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDeriv_complexMGF (X := id) (μ := gaussianReal 0 v) (by simp) k]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp only [id_eq]; ring
  · intro k hk
    have h := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (X := id) (μ := gaussianReal 0 v) (z := z) (by simp) k
    convert h.const_mul (p.coeff k) using 1
    funext y
    dsimp only [id_eq]
    ring

theorem analyticOnNhd_gaussianExpPolynomialIntegral (v : ℝ≥0) (p : ℂ[X]) :
    AnalyticOnNhd ℂ (gaussianExpPolynomialIntegral v p) univ := by
  have hm : AnalyticOnNhd ℂ (complexMGF id (gaussianReal 0 v)) univ := by
    intro z hz
    exact analyticAt_complexMGF (by simp)
  have he : gaussianExpPolynomialIntegral v p = fun z =>
      ∑ k ∈ p.support, p.coeff k * iteratedDeriv k (complexMGF id (gaussianReal 0 v)) z :=
    funext (gaussianExpPolynomialIntegral_eq_sum v p)
  rw [he]
  intro z hz
  apply Finset.analyticAt_fun_sum
  intro k hk
  exact analyticAt_const.mul (by
    simpa only [iteratedDeriv_eq_iterate] using (hm.iterated_deriv k) z (mem_univ z))

theorem integral_gaussian_complex_tilt (v : ℝ≥0) (p : ℂ[X]) (z : ℂ) :
    gaussianExpPolynomialIntegral v p z =
      Complex.exp ((v : ℂ) * z ^ 2 / 2) * (gaussianRealShiftPolynomial v p).eval ((v : ℂ) * z) := by
  have hF := analyticOnNhd_gaussianExpPolynomialIntegral v p
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp ((v : ℂ) * z ^ 2 / 2) *
      (gaussianRealShiftPolynomial v p).eval ((v : ℂ) * z)) univ := by
    intro a ha
    have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((v : ℂ) * z ^ 2 / 2)) a := by fun_prop
    exact he.mul ((analyticAt_const.mul analyticAt_id :
      AnalyticAt ℂ (fun z : ℂ => (v : ℂ) * z) a).aeval_polynomial (gaussianRealShiftPolynomial v p))
  have hreal (r : ℝ) : gaussianExpPolynomialIntegral v p r =
      Complex.exp ((v : ℂ) * (r : ℂ) ^ 2 / 2) *
        (gaussianRealShiftPolynomial v p).eval ((v : ℂ) * r) := by
    rw [gaussianRealShiftPolynomial_eval]
    unfold gaussianExpPolynomialIntegral
    have he := integral_real_gaussian_tilt v r (fun y => p.eval (y : ℂ)) (by fun_prop)
    have hExp (y : ℝ) : Complex.exp ((r : ℂ) * (y : ℂ)) = (Real.exp (r * y) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    have hFac : Complex.exp ((v : ℂ) * (r : ℂ) ^ 2 / 2) = (Real.exp (r ^ 2 * v / 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hAdd (y : ℝ) : (v : ℂ) * r + (y : ℂ) = ((r * v + y : ℝ) : ℂ) := by push_cast; ring
    simpa only [hExp, hFac, hAdd] using he
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, gaussianExpPolynomialIntegral v p z =
      Complex.exp ((v : ℂ) * z ^ 2 / 2) * (gaussianRealShiftPolynomial v p).eval ((v : ℂ) * z) := by
    have hr : ∃ᶠ r : ℝ in 𝓝[≠] 0, gaussianExpPolynomialIntegral v p r =
        Complex.exp ((v : ℂ) * (r : ℂ) ^ 2 / 2) *
          (gaussianRealShiftPolynomial v p).eval ((v : ℂ) * r) :=
      Frequently.of_forall hreal
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, hxs, he⟩ := hr
    refine ⟨fun n => (xs n : ℂ), ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    exact ⟨by simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hxs.1,
      hxs.2.mono fun n hn => by simpa using hn⟩
  exact congrFun (hF.eq_of_frequently_eq hG hfreq) z

/-- The imaginary common-drift Gaussian identity in Theorem 4.5. -/
theorem integral_imaginary_gaussian_tilt (v : ℝ≥0) (c : ℝ) (p : ℂ[X]) (a : ℂ) :
    (∫ y : ℝ, Complex.exp (-Complex.I * (c : ℂ) * y) *
      p.eval (a + Complex.I * (y : ℂ)) ∂gaussianReal 0 v) =
      Complex.exp (-((c : ℂ) ^ 2 * v / 2)) *
        ∫ y : ℝ, p.eval (a + c * v + Complex.I * (y : ℂ)) ∂gaussianReal 0 v := by
  have h := integral_gaussian_complex_tilt v (p.comp (C a + C Complex.I * X)) (-Complex.I * c)
  rw [gaussianRealShiftPolynomial_eval] at h
  simp only [gaussianExpPolynomialIntegral, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at h
  have hExp : (v : ℂ) * (-Complex.I * (c : ℂ)) ^ 2 / 2 = -((c : ℂ) ^ 2 * v / 2) := by
    simp only [mul_pow, neg_sq, Complex.I_sq]
    ring
  have hArg (y : ℝ) : a + Complex.I * ((v : ℂ) * (-Complex.I * c) + (y : ℂ)) =
      a + c * v + Complex.I * (y : ℂ) := by
    ring_nf
    simp
  simpa only [hExp, hArg] using h


/-- All entries of an imaginary-tilted polynomial matrix are integrable. -/
theorem integrable_imaginary_gaussian_tilt (v : ℝ≥0) (c : ℝ) (p : ℂ[X]) (a : ℂ) :
    Integrable (fun y : ℝ => Complex.exp (-Complex.I * (c : ℂ) * y) *
      p.eval (a + Complex.I * (y : ℂ))) (gaussianReal 0 v) := by
  have h := integrable_gaussian_exp_polynomial v (p.comp (C a + C Complex.I * X)) (-Complex.I * c)
  convert h using 1
  ext y
  simp

/-- The imaginary exponential tilt of all independent determinant columns.
The formula holds in every finite dimension, including dimension zero. -/
theorem integral_imaginary_tilt_finiteComplexLagrangeDeterminant
    {n : ℕ} (v : ℝ≥0) (c : ℝ) (x z : Fin n → ℂ) :
    (∫ y : Fin n → ℝ,
      (∏ j, Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ))) *
        finiteComplexLagrangeDeterminant x z y
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      Complex.exp (-((c : ℂ) ^ 2 * v / 2)) ^ n *
        ∫ y : Fin n → ℝ,
          finiteComplexLagrangeDeterminant x (fun j => z j + c * v) y
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  have hdet (y : Fin n → ℝ) :
      (∏ j, Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ))) *
        finiteComplexLagrangeDeterminant x z y =
      (Matrix.of (fun i j : Fin n => Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ)) *
        (Lagrange.basis Finset.univ x i).eval (z j + Complex.I * (y j : ℂ)))).det := by
    exact (Matrix.det_mul_row _ _).symm
  simp_rw [hdet]
  rw [integral_complex_det_columns_pi _ _ (fun i j =>
    integrable_imaginary_gaussian_tilt v c (Lagrange.basis Finset.univ x i) (z j))]
  simp_rw [integral_imaginary_gaussian_tilt]
  change (Complex.exp (-((c : ℂ) ^ 2 * v / 2)) • (Matrix.of (fun i j : Fin n =>
    ∫ y : ℝ, (Lagrange.basis Finset.univ x i).eval
      (z j + c * v + Complex.I * (y : ℂ)) ∂gaussianReal 0 v))).det = _
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  congr 1
  exact (integral_complex_det_columns_pi _ _ (fun i j =>
    integrable_polynomial_imaginary_shift (InterlacingDiffusions.integrable_pow_gaussianReal 0 v)
      (Lagrange.basis Finset.univ x i) (z j + c * v))).symm

theorem integrable_imaginary_tilt_finiteComplexLagrangeDeterminant
    {n : ℕ} (v : ℝ≥0) (c : ℝ) (x z : Fin n → ℂ) :
    Integrable (fun (y : Fin n → ℝ) =>
      (∏ j, Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ))) *
        finiteComplexLagrangeDeterminant x z y)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) := by
  have h := integrable_complex_det_columns_pi
    (fun _ : Fin n => gaussianReal 0 v)
    (fun i j y => Complex.exp (-Complex.I * (c : ℂ) * (y : ℂ)) *
      (Lagrange.basis Finset.univ x i).eval (z j + Complex.I * (y : ℂ)))
    (fun i j => integrable_imaginary_gaussian_tilt v c (Lagrange.basis Finset.univ x i) (z j))
  exact h.congr (Eventually.of_forall fun y => Matrix.det_mul_row _ _)

/-- Exact imaginary-tilted Vandermonde ratio. The shifted endpoint vector is
kept explicit, as needed when combining this identity with real drift. -/
theorem integral_imaginary_tilt_finiteComplexLagrangeDeterminant_eq_ratio
    {n : ℕ} (v : ℝ≥0) (c : ℝ) {x : Fin n → ℂ}
    (hx : Function.Injective x) (z : Fin n → ℂ) :
    (∫ y : Fin n → ℝ,
      (∏ j, Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ))) *
        finiteComplexLagrangeDeterminant x z y
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      Complex.exp (-((c : ℂ) ^ 2 * v / 2)) ^ n *
        ((Matrix.vandermonde (fun j => z j + c * v)).det / (Matrix.vandermonde x).det) := by
  rw [integral_imaginary_tilt_finiteComplexLagrangeDeterminant,
    integral_finiteComplexLagrangeDeterminant_gaussian v hx]


/-- The normalized real Gaussian tilt is an exact change of measure. -/
theorem gaussianReal_common_drift_withDensity (v : ℝ≥0) (c : ℝ) :
    (gaussianReal 0 v).withDensity (fun y : ℝ =>
      ENNReal.ofReal (Real.exp (c * y - c ^ 2 * v / 2))) = gaussianReal (c * v) v := by
  by_cases hv : v = 0
  · simp [hv, dirac_withDensity]
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero (c * v) hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_common_drift v hv,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact mul_comm _ _

/-- Product change of measure for a finite family of nonnegative integrable
real densities. This includes arbitrary, non-factorized cylinder observables. -/
theorem finite_pi_withDensity_ofReal {ι : Type*} [Fintype ι]
    {E : Type*} [MeasurableSpace E] (μ ν : ι → Measure E)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : ι → E → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hpos : ∀ i x, 0 ≤ f i x)
    (hν : ∀ i, (μ i).withDensity (fun x => ENNReal.ofReal (f i x)) = ν i) :
    (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) = Measure.pi ν := by
  classical
  symm
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  have hprod : Integrable (fun x : ι → E => ∏ i, f i (x i))
      (Measure.pi (fun i => (μ i).restrict (S i))) :=
    Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i hi => hpos i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i hi => integral_nonneg (hpos i))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hν i, withDensity_apply _ (hS i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict
    (Eventually.of_forall (hpos i))

/-- Simultaneous real drift of finitely many independent Gaussian increments,
with possibly different time lengths and including zero increments. -/
theorem finite_gaussian_common_drift_withDensity {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).withDensity
      (fun y => ENNReal.ofReal (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2))) =
        Measure.pi (fun i => gaussianReal (c * v i) (v i)) := by
  apply finite_pi_withDensity_ofReal
    (fun i => gaussianReal 0 (v i)) (fun i => gaussianReal (c * v i) (v i))
    (fun i y => Real.exp (c * y - c ^ 2 * v i / 2))
  · intro i
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v i) c
    simpa only [Real.exp_sub] using h.div_const (Real.exp (c ^ 2 * v i / 2))
  · intro i y
    exact (Real.exp_pos _).le
  · intro i
    exact gaussianReal_common_drift_withDensity (v i) c

/-- Finite-dimensional Cameron--Martin identity for every measurable complex
cylinder observable. The cylinder may depend jointly on all increments. -/
theorem integral_finite_gaussian_common_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c * v i) (v i)))) :
    (∫ y : ι → ℝ, (∏ i, (Real.exp (c * y i - c ^ 2 * v i / 2) : ℂ)) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hmap : MeasurePreserving (fun y : ι → ℝ => fun i => c * v i + y i)
      (Measure.pi (fun i => gaussianReal 0 (v i)))
      (Measure.pi (fun i => gaussianReal (c * v i) (v i))) :=
    measurePreserving_pi _ _ (fun i =>
      ⟨by fun_prop, by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v i) (c * v i)⟩)
  calc
    _ = ∫ y : ι → ℝ, g y ∂Measure.pi (fun i => gaussianReal (c * v i) (v i)) := by
      rw [← finite_gaussian_common_drift_withDensity v c,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun y => by simp)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i hi => (Real.exp_pos _).le), Complex.real_smul]
        push_cast
        rfl
    _ = _ := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable
        (by simpa only [hmap.map_eq] using hg)]


theorem finite_gaussian_drift_product {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (y : ι → ℝ) :
    (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2)) =
      Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]

/-- Terminal-sum form of the finite Gaussian Cameron--Martin identity. -/
theorem integral_finite_gaussian_common_drift_exp {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ)
    (hg : AEStronglyMeasurable g (Measure.pi (fun i => gaussianReal (c * v i) (v i)))) :
    (∫ y : ι → ℝ,
      (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) * g y
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∫ y : ι → ℝ, g (fun i => c * v i + y i)
        ∂Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have he (y : ι → ℝ) :
      (∏ i, (Real.exp (c * y i - c ^ 2 * v i / 2) : ℂ)) =
      (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) := by
    rw [← Complex.ofReal_prod, finite_gaussian_drift_product]
  simpa only [he] using integral_finite_gaussian_common_drift v c g hg

/-- Integrability of a Gaussian-cylinder tilt is equivalent to integrability
under its shifted Gaussian law. -/
theorem integrable_finite_gaussian_common_drift {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ℝ) (g : (ι → ℝ) → ℂ) :
    Integrable g (Measure.pi (fun i => gaussianReal (c * v i) (v i))) ↔
      Integrable (fun y : ι → ℝ =>
        (Real.exp (c * (∑ i, y i) - c ^ 2 * (∑ i, (v i : ℝ)) / 2) : ℂ) * g y)
        (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  rw [← finite_gaussian_common_drift_withDensity v c]
  have h := integrable_withDensity_iff_integrable_smul'
    (μ := Measure.pi (fun i => gaussianReal 0 (v i)))
    (f := fun y : ι → ℝ => ENNReal.ofReal (∏ i, Real.exp (c * y i - c ^ 2 * v i / 2)))
    (g := g) (by fun_prop) (Eventually.of_forall fun y => by simp)
  simpa only [finite_gaussian_drift_product, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Complex.real_smul] using h

/-- Brownian cylinder values reconstructed from independent increments. -/
def finiteBrownianCylinder {m n : ℕ} (x : Fin n → ℝ)
    (y : Fin m × Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun k i => x i + ∑ j ∈ Finset.Iic k, y (j, i)

theorem finiteBrownianCylinder_common_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : ℝ) (y : Fin m × Fin n → ℝ) :
    finiteBrownianCylinder x (fun a => c * v a.1 + y a) =
      fun k i => finiteBrownianCylinder x y k i + c * (∑ j ∈ Finset.Iic k, (v j : ℝ)) := by
  funext k i
  simp only [finiteBrownianCylinder, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Finite-cylinder Cameron--Martin tilt at all observation times. Its density
uses only the total terminal increment, whereas the shift at time `k` is the
partial elapsed variance through `k`. No independence of the observable's
coordinates is assumed. -/
theorem integral_finiteBrownianCylinder_common_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G) :
    (∫ y : Fin m × Fin n → ℝ,
      (Real.exp (c * (∑ a, y a) - c ^ 2 * (n : ℝ) * (∑ k, (v k : ℝ)) / 2) : ℂ) *
        G (finiteBrownianCylinder x y)
      ∂Measure.pi (fun a => gaussianReal 0 (v a.1))) =
      ∫ y : Fin m × Fin n → ℝ,
        G (fun k i => finiteBrownianCylinder x y k i + c * (∑ j ∈ Finset.Iic k, (v j : ℝ)))
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := by
  have he : (∑ a : Fin m × Fin n, (v a.1 : ℝ)) = (n : ℝ) * ∑ k, (v k : ℝ) := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hg : AEStronglyMeasurable (fun y => G (finiteBrownianCylinder x y))
      (Measure.pi (fun a : Fin m × Fin n => gaussianReal (c * v a.1) (v a.1))) := by
    apply Measurable.aestronglyMeasurable
    apply hG.comp
    unfold finiteBrownianCylinder
    fun_prop
  have h := integral_finite_gaussian_common_drift_exp (fun a : Fin m × Fin n => v a.1) c
    (fun y => G (finiteBrownianCylinder x y)) hg
  simpa only [he, finiteBrownianCylinder_common_drift, mul_assoc] using h


/-- Gaussian exponential moments remain integrable after multiplication by
an arbitrary complex polynomial and translation of the Gaussian mean. -/
theorem integrable_gaussian_exp_polynomial_mean (m : ℝ) (v : ℝ≥0)
    (p : ℂ[X]) (c : ℝ) :
    Integrable (fun r : ℝ => Complex.exp ((c : ℂ) * ((r - m : ℝ) : ℂ)) *
      p.eval (r : ℂ)) (gaussianReal m v) := by
  have hm : MeasurePreserving (fun y : ℝ => m + y) (gaussianReal 0 v) (gaussianReal m v) :=
    ⟨by fun_prop, by simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v) m⟩
  apply (hm.integrable_comp (by fun_prop)).mp
  have h := integrable_gaussian_exp_polynomial v (p.comp (C (m : ℂ) + X)) c
  convert h using 1
  ext y
  simp

/-- A real exponential tilt times a complex Gaussian polynomial is jointly
integrable in the independent real and imaginary coordinates. -/
theorem integrable_real_exp_polynomial_complex_gaussian_pair
    (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun q : ℝ × ℝ => Complex.exp ((c : ℂ) * ((q.1 - m : ℝ) : ℂ)) *
      p.eval ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      ((gaussianReal m v).prod (gaussianReal 0 v)) := by
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply integrable_finsetSum
  intro k hk
  simp_rw [add_pow, Finset.mul_sum]
  apply integrable_finsetSum
  intro j hj
  have ha := integrable_gaussian_exp_polynomial_mean m v (X ^ j : ℂ[X]) c
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at ha
  have hb := integrable_imaginary_pow
    (InterlacingDiffusions.integrable_pow_gaussianReal 0 v (k - j))
  convert (ha.mul_prod hb).const_mul (p.coeff k * (k.choose j : ℂ)) using 1
  ext q
  ring

/-- Full complex exponential tilt, including its unit-modulus imaginary part,
is jointly integrable against every complex Gaussian polynomial. -/
theorem integrable_complex_tilt_polynomial_complex_gaussian_pair
    (p : ℂ[X]) (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun q : ℝ × ℝ =>
      Complex.exp (-(c : ℂ) * (((q.1 - m : ℝ) : ℂ) + Complex.I * (q.2 : ℂ))) *
      p.eval ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
      ((gaussianReal m v).prod (gaussianReal 0 v)) := by
  have h := integrable_real_exp_polynomial_complex_gaussian_pair p m v (-c)
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ =>
      Complex.exp (-Complex.I * (c : ℂ) * (q.2 : ℂ)))
      ((gaussianReal m v).prod (gaussianReal 0 v)) := by fun_prop
  have hb : ∀ q : ℝ × ℝ, ‖Complex.exp (-Complex.I * (c : ℂ) * (q.2 : ℂ))‖ ≤ (1 : ℝ) := by
    intro q
    simp [Complex.norm_exp]
  convert h.bdd_mul hm (Eventually.of_forall hb) using 1
  ext q
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring


/-- The exact common-drift exponential factored from the finite canonical
interpolation determinant. -/
def finiteComplexGaussianDriftWeight {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (z y : Fin n → ℝ) : ℂ :=
  Complex.exp (-(c : ℂ) * ∑ j, (((z j - x j : ℝ) : ℂ) + Complex.I * (y j : ℂ)))

theorem finiteComplexGaussianDriftWeight_eq_prod {n : ℕ}
    (x : Fin n → ℝ) (c : ℝ) (z y : Fin n → ℝ) :
    finiteComplexGaussianDriftWeight x c z y =
      ∏ j, Complex.exp (-(c : ℂ) * (((z j - x j : ℝ) : ℂ) + Complex.I * (y j : ℂ))) := by
  rw [finiteComplexGaussianDriftWeight, ← Complex.exp_sum, Finset.mul_sum]

/-- Joint integrability of the literal common-drift determinant exponential
under the full independent real/imaginary Gaussian law. -/
theorem integrable_complex_drift_finiteComplexLagrangeDeterminant
    {n : ℕ} (v : ℝ≥0) (c : ℝ) (x : Fin n → ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      finiteComplexGaussianDriftWeight x c p.1 p.2 *
        finiteComplexLagrangeDeterminant (fun i => (x i : ℂ)) (fun j => (p.1 j : ℂ)) p.2)
      ((Measure.pi (fun j => gaussianReal (x j) v)).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) := by
  have hp := integrable_complex_det_columns_pi
    (fun j : Fin n => (gaussianReal (x j) v).prod (gaussianReal 0 v))
    (fun i j (q : ℝ × ℝ) =>
      Complex.exp (-(c : ℂ) * (((q.1 - x j : ℝ) : ℂ) + Complex.I * (q.2 : ℂ))) *
        (Lagrange.basis Finset.univ (fun k => (x k : ℂ)) i).eval
          ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))
    (fun i j => integrable_complex_tilt_polynomial_complex_gaussian_pair
      (Lagrange.basis Finset.univ (fun k => (x k : ℂ)) i) (x j) v c)
  have h : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Matrix.of (fun i j : Fin n =>
        Complex.exp (-(c : ℂ) * (((p.1 j - x j : ℝ) : ℂ) + Complex.I * (p.2 j : ℂ))) *
          (Lagrange.basis Finset.univ (fun k => (x k : ℂ)) i).eval
            ((p.1 j : ℂ) + Complex.I * (p.2 j : ℂ)))).det)
      ((Measure.pi (fun j => gaussianReal (x j) v)).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) :=
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun j => gaussianReal (x j) v) (fun _ : Fin n => gaussianReal 0 v)).integrable_comp_emb
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding).mp hp
  convert h using 1
  ext p
  rw [finiteComplexGaussianDriftWeight_eq_prod]
  exact (Matrix.det_mul_row _ _).symm

/-- A bounded measurable functional of the entire real path can multiply the
common-drift determinant. Only its actual terminal Gaussian law is needed. -/
theorem integrable_complex_drift_finiteComplexLagrangeDeterminant_of_terminal_law
    {A : Type*} [MeasurableSpace A] (ρ : Measure A) [SigmaFinite ρ]
    {n : ℕ} (v : ℝ≥0) (c : ℝ) (x : Fin n → ℝ)
    (Z : A → Fin n → ℝ)
    (hZ : MeasurePreserving Z ρ (Measure.pi (fun j => gaussianReal (x j) v)))
    (G : A → ℂ) (hG : Measurable G) (C : ℝ) (hC : ∀ a, ‖G a‖ ≤ C) :
    Integrable (fun p : A × (Fin n → ℝ) =>
      G p.1 * (finiteComplexGaussianDriftWeight x c (Z p.1) p.2 *
        finiteComplexLagrangeDeterminant (fun i => (x i : ℂ)) (fun j => (Z p.1 j : ℂ)) p.2))
      (ρ.prod (Measure.pi (fun _ : Fin n => gaussianReal 0 v))) := by
  have hpres := hZ.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin n => gaussianReal 0 v)))
  have hp := hpres.integrable_comp_of_integrable
    (integrable_complex_drift_finiteComplexLagrangeDeterminant v c x)
  exact hp.bdd_mul (hG.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hC p.1)

/-- Integrating the imaginary endpoints of the source's literal exponential
leaves the normalized real Cameron--Martin density. -/
theorem integral_complex_drift_finiteComplexLagrangeDeterminant_imaginary
    {n : ℕ} (v : ℝ≥0) (c : ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) (z : Fin n → ℝ) :
    (∫ y : Fin n → ℝ, finiteComplexGaussianDriftWeight x c z y *
      finiteComplexLagrangeDeterminant (fun i => (x i : ℂ)) (fun j => (z j : ℂ)) y
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) =
      (Real.exp (-c * (∑ j, (z j - x j)) - c ^ 2 * (n : ℝ) * v / 2) : ℂ) *
        ((Matrix.vandermonde (fun j => (z j : ℂ))).det /
          (Matrix.vandermonde (fun i => (x i : ℂ))).det) := by
  have hxC : Function.Injective (fun i => (x i : ℂ)) := Complex.ofReal_injective.comp hx
  have hw (y : Fin n → ℝ) : finiteComplexGaussianDriftWeight x c z y =
      Complex.exp (-(c : ℂ) * (∑ j, ((z j - x j : ℝ) : ℂ))) *
        ∏ j, Complex.exp (-Complex.I * (c : ℂ) * (y j : ℂ)) := by
    rw [finiteComplexGaussianDriftWeight, ← Complex.exp_sum, ← Complex.exp_add,
      Finset.sum_add_distrib]
    congr 1
    rw [mul_add, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hw, mul_assoc]
  have ht := integral_imaginary_tilt_finiteComplexLagrangeDeterminant_eq_ratio v c hxC
    (fun j => (z j : ℂ))
  simp only [mul_assoc] at ht
  rw [integral_const_mul, ht,
    Matrix.det_vandermonde_add, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  have he : -(c : ℂ) * (∑ j, ((z j - x j : ℝ) : ℂ)) +
      (n : ℂ) * (-((c : ℂ) ^ 2 * v / 2)) =
      ((-c * (∑ j, (z j - x j)) - c ^ 2 * (n : ℝ) * v / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp]
  simp only [mul_assoc]


/-- Terminal position of the finite increment cylinder. -/
def finiteBrownianTerminal {m n : ℕ} (x : Fin n → ℝ)
    (y : Fin m × Fin n → ℝ) : Fin n → ℝ := fun i => x i + ∑ k, y (k, i)

@[fun_prop] theorem measurable_finiteBrownianCylinder {m n : ℕ} (x : Fin n → ℝ) :
    Measurable (finiteBrownianCylinder (m := m) x) := by
  unfold finiteBrownianCylinder
  fun_prop

@[fun_prop] theorem measurable_finiteBrownianTerminal {m n : ℕ} (x : Fin n → ℝ) :
    Measurable (finiteBrownianTerminal (m := m) x) := by
  unfold finiteBrownianTerminal
  fun_prop

/-- The literal common-drift determinant in Theorem 4.5 is integrable for every
bounded measurable cylinder functional. -/
theorem integrable_finiteBrownianCylinder_complex_drift {m n : ℕ}
    (x : Fin n → ℝ) (v : Fin m → ℝ≥0) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    Integrable (fun p : (Fin m × Fin n → ℝ) × (Fin n → ℝ) =>
      G (finiteBrownianCylinder x p.1) *
        (finiteComplexGaussianDriftWeight x c (finiteBrownianTerminal x p.1) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => (finiteBrownianTerminal x p.1 j : ℂ)) p.2))
      ((Measure.pi (fun a => gaussianReal 0 (v a.1))).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k)))) :=
  integrable_complex_drift_finiteComplexLagrangeDeterminant_of_terminal_law
    (Measure.pi (fun a : Fin m × Fin n => gaussianReal 0 (v a.1))) (∑ k, v k) c x
    (finiteBrownianTerminal x) (measurePreserving_finiteGaussian_terminal x v)
    (fun y => G (finiteBrownianCylinder x y)) (hG.comp (measurable_finiteBrownianCylinder x)) C
    (fun _ => hC _)

/-- Actual finite-cylinder common-drift complex Brownian identity. The real
and imaginary exponential factors and their terminal argument shifts cancel,
leaving exactly the common `-c t` shift in the path observable. -/
theorem integral_finiteBrownianCylinder_complex_drift {m n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (v : Fin m → ℝ≥0) (c : ℝ)
    (G : (Fin m → Fin n → ℝ) → ℂ) (hG : Measurable G)
    (C : ℝ) (hC : ∀ q, ‖G q‖ ≤ C) :
    (∫ p : (Fin m × Fin n → ℝ) × (Fin n → ℝ),
      G (finiteBrownianCylinder x p.1) *
        (finiteComplexGaussianDriftWeight x c (finiteBrownianTerminal x p.1) p.2 *
          finiteComplexLagrangeDeterminant (fun i => (x i : ℂ))
            (fun j => (finiteBrownianTerminal x p.1 j : ℂ)) p.2)
      ∂(Measure.pi (fun a => gaussianReal 0 (v a.1))).prod
        (Measure.pi (fun _ : Fin n => gaussianReal 0 (∑ k, v k)))) =
      ∫ y : Fin m × Fin n → ℝ,
        G (fun k i => finiteBrownianCylinder x y k i - c * (∑ j ∈ Finset.Iic k, (v j : ℝ))) *
          ((Matrix.vandermonde (fun j => (finiteBrownianTerminal x y j : ℂ))).det /
            (Matrix.vandermonde (fun i => (x i : ℂ))).det)
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := by
  let H : (Fin m × Fin n → ℝ) → ℂ := fun y =>
    G (finiteBrownianCylinder x y) *
      ((Matrix.vandermonde (fun j => (finiteBrownianTerminal x y j : ℂ))).det /
        (Matrix.vandermonde (fun i => (x i : ℂ))).det)
  have hH : Measurable H := by
    unfold H
    apply Measurable.mul (hG.comp (measurable_finiteBrownianCylinder x))
    simp only [Matrix.det_vandermonde]
    fun_prop
  have htime : (∑ a : Fin m × Fin n, (v a.1 : ℝ)) = (n : ℝ) * (∑ k, v k : ℝ≥0) := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, NNReal.coe_sum]
  have hsum (y : Fin m × Fin n → ℝ) :
      (∑ i, (finiteBrownianTerminal x y i - x i)) = ∑ a, y a := by
    simp only [finiteBrownianTerminal, add_sub_cancel_left, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hCM := integral_finite_gaussian_common_drift_exp
    (fun a : Fin m × Fin n => v a.1) (-c) H hH.aestronglyMeasurable
  calc
    _ = ∫ y : Fin m × Fin n → ℝ,
        (Real.exp (-c * (∑ a, y a) - (-c) ^ 2 * (∑ a : Fin m × Fin n, (v a.1 : ℝ)) / 2) : ℂ) * H y
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := by
      rw [integral_prod _ (integrable_finiteBrownianCylinder_complex_drift x v c G hG C hC)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [integral_const_mul,
          integral_complex_drift_finiteComplexLagrangeDeterminant_imaginary (∑ k, v k) c hx]
        simp only [hsum, htime, neg_sq, H, mul_assoc]
        ring
    _ = ∫ y : Fin m × Fin n → ℝ, H (fun a => -c * v a.1 + y a)
        ∂Measure.pi (fun a => gaussianReal 0 (v a.1)) := hCM
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only [H]
        have hpath : finiteBrownianCylinder x (fun a => -c * v a.1 + y a) =
            fun k i => finiteBrownianCylinder x y k i - c * (∑ j ∈ Finset.Iic k, (v j : ℝ)) := by
          rw [finiteBrownianCylinder_common_drift]
          simp only [neg_mul, sub_eq_add_neg]
        have hterm : (fun j => (finiteBrownianTerminal x (fun a => -c * v a.1 + y a) j : ℂ)) =
            fun j => (finiteBrownianTerminal x y j : ℂ) + ((-c * (∑ k, v k : ℝ≥0) : ℝ) : ℂ) := by
          ext j
          simp only [finiteBrownianTerminal, Finset.sum_add_distrib, ← Finset.mul_sum, NNReal.coe_sum]
          push_cast
          ring
        rw [hpath, hterm, Matrix.det_vandermonde_add]

end
end InfiniteDyson
