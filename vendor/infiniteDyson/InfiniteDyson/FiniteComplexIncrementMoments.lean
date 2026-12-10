module

public import InfiniteDyson.FiniteGaussianIncrements
public import InfiniteDyson.FiniteComplexBrownianDeterminant
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Elementary finite Gaussian increment moments in the proof of the uniform
linear-statistic moment estimate, arXiv:2609.26386v1, Lemma 4.7, (4.16).
(The current pinned HTML numbers the path-space section as Section 4.)
The constants below are genuine finite standard Gaussian moments. All
identities include zero elapsed time and empty products. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal BigOperators Topology CompactlySupported
namespace InfiniteDyson

/-- The finite constant in the even real Gaussian moment. -/
def gaussianEvenMoment (p : ℕ) : ℝ := ∫ y : ℝ, y ^ (2 * p) ∂gaussianReal 0 1

theorem gaussianEvenMoment_nonneg (p : ℕ) : 0 ≤ gaussianEvenMoment p :=
  integral_nonneg fun y => pow_nonneg (sq_nonneg y) p |>.trans_eq (pow_mul y 2 p).symm

@[simp] theorem gaussianEvenMoment_one : gaussianEvenMoment 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one, gaussianEvenMoment,
    Nat.reduceMul, pow_one] using h

@[simp] theorem gaussianEvenMoment_two : gaussianEvenMoment 2 = 3 := by
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have h1 (t : ℝ) : HasDerivAt f (t * f t) t := by
    convert! (((hasDerivAt_id t).pow 2).div_const 2).exp using 1; dsimp [f]; ring
  have h2 (t : ℝ) : HasDerivAt (fun t => t * f t) ((1 + t ^ 2) * f t) t := by
    convert! (hasDerivAt_id t).mul (h1 t) using 1; dsimp only [id_eq, Pi.add_apply, Pi.pow_apply]; ring
  have h3 (t : ℝ) : HasDerivAt (fun t => (1 + t ^ 2) * f t) ((3 * t + t ^ 3) * f t) t := by
    convert! ((hasDerivAt_const t 1).add ((hasDerivAt_id t).pow 2)).mul (h1 t) using 1; dsimp only [id_eq, Pi.add_apply, Pi.pow_apply]; ring
  have h4 : HasDerivAt (fun t => (3 * t + t ^ 3) * f t) 3 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).const_mul 3).add ((hasDerivAt_id 0).pow 3)).mul (h1 0) using 1;
      norm_num [f]
  have hd1 : deriv f = fun t => t * f t := funext fun t => (h1 t).deriv
  have hd2 : deriv (fun t => t * f t) = fun t => (1 + t ^ 2) * f t := funext fun t => (h2 t).deriv
  have hd3 : deriv (fun t => (1 + t ^ 2) * f t) = fun t => (3 * t + t ^ 3) * f t :=
    funext fun t => (h3 t).deriv
  unfold gaussianEvenMoment
  norm_num only [Nat.reduceMul]
  have hm := iteratedDeriv_mgf_zero (X := fun y : ℝ => y) (μ := gaussianReal 0 1) (n := 4) (by simp)
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
  change iteratedDeriv 4 f 0 = 3
  simpa only [show 4 = 3+1 from rfl, iteratedDeriv_succ', hd1,
    show 3 = 2+1 from rfl, show 2 = 1+1 from rfl, iteratedDeriv_one, iteratedDeriv_zero, hd2, hd3] using h4.deriv

/-- Multiplication by the square root realizes the exact variance change,
including variance zero. -/
theorem measurePreserving_gaussian_sqrt_scale (v : ℝ≥0) :
    MeasurePreserving (fun y : ℝ => Real.sqrt v * y) (gaussianReal 0 1) (gaussianReal 0 v) := by
  refine ⟨by fun_prop, ?_⟩
  have hv : (⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply Subtype.ext
    exact Real.sq_sqrt v.coe_nonneg
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1

/-- Exact even Gaussian moment with variance parameter `v`. -/
theorem integral_gaussian_even_pow (v : ℝ≥0) (p : ℕ) :
    (∫ y : ℝ, y ^ (2 * p) ∂gaussianReal 0 v) =
      gaussianEvenMoment p * (v : ℝ) ^ p := by
  rw [← (measurePreserving_gaussian_sqrt_scale v).hasLaw.integral_comp
    (f := fun y : ℝ => y ^ (2 * p)) (by fun_prop)]
  dsimp only [Function.comp_def]
  simp only [mul_pow, integral_const_mul]
  rw [pow_mul, Real.sq_sqrt v.coe_nonneg]
  exact mul_comm _ _

/-- Exact independent finite product moment, with arbitrary even exponents. -/
theorem integral_pi_gaussian_even_prod {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (p : ι → ℕ) :
    (∫ y : ι → ℝ, ∏ i, y i ^ (2 * p i) ∂Measure.pi (fun _ => gaussianReal 0 v)) =
      (∏ i, gaussianEvenMoment (p i)) * (v : ℝ) ^ (∑ i, p i) := by
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) => y ^ (2 * p i))]
  simp_rw [integral_gaussian_even_pow]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

/-- The finite independent product moment is genuinely integrable. -/
theorem integrable_pi_gaussian_even_prod {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (p : ι → ℕ) :
    Integrable (fun y : ι → ℝ => ∏ i, y i ^ (2 * p i))
      (Measure.pi (fun _ => gaussianReal 0 v)) :=
  Integrable.fintype_prod fun _i => InterlacingDiffusions.integrable_pow_gaussianReal 0 v _

/-- Circular complex standard Gaussian moment, finite in every even order. -/
def complexGaussianEvenMoment (p : ℕ) : ℝ :=
  ∫ y : ℝ × ℝ, ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ (2 * p)
    ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

theorem complexGaussianEvenMoment_nonneg (p : ℕ) : 0 ≤ complexGaussianEvenMoment p :=
  integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

theorem integrable_complex_gaussian_even_norm (v : ℝ≥0) (p : ℕ) :
    Integrable (fun y : ℝ × ℝ => ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ (2 * p))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  simpa only [norm_pow] using (integrable_complex_gaussian_pair_pow 0 v (2 * p)).norm

/-- With independent unit-variance real and imaginary coordinates, the
complex fourth norm moment is eight (there is no factor one-half in either
coordinate variance). -/
@[simp] theorem complexGaussianEvenMoment_two : complexGaussianEvenMoment 2 = 8 := by
  have hi2 := InterlacingDiffusions.integrable_pow_gaussianReal 0 1 2
  have hi4 := InterlacingDiffusions.integrable_pow_gaussianReal 0 1 4
  have h2 : (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1) = 1 := gaussianEvenMoment_one
  have h4 : (∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1) = 3 := gaussianEvenMoment_two
  have he (y : ℝ × ℝ) : ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ 4 =
      y.1 ^ 4 + 2 * (y.1 ^ 2 * y.2 ^ 2) + y.2 ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul,
      sub_zero, zero_add, add_zero]
    ring
  unfold complexGaussianEvenMoment
  simp only [Nat.reduceMul]
  simp_rw [he]
  have hA : Integrable (fun y : ℝ × ℝ => y.1 ^ 4) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hi4.comp_fst _
  have hB : Integrable (fun y : ℝ × ℝ => 2 * (y.1 ^ 2 * y.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi2.mul_prod hi2).const_mul 2
  have hC : Integrable (fun y : ℝ × ℝ => y.2 ^ 4) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hi4.comp_snd _
  have hAB : Integrable (fun y : ℝ × ℝ => y.1 ^ 4 + 2 * (y.1 ^ 2 * y.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hA.add hB
  rw [integral_add hAB hC, integral_add hA hB, integral_const_mul,
    integral_prod_mul (fun y : ℝ => y ^ 2) (fun y : ℝ => y ^ 2),
    integral_fun_fst (fun y : ℝ => y ^ 4), integral_fun_snd (fun y : ℝ => y ^ 4), h2, h4]
  norm_num

/-- Exact norm moment of a complex Gaussian increment with independent
standard real and imaginary parts. The variance `v` belongs to each part. -/
theorem integral_complex_gaussian_even_norm (v : ℝ≥0) (p : ℕ) :
    (∫ y : ℝ × ℝ, ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ (2 * p)
      ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) =
      complexGaussianEvenMoment p * (v : ℝ) ^ p := by
  have hscale := (measurePreserving_gaussian_sqrt_scale v).prod
    (measurePreserving_gaussian_sqrt_scale v)
  rw [← hscale.hasLaw.integral_comp (f := fun y : ℝ × ℝ =>
    ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ (2 * p)) (by fun_prop)]
  dsimp only [Function.comp_def]
  have he (y : ℝ × ℝ) :
      ((Real.sqrt (v : ℝ) * y.1 : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (v : ℝ) * y.2 : ℝ) : ℂ) =
      (Real.sqrt (v : ℝ) : ℂ) * ((y.1 : ℂ) + Complex.I * (y.2 : ℂ)) := by push_cast; ring
  change (∫ y : ℝ × ℝ, ‖((Real.sqrt (v : ℝ) * y.1 : ℝ) : ℂ) +
    Complex.I * ((Real.sqrt (v : ℝ) * y.2 : ℝ) : ℂ)‖ ^ (2 * p)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  simp_rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [integral_const_mul, pow_mul, Real.sq_sqrt v.coe_nonneg]
  exact mul_comm _ _

/-- Exact complex finite product moment, ready for an actual Gaussian
increment-law pushforward. -/
theorem integral_pi_complex_gaussian_even_prod {ι : Type*} [Fintype ι]
    (v : ℝ≥0) (p : ι → ℕ) :
    (∫ y : ι → ℝ × ℝ,
      ∏ i, ‖((y i).1 : ℂ) + Complex.I * ((y i).2 : ℂ)‖ ^ (2 * p i)
      ∂Measure.pi (fun _ => (gaussianReal 0 v).prod (gaussianReal 0 v))) =
      (∏ i, complexGaussianEvenMoment (p i)) * (v : ℝ) ^ (∑ i, p i) := by
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ × ℝ) =>
    ‖(y.1 : ℂ) + Complex.I * (y.2 : ℂ)‖ ^ (2 * p i))]
  simp_rw [integral_complex_gaussian_even_norm]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

/-- Distinct real Brownian drivers have the literal independent Gaussian
law for their simultaneous increments, including zero elapsed time. -/
theorem BrownianFamily.hasLaw_finite_increments {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => fun i => B (ℓ i) t ω - B (ℓ i) s ω)
      (Measure.pi (fun _ : ι => gaussianReal 0 (t - s))) P := by
  apply iIndepFun.hasLaw_pi
  · intro i
    simpa only [add_tsub_cancel_of_le hst] using
      ((hB.1 (ℓ i)).1.toIsPreBrownianReal.shift s).hasLaw_eval (t - s)
  · exact (hB.2.1.precomp hℓ).comp
      (fun _ (z : Time → ℝ) => z t - z s) (by intro i; fun_prop)

/-- Exact all-even-order real Brownian product moment. This is the first
factor in source (4.16), before taking its square root. -/
theorem BrownianFamily.integral_even_increment_prod {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ) {s t : Time} (hst : s ≤ t) (p : ι → ℕ) :
    (∫ ω, ∏ i, ‖B (ℓ i) t ω - B (ℓ i) s ω‖ ^ (2 * p i) ∂P) =
      (∏ i, gaussianEvenMoment (p i)) * ((t - s : Time) : ℝ) ^ (∑ i, p i) := by
  have hLaw := hB.hasLaw_finite_increments ℓ hℓ hst
  have h := hLaw.integral_comp (f := fun y : ι → ℝ => ∏ i, y i ^ (2 * p i))
    (integrable_pi_gaussian_even_prod (t - s) p).aestronglyMeasurable
  simpa only [Function.comp_def, Real.norm_eq_abs, pow_abs_two_mul,
    integral_pi_gaussian_even_prod] using h

theorem BrownianFamily.integrable_even_increment_prod {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ) {s t : Time} (hst : s ≤ t) (p : ι → ℕ) :
    Integrable (fun ω => ∏ i, ‖B (ℓ i) t ω - B (ℓ i) s ω‖ ^ (2 * p i)) P := by
  simpa only [Function.comp_def, Real.norm_eq_abs, pow_abs_two_mul] using
    (hB.hasLaw_finite_increments ℓ hℓ hst).integrable_comp
      (integrable_pi_gaussian_even_prod (t - s) p)

/-- A uniform even-product estimate for arbitrary Lipschitz test increments.
Its constant depends only on the exponents and Lipschitz constants, and is
independent of the initial positions and absolute observation times. -/
theorem BrownianFamily.integral_lipschitz_increment_prod_le {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ) {s t : Time} (hst : s ≤ t)
    (p : ι → ℕ) (x : ι → ℝ) (L : ι → ℝ≥0) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i, LipschitzWith (L i) (φ i)) :
    Integrable (fun ω => ∏ i, ‖φ i (x i + B (ℓ i) t ω) -
      φ i (x i + B (ℓ i) s ω)‖ ^ (2 * p i)) P ∧
    (∫ ω, ∏ i, ‖φ i (x i + B (ℓ i) t ω) -
      φ i (x i + B (ℓ i) s ω)‖ ^ (2 * p i) ∂P) ≤
      (∏ i, (L i : ℝ) ^ (2 * p i) * gaussianEvenMoment (p i)) *
        ((t - s : Time) : ℝ) ^ (∑ i, p i) := by
  let A : Ω → ℝ := fun ω => ∏ i, ‖φ i (x i + B (ℓ i) t ω) -
    φ i (x i + B (ℓ i) s ω)‖ ^ (2 * p i)
  let D : Ω → ℝ := fun ω => ∏ i, ‖B (ℓ i) t ω - B (ℓ i) s ω‖ ^ (2 * p i)
  let C : ℝ := ∏ i, (L i : ℝ) ^ (2 * p i)
  have hbound (ω : Ω) : A ω ≤ C * D ω := by
    calc
      _ ≤ ∏ i, ((L i : ℝ) * ‖B (ℓ i) t ω - B (ℓ i) s ω‖) ^ (2 * p i) := by
        apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using
          (hφ i).dist_le_mul (x i + B (ℓ i) t ω) (x i + B (ℓ i) s ω)
      _ = _ := by simp only [mul_pow, Finset.prod_mul_distrib, C, D]
  have hAm : AEStronglyMeasurable A P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    have hs := (hB.stronglyAdapted (ℓ i) s).measurable.mono (F.le _) le_rfl
    have ht := (hB.stronglyAdapted (ℓ i) t).measurable.mono (F.le _) le_rfl
    exact (((hφ i).continuous.measurable.comp (measurable_const.add ht)).sub
      ((hφ i).continuous.measurable.comp (measurable_const.add hs))).norm.pow_const _
  have hDi : Integrable D P := hB.integrable_even_increment_prod ℓ hℓ hst p
  have hAi : Integrable A P := (hDi.const_mul C).mono' hAm (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _))]
    exact hbound ω)
  refine ⟨hAi, ?_⟩
  calc
    _ ≤ ∫ ω, C * D ω ∂P := integral_mono hAi (hDi.const_mul C) hbound
    _ = C * ((∏ i, gaussianEvenMoment (p i)) * ((t - s : Time) : ℝ) ^ (∑ i, p i)) := by
      rw [integral_const_mul, hB.integral_even_increment_prod ℓ hℓ hst p]
    _ = _ := by
      dsimp only [C]
      rw [← mul_assoc, ← Finset.prod_mul_distrib]

/-- Pairing the real and imaginary drivers preserves their full independent
Gaussian increment law, rather than merely pairwise independence. -/
theorem BrownianFamily.hasLaw_paired_finite_increments {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (re im : ι → ℤ) (hinj : Function.Injective (Sum.elim re im))
    {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => fun i => (B (re i) t ω - B (re i) s ω,
      B (im i) t ω - B (im i) s ω))
      (Measure.pi (fun _ : ι => (gaussianReal 0 (t - s)).prod (gaussianReal 0 (t - s)))) P := by
  have hLaw := hB.hasLaw_finite_increments (Sum.elim re im) hinj hst
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hsplit := measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => gaussianReal 0 (t - s))
  have hpair := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 (t - s)) (fun _ => gaussianReal 0 (t - s))).symm E
  exact (hpair.comp hsplit).hasLaw.comp hLaw

/-- Actual complex Brownian product moments in every even order. Real and
imaginary coordinates are independent standard Brownian drivers. -/
theorem BrownianFamily.integral_complex_even_increment_prod {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (re im : ι → ℤ) (hinj : Function.Injective (Sum.elim re im))
    {s t : Time} (hst : s ≤ t) (p : ι → ℕ) :
    (∫ ω, ∏ i, ‖((B (re i) t ω - B (re i) s ω : ℝ) : ℂ) +
      Complex.I * ((B (im i) t ω - B (im i) s ω : ℝ) : ℂ)‖ ^ (2 * p i) ∂P) =
      (∏ i, complexGaussianEvenMoment (p i)) *
        ((t - s : Time) : ℝ) ^ (∑ i, p i) := by
  have hLaw := hB.hasLaw_paired_finite_increments re im hinj hst
  have hi := Integrable.fintype_prod (fun i : ι => integrable_complex_gaussian_even_norm (t - s) (p i))
  have h := hLaw.integral_comp hi.aestronglyMeasurable
  exact h.trans (integral_pi_complex_gaussian_even_prod (t - s) p)

/-- In particular, the fourth moment of a finite product of independent
complex Brownian increments has an explicit dimension-dependent constant. -/
theorem BrownianFamily.integral_fourth_complex_increment_product {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (re im : ι → ℤ) (hinj : Function.Injective (Sum.elim re im))
    {s t : Time} (hst : s ≤ t) :
    (∫ ω, ‖∏ i, (((B (re i) t ω - B (re i) s ω : ℝ) : ℂ) +
      Complex.I * ((B (im i) t ω - B (im i) s ω : ℝ) : ℂ))‖ ^ 4 ∂P) =
      (8 : ℝ) ^ Fintype.card ι *
        ((t - s : Time) : ℝ) ^ (2 * Fintype.card ι) := by
  simpa only [norm_prod, Finset.prod_pow, Nat.reduceMul, Finset.prod_const,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, complexGaussianEvenMoment_two] using
    hB.integral_complex_even_increment_prod re im hinj hst (fun _ => 2)

/-- Genuine integrability accompanies the complex moment identity. -/
theorem BrownianFamily.integrable_complex_even_increment_prod {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (re im : ι → ℤ) (hinj : Function.Injective (Sum.elim re im))
    {s t : Time} (hst : s ≤ t) (p : ι → ℕ) :
    Integrable (fun ω => ∏ i, ‖((B (re i) t ω - B (re i) s ω : ℝ) : ℂ) +
      Complex.I * ((B (im i) t ω - B (im i) s ω : ℝ) : ℂ)‖ ^ (2 * p i)) P :=
  (hB.hasLaw_paired_finite_increments re im hinj hst).integrable_comp
    (Integrable.fintype_prod fun i : ι => integrable_complex_gaussian_even_norm (t - s) (p i))

/-- The first Hölder factor of the source fourth-moment argument has order
`(t-s)^2`, uniformly in every initial position and in every time horizon. -/
theorem BrownianFamily.sqrt_integral_lipschitz_increment_prod_le_of_sum_four
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time mΩ} {B : Particles Ω}
    (hB : BrownianFamily P F B) (ℓ : ι → ℤ) (hℓ : Function.Injective ℓ)
    {s t : Time} (hst : s ≤ t) (p : ι → ℕ) (hp : ∑ i, p i = 4)
    (x : ι → ℝ) (L : ι → ℝ≥0) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i, LipschitzWith (L i) (φ i)) :
    Real.sqrt (∫ ω, ∏ i, ‖φ i (x i + B (ℓ i) t ω) -
      φ i (x i + B (ℓ i) s ω)‖ ^ (2 * p i) ∂P) ≤
      Real.sqrt (∏ i, (L i : ℝ) ^ (2 * p i) * gaussianEvenMoment (p i)) *
        ((t - s : Time) : ℝ) ^ 2 := by
  have h := Real.sqrt_le_sqrt (hB.integral_lipschitz_increment_prod_le ℓ hℓ hst p x L φ hφ).2
  rw [hp, Real.sqrt_mul (Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (L i).coe_nonneg _) (gaussianEvenMoment_nonneg _)),
    show (((t - s : Time) : ℝ) ^ 4) = ((((t - s : Time) : ℝ) ^ 2) ^ 2) by ring,
    Real.sqrt_sq (sq_nonneg _)] at h
  exact h

/-- The elementary real fourth increment bound has the exact Gaussian
constant three and requires no restriction on the deterministic start. -/
theorem BrownianFamily.integral_lipschitz_fourth_increment_le {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (i : ℤ) {s t : Time} (hst : s ≤ t) (x : ℝ) (L : ℝ≥0)
    (φ : ℝ → ℝ) (hφ : LipschitzWith L φ) :
    (∫ ω, ‖φ (x + B i t ω) - φ (x + B i s ω)‖ ^ 4 ∂P) ≤
      3 * (L : ℝ) ^ 4 * ((t - s : Time) : ℝ) ^ 2 := by
  have h := (hB.integral_lipschitz_increment_prod_le
    (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _) hst
    (fun _ => 2) (fun _ => x) (fun _ => L) (fun _ => φ) (fun _ => hφ)).2
  simpa only [Fintype.prod_unique, Fintype.sum_unique, Nat.reduceMul,
    gaussianEvenMoment_two, mul_assoc, mul_comm, mul_left_comm] using h

/-- Integrability of the exact complex fourth-product observable. -/
theorem BrownianFamily.integrable_fourth_complex_increment_product {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (re im : ι → ℤ) (hinj : Function.Injective (Sum.elim re im))
    {s t : Time} (hst : s ≤ t) :
    Integrable (fun ω => ‖∏ i, (((B (re i) t ω - B (re i) s ω : ℝ) : ℂ) +
      Complex.I * ((B (im i) t ω - B (im i) s ω : ℝ) : ℂ))‖ ^ 4) P := by
  simpa only [norm_prod, Finset.prod_pow, Nat.reduceMul] using
    hB.integrable_complex_even_increment_prod re im hinj hst (fun _ => 2)

/-- The source compactly supported `C¹` tests automatically have a finite
global Lipschitz constant: the derivative is continuous and compactly supported. -/
theorem exists_lipschitzWith_of_compactC1 (φ : C_c(ℝ, ℝ))
    (hφ : ContDiff ℝ 1 φ) : ∃ L : ℝ≥0, LipschitzWith L φ := by
  have hc : IsCompact (tsupport (deriv φ)) := φ.hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hφ.continuous_deriv_one.continuousOn
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_deriv_le (hφ.differentiable (by norm_num)) ?_⟩
  intro y
  apply NNReal.coe_le_coe.mp
  change ‖deriv φ y‖ ≤ (Real.toNNReal C : ℝ)
  by_cases hy : y ∈ tsupport (deriv φ)
  · exact (hC y hy).trans (Real.le_coe_toNNReal C)
  · simp only [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact (Real.toNNReal C).coe_nonneg

/-- An actual compactly supported `C¹` test has a uniform fourth Brownian
increment bound, with no extra bounded-derivative or integrability input. -/
theorem BrownianFamily.exists_uniform_fourth_increment_bound_compactC1 {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time mΩ} {B : Particles Ω} (hB : BrownianFamily P F B)
    (φ : C_c(ℝ, ℝ)) (hφ : ContDiff ℝ 1 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℤ) (x : ℝ) (s t : Time), s ≤ t →
      (∫ ω, ‖φ (x + B i t ω) - φ (x + B i s ω)‖ ^ 4 ∂P) ≤
        C * ((t - s : Time) : ℝ) ^ 2 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_compactC1 φ hφ
  exact ⟨3 * (L : ℝ) ^ 4, by positivity,
    fun i x s t hst => hB.integral_lipschitz_fourth_increment_le i hst x L φ hL⟩

end InfiniteDyson
