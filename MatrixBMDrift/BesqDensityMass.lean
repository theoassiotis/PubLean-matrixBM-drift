module

public import MatrixBMDrift.BesselAnalysis
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! The noncentral Poisson--gamma identification of the literal BESQ density
from arXiv:2107.05028v2, equation (2), including the starting point zero. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MatrixBMDrift

noncomputable def poissonWeight (r : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-r) * r^m / (m.factorial : ℝ)

private theorem bessel_gamma_prefactor {τ y : ℝ} (hτ : 0 < τ) (hy : 0 < y) (ν : ℝ) :
    (2 * τ)⁻¹ * (y / τ)^ν * ((2 : ℝ)^ν)⁻¹ = ((2 * τ)⁻¹)^(ν + 1) * y^ν := by
  rw [Real.rpow_add (by positivity : 0 < (2 * τ)⁻¹), Real.rpow_one,
    Real.inv_rpow (by positivity : 0 ≤ 2 * τ),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ.le,
    Real.div_rpow hy.le hτ.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem besq_gamma_term {τ y : ℝ} (hτ : 0 < τ) (hy : 0 < y)
    (ν x : ℝ) (m : ℕ) :
    (2 * τ)⁻¹ * (y / τ)^ν * Real.exp (-(x + y) / (2 * τ)) *
      ((x * y / τ^2)^m / ((2 : ℝ)^(2 * (m : ℝ) + ν) *
        (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))) =
      poissonWeight (x / (2 * τ)) m *
        gammaPDFReal ((m : ℝ) + ν + 1) ((2 * τ)⁻¹) y := by
  have hp := bessel_gamma_prefactor hτ hy ν
  have hexp : Real.exp (-(x + y) / (2 * τ)) =
      Real.exp (-(x / (2 * τ))) * Real.exp (-((2 * τ)⁻¹ * y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (2 : ℝ)^(2 * (m : ℝ) + ν) = (4 : ℝ)^m * (2 : ℝ)^ν := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, Real.rpow_natCast]
    norm_num
  have hm : (x * y / τ^2)^m / (4 : ℝ)^m =
      (x / (2 * τ))^m * ((2 * τ)⁻¹)^m * y^m := by
    rw [← div_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
    ring
  unfold poissonWeight gammaPDFReal
  rw [ite_eq_left hy.le, hpow,
    show (m : ℝ) + ν + 1 = (ν + 1) + (m : ℝ) by ring,
    show (ν + 1) + (m : ℝ) - 1 = ν + (m : ℝ) by ring,
    Real.rpow_add (by positivity : 0 < (2 * τ)⁻¹), Real.rpow_natCast,
    Real.rpow_add hy, Real.rpow_natCast]
  rw [show (ν + 1) + (m : ℝ) = (m : ℝ) + ν + 1 by ring]
  rw [hexp]
  linear_combination
    (Real.exp (-(x / (2 * τ))) * Real.exp (-((2 * τ)⁻¹ * y)) *
      (m.factorial : ℝ)⁻¹ * (Real.Gamma ((m : ℝ) + ν + 1))⁻¹) *
      ((x * y / τ^2)^m / (4 : ℝ)^m) * hp +
    (Real.exp (-(x / (2 * τ))) * Real.exp (-((2 * τ)⁻¹ * y)) *
      (m.factorial : ℝ)⁻¹ * (Real.Gamma ((m : ℝ) + ν + 1))⁻¹) *
      (((2 * τ)⁻¹)^(ν + 1) * y^ν) * hm

theorem poissonWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ poissonWeight r m := by
  unfold poissonWeight
  positivity

theorem hasSum_poissonWeight {r : ℝ} (hr : 0 ≤ r) : HasSum (poissonWeight r) 1 := by
  change HasSum (fun m : ℕ => Real.exp (-r) * r^m / (m.factorial : ℝ)) 1
  exact hasSum_one_poissonMeasure (⟨r, hr⟩ : ℝ≥0)

/-- The literal formula (2) is the Poisson mixture of gamma densities.
The algebra includes `x = 0`, with no limiting interpretation. -/
theorem besqDensity_eq_poisson_gamma (ν x : ℝ) (t : Time) (ht : 0 < t)
    {y : ℝ} (hy : 0 < y) :
    besqDensity ν t x y = ∑' m : ℕ,
      poissonWeight (x / (2 * (t : ℝ))) m *
        gammaPDFReal ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  unfold besqDensity besselSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  exact besq_gamma_term hτ hy ν x m

theorem summable_besqGammaTerms {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) (t : Time) (ht : 0 < t)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ => poissonWeight (x / (2 * (t : ℝ))) m *
      gammaPDFReal ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y) := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  apply ((summable_besselSeries hν (x * y / (t : ℝ)^2)).mul_left
    ((2 * (t : ℝ))⁻¹ * (y / (t : ℝ))^ν *
      Real.exp (-(x + y) / (2 * (t : ℝ))))).congr
  intro m
  exact besq_gamma_term hτ hy ν x m

theorem besqDensity_pos {ν x y : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hy : 0 < y)
    (t : Time) (ht : 0 < t) : 0 < besqDensity ν t x y := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  unfold besqDensity
  apply mul_pos
  · apply mul_pos
    · exact mul_pos (inv_pos.mpr (by positivity))
        (Real.rpow_pos_of_pos (div_pos hy hτ) _)
    · exact Real.exp_pos _
  · exact besselSeries_pos hν (div_nonneg (mul_nonneg hx hy.le) (sq_nonneg _))

theorem besqDensity_eq_poisson_gamma_ennreal {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (besqDensity ν t x y) = ∑' m : ℕ,
      ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) *
        gammaPDF ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : 0 ≤ x / (2 * (t : ℝ)) := div_nonneg hx (by positivity)
  rw [besqDensity_eq_poisson_gamma ν x t ht hy,
    ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (poissonWeight_nonneg hr m)
        (gammaPDFReal_nonneg (by positivity) (by positivity) y))
      (summable_besqGammaTerms hν x t ht hy)]
  apply tsum_congr
  intro m
  exact ENNReal.ofReal_mul (poissonWeight_nonneg hr m)

private theorem lintegral_gammaPDF_Ioi_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ y in Ioi (0 : ℝ), gammaPDF a r y) = 1 := by
  have h := lintegral_add_compl (μ := volume) (s := Iio (0 : ℝ)) (gammaPDF a r) measurableSet_Iio
  rw [compl_Iio, lintegral_gammaPDF_of_nonpos (le_refl 0), zero_add,
    lintegral_gammaPDF_eq_one ha hr] at h
  simpa only [restrict_Ioi_eq_restrict_Ici] using h

/-- Unit mass on the open positive endpoint space, also for the starting point zero. -/
theorem lintegral_besqDensity_eq_one {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besqDensity ν t x y)) = 1 := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : 0 ≤ x / (2 * (t : ℝ)) := div_nonneg hx (by positivity)
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (besqDensity ν t x y)) =
      ∫⁻ y in Ioi (0 : ℝ), ∑' m : ℕ,
        ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) *
          gammaPDF ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact besqDensity_eq_poisson_gamma_ennreal hν hx t ht hy
  rw [heq, lintegral_tsum]
  · have hm (m : ℕ) : (∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) *
          gammaPDF ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y) =
        ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gammaPDF_Ioi_eq_one (by positivity) (by positivity), mul_one]
    simp_rw [hm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg hr) (hasSum_poissonWeight hr).summable,
      (hasSum_poissonWeight hr).tsum_eq]
    simp
  · intro m
    exact (measurable_const.mul
      (measurable_gammaPDFReal ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹)).ennreal_ofReal).aemeasurable

/-- Multiplying a Gamma density by a Laplace factor shifts its rate. -/
theorem exp_mul_gammaPDFReal {a r u y : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) :
    Real.exp (-u * y) * gammaPDFReal a r y =
      (r / (r + u))^a * gammaPDFReal a (r + u) y := by
  have hru : 0 < r + u := by linarith
  have he : Real.exp (-u * y) * Real.exp (-(r * y)) = Real.exp (-((r + u) * y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold gammaPDFReal
  split_ifs with hy
  · calc
      _ = (r^a / Real.Gamma a * y^(a - 1)) *
          (Real.exp (-u * y) * Real.exp (-(r * y))) := by ring
      _ = (r^a / Real.Gamma a * y^(a - 1)) * Real.exp (-((r + u) * y)) := by rw [he]
      _ = _ := by
        rw [Real.div_rpow hr.le hru.le]
        field_simp [(Real.rpow_pos_of_pos hru a).ne', (Real.Gamma_pos_of_pos ha).ne']
  · simp

private theorem lintegral_exp_gammaPDF {a r u : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y)) * gammaPDF a r y) =
      ENNReal.ofReal ((r / (r + u))^a) := by
  have hru : 0 < r + u := by linarith
  have heq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y)) * gammaPDF a r y) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((r / (r + u))^a) * gammaPDF a (r + u) y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change ENNReal.ofReal (Real.exp (-u * y)) * ENNReal.ofReal (gammaPDFReal a r y) =
      ENNReal.ofReal ((r / (r + u))^a) * ENNReal.ofReal (gammaPDFReal a (r + u) y)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, exp_mul_gammaPDFReal ha hr hu,
      ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hru.le) _)]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_Ioi_eq_one ha hru, mul_one]

private theorem poissonWeight_mul_rpow (lam q ν : ℝ) (hq : 0 < q) (m : ℕ) :
    poissonWeight lam m * q ^ ((m : ℝ) + ν + 1) =
      (q^(ν + 1) * Real.exp (lam * (q - 1))) * poissonWeight (lam * q) m := by
  have he : Real.exp (lam * (q - 1)) * Real.exp (-(lam * q)) = Real.exp (-lam) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold poissonWeight
  rw [show (m : ℝ) + ν + 1 = (ν + 1) + (m : ℝ) by ring,
    Real.rpow_add hq, Real.rpow_natCast, mul_pow]
  linear_combination -(q^(ν + 1) * lam^m * q^m / (m.factorial : ℝ)) * he

private theorem hasSum_poissonWeight_mul_rpow {lam q : ℝ} (hlam : 0 ≤ lam) (hq : 0 < q) (ν : ℝ) :
    HasSum (fun m : ℕ => poissonWeight lam m * q ^ ((m : ℝ) + ν + 1))
      (q^(ν + 1) * Real.exp (lam * (q - 1))) := by
  have h := (hasSum_poissonWeight (mul_nonneg hlam hq.le)).mul_left
    (q^(ν + 1) * Real.exp (lam * (q - 1)))
  simp only [mul_one] at h
  exact h.congr_fun (fun m => poissonWeight_mul_rpow lam q ν hq m)

private theorem lintegral_poisson_gamma_laplace {ν lam r u : ℝ}
    (hν : 0 ≤ ν) (hlam : 0 ≤ lam) (hr : 0 < r) (hu : 0 ≤ u) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y)) *
      ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) *
        gammaPDF ((m : ℝ) + ν + 1) r y) =
      ENNReal.ofReal ((r / (r + u))^(ν + 1) *
        Real.exp (lam * (r / (r + u) - 1))) := by
  have hq : 0 < r / (r + u) := div_pos hr (by linarith)
  have heq : (fun y : ℝ => ENNReal.ofReal (Real.exp (-u * y)) *
      ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) *
        gammaPDF ((m : ℝ) + ν + 1) r y) =
      (fun y : ℝ => ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m) *
        (ENNReal.ofReal (Real.exp (-u * y)) * gammaPDF ((m : ℝ) + ν + 1) r y)) := by
    funext y
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro m
    ac_rfl
  rw [heq, lintegral_tsum]
  · have hm (m : ℕ) : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (poissonWeight lam m) *
        (ENNReal.ofReal (Real.exp (-u * y)) * gammaPDF ((m : ℝ) + ν + 1) r y)) =
        ENNReal.ofReal (poissonWeight lam m) * ENNReal.ofReal ((r / (r + u))^((m : ℝ) + ν + 1)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_exp_gammaPDF (by positivity) hr hu]
    simp_rw [hm]
    calc
      _ = ∑' m : ℕ, ENNReal.ofReal (poissonWeight lam m * (r / (r + u))^((m : ℝ) + ν + 1)) :=
        tsum_congr (fun m => (ENNReal.ofReal_mul (poissonWeight_nonneg hlam m)).symm)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun m => mul_nonneg (poissonWeight_nonneg hlam m) (Real.rpow_nonneg hq.le _))
          (hasSum_poissonWeight_mul_rpow hlam hq ν).summable,
          (hasSum_poissonWeight_mul_rpow hlam hq ν).tsum_eq]
  · intro m
    have he : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-u * y))) := by fun_prop
    exact (measurable_const.mul (he.mul
      (measurable_gammaPDFReal ((m : ℝ) + ν + 1) r).ennreal_ofReal)).aemeasurable

/-- Laplace transform of the BESQ density, obtained by gamma integration and
Poisson normalization, without stochastic-process assumptions. -/
theorem lintegral_besqDensity_laplace {ν x u : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (t : Time) (ht : 0 < t) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y) * besqDensity ν t x y)) =
      ENNReal.ofReal ((1 + 2 * (t : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * (t : ℝ) * u))) := by
  have hτ : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : 0 < (2 * (t : ℝ))⁻¹ := by positivity
  have hlam : 0 ≤ x / (2 * (t : ℝ)) := by positivity
  have hD : 0 < 1 + 2 * (t : ℝ) * u := by positivity
  have hq : (2 * (t : ℝ))⁻¹ / ((2 * (t : ℝ))⁻¹ + u) =
      (1 + 2 * (t : ℝ) * u)⁻¹ := by
    field_simp [hτ.ne', hD.ne']
  have he : (x / (2 * (t : ℝ))) * ((1 + 2 * (t : ℝ) * u)⁻¹ - 1) =
      -x * u / (1 + 2 * (t : ℝ) * u) := by
    field_simp [hτ.ne', hD.ne']
    ring
  calc
    _ = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * y)) *
        ∑' m : ℕ, ENNReal.ofReal (poissonWeight (x / (2 * (t : ℝ))) m) *
          gammaPDF ((m : ℝ) + ν + 1) ((2 * (t : ℝ))⁻¹) y := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        besqDensity_eq_poisson_gamma_ennreal hν hx t ht hy]
    _ = ENNReal.ofReal
        (((2 * (t : ℝ))⁻¹ / ((2 * (t : ℝ))⁻¹ + u))^(ν + 1) *
          Real.exp ((x / (2 * (t : ℝ))) * ((2 * (t : ℝ))⁻¹ / ((2 * (t : ℝ))⁻¹ + u) - 1))) :=
      lintegral_poisson_gamma_laplace hν hlam hr hu
    _ = _ := by
      simp only [hq]
      rw [he, Real.inv_rpow hD.le, show -ν - 1 = -(ν + 1) by ring, Real.rpow_neg hD.le]

theorem continuous_besqDensity {ν : ℝ} (hν : 0 ≤ ν) (t : Time) (x : ℝ) :
    Continuous (besqDensity ν t x) := by
  have hp : Continuous (fun y : ℝ => (y / (t : ℝ))^ν) :=
    (Real.continuous_rpow_const hν).comp (continuous_id.div_const (t : ℝ))
  have he : Continuous (fun y : ℝ => Real.exp (-(x + y) / (2 * (t : ℝ)))) := by fun_prop
  have hs : Continuous (fun y : ℝ => besselSeries ν (x * y / (t : ℝ)^2)) :=
    (contDiff_besselSeries hν).continuous.comp (by fun_prop)
  exact ((continuous_const.mul hp).mul he).mul hs

theorem integrableOn_besqDensity {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) : IntegrableOn (besqDensity ν t x) (Ioi 0) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] besqDensity ν t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (besqDensity_pos hν hx hy t ht).le
  apply (lintegral_ofReal_ne_top_iff_integrable
    (continuous_besqDensity hν t x).aestronglyMeasurable hn).mp
  rw [lintegral_besqDensity_eq_one hν hx t ht]
  norm_num

theorem hasDensityOn_besqDensity {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    HasDensityOn (densityOn volume (Ioi 0) (besqDensity ν t x))
      volume (Ioi 0) (besqDensity ν t x) := by
  refine ⟨(continuous_besqDensity hν t x).measurable.aemeasurable, ?_, rfl⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (besqDensity_pos hν hx hy t ht).le

theorem isProbabilityMeasure_besqDensity {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) :
    IsProbabilityMeasure (densityOn volume (Ioi 0) (besqDensity ν t x)) where
  measure_univ := by
    rw [densityOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_besqDensity_eq_one hν hx t ht

theorem integral_besqDensity_laplace {ν x u : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (t : Time) (ht : 0 < t) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-u * y) * besqDensity ν t x y) =
      (1 + 2 * (t : ℝ) * u)^(-ν - 1) *
        Real.exp (-x * u / (1 + 2 * (t : ℝ) * u)) := by
  have he : Continuous (fun y : ℝ => Real.exp (-u * y) * besqDensity ν t x y) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-u * y))).mul
      (continuous_besqDensity hν t x)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y : ℝ => Real.exp (-u * y) * besqDensity ν t x y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.exp_pos _).le (besqDensity_pos hν hx hy t ht).le
  rw [integral_eq_lintegral_of_nonneg_ae hn he.aestronglyMeasurable,
    lintegral_besqDensity_laplace hν hx hu t ht, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem integral_besqDensity_eq_one {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) : (∫ y in Ioi (0 : ℝ), besqDensity ν t x y) = 1 := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, add_zero,
    Real.one_rpow, zero_div] using integral_besqDensity_laplace hν hx (le_refl 0) t ht

end MatrixBMDrift
