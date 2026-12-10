module
public import MatrixBMDrift.WideBesqLaplace
public import Mathlib.Probability.Moments.Basic

/-! # Signed exponential moments for actual wide BESQ transition kernels -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators
namespace MatrixBMDrift

theorem besqDensity_mul_exp_neg_of_positive_scale {ν x y u : ℝ} (hy : 0 < y)
    (t : Time) (ht : 0 < t) (hscale : 0 < 1+2*(t : ℝ)*u) :
    let A := 1 + 2 * (t : ℝ) * u
    let s : Time := ⟨(t : ℝ) / A, by positivity⟩
    besqDensity ν t x y * Real.exp (-u * y) =
      (A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s (x / A ^ 2) y := by
  let A := 1 + 2 * (t : ℝ) * u
  have hA : 0 < A := hscale
  have ht' : 0 < (t : ℝ) := ht
  let s : Time := ⟨(t : ℝ) / A, (div_pos ht' hA).le⟩
  have hs : (s : ℝ) = (t : ℝ) / A := rfl
  have hscale : (2 * (s : ℝ))⁻¹ = A * (2 * (t : ℝ))⁻¹ := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have hydiv : y / (s : ℝ) = y / (t : ℝ) * A := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have harg : (x / A ^ 2) * y / (s : ℝ) ^ 2 = x * y / (t : ℝ) ^ 2 := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
  have he : -x * u / A + -(x / A ^ 2 + y) / (2 * (s : ℝ)) =
      -(x + y) / (2 * (t : ℝ)) + -u * y := by
    rw [hs]
    field_simp [ht'.ne', hA.ne']
    dsimp only [A]
    ring
  have hExp : Real.exp (-x * u / A) * Real.exp (-(x / A ^ 2 + y) / (2 * (s : ℝ))) =
      Real.exp (-(x + y) / (2 * (t : ℝ))) * Real.exp (-u * y) := by
    rw [← Real.exp_add, ← Real.exp_add, he]
  have hPow : A ^ (-ν - 1) * (A * A ^ ν) = 1 := by
    have h₁ : A * A ^ ν = A ^ (1 + ν) := by
      rw [Real.rpow_add hA, Real.rpow_one]
    rw [h₁, ← Real.rpow_add hA, show -ν - 1 + (1 + ν) = 0 by ring, Real.rpow_zero]
  change besqDensity ν t x y * Real.exp (-u * y) =
    (A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s (x / A ^ 2) y
  unfold besqDensity
  rw [hscale, hydiv, harg, Real.mul_rpow (div_nonneg hy.le ht'.le) hA.le]
  let F := (2 * (t : ℝ))⁻¹ * (y / (t : ℝ)) ^ ν *
    besselSeries ν (x * y / (t : ℝ) ^ 2)
  calc
    _ = F * (Real.exp (-(x + y) / (2 * (t : ℝ))) * Real.exp (-u * y)) := by
      dsimp [F]
      ring
    _ = (A ^ (-ν - 1) * (A * A ^ ν)) * F *
        (Real.exp (-x * u / A) * Real.exp (-(x / A ^ 2 + y) / (2 * (s : ℝ)))) := by
      rw [hPow, one_mul, hExp]
    _ = _ := by dsimp [F]; ring

/-- The Laplace transform of the exact wide-sense BESQ kernel. -/
theorem lintegral_wideBesqMarkovSemigroup_exp_neg_of_positive_scale {ν rate x u : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x)
    (t : Time) (ht : 0 < t) (hscale : 0 < 1+2*(t : ℝ)*u) :
    let A := 1 + 2 * (t : ℝ) * u
    (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y))
      ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) =
      ENNReal.ofReal (A ^ (-ν - 1) * Real.exp (-(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A) *
        (besselPhi ν rate (x / A ^ 2) / besselPhi ν rate x)) := by
  let A := 1 + 2 * (t : ℝ) * u
  have ht' : 0 < (t : ℝ) := ht
  have hA : 0 < A := hscale
  let s : Time := ⟨(t : ℝ) / A, (div_pos ht' hA).le⟩
  have hs : (s : ℝ) = (t : ℝ) / A := rfl
  have hst : 0 < s := div_pos ht' hA
  let X := x / A ^ 2
  have hX : 0 ≤ X := div_nonneg hx (sq_nonneg _)
  have hψ : Measurable (fun y => ENNReal.ofReal (besselPhi ν rate y)) :=
    (contDiff_besselPhi hν rate).continuous.measurable.ennreal_ofReal
  have hψpos : 0 < besselPhi ν rate x := besselPhi_pos hν hrate hx
  have hE := lintegral_besqTransition_besselPhi hν hrate hX s
  rw [besqTransition_apply_of_nonneg hν hX s hst, densityOn,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_besqDensity hν s X).measurable.ennreal_ofReal hψ] at hE
  let C := (A ^ (-ν - 1) * Real.exp (-x * u / A)) *
    (Real.exp (-rate * (t : ℝ)) / besselPhi ν rate x)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change (∫⁻ y, ENNReal.ofReal (Real.exp (-u * y)) ∂wideBesqTransition ν rate hν t x) = _
  rw [wideBesqTransition_apply_of_nonneg hν hrate hx t ht, densityOn,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_wideBesqDensity hν rate t x).measurable.ennreal_ofReal (by fun_prop)]
  have hpoint : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (wideBesqDensity ν rate t x y) *
      ENNReal.ofReal (Real.exp (-u * y))) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal C *
        (ENNReal.ofReal (besqDensity ν s X y) * ENNReal.ofReal (besselPhi ν rate y)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have he : wideBesqDensity ν rate t x y * Real.exp (-u * y) =
        C * (besqDensity ν s X y * besselPhi ν rate y) := by
      unfold wideBesqDensity
      calc
        _ = (Real.exp (-rate * (t : ℝ)) / besselPhi ν rate x) * besselPhi ν rate y *
            (besqDensity ν t x y * Real.exp (-u * y)) := by ring
        _ = _ := by
          rw [besqDensity_mul_exp_neg_of_positive_scale hy t ht hscale]
          change _ * _ * ((A ^ (-ν - 1) * Real.exp (-x * u / A)) * besqDensity ν s X y) = _
          dsimp only [C]
          ring
    rw [← ENNReal.ofReal_mul (wideBesqDensity_pos hν hrate hx hy t ht).le, he,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (besqDensity_pos hν hX hy s hst).le]
  simp only [Pi.mul_apply] at hE ⊢
  rw [hpoint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, ← ENNReal.ofReal_mul hC]
  congr 1
  change C * (Real.exp (rate * (s : ℝ)) * besselPhi ν rate X) =
    A ^ (-ν - 1) * Real.exp (-(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A) *
      (besselPhi ν rate X / besselPhi ν rate x)
  have hexp : -x * u / A + -rate * (t : ℝ) + rate * (s : ℝ) =
      -(x * u + 2 * rate * (t : ℝ) ^ 2 * u) / A := by
    rw [hs]
    field_simp [hA.ne']
    dsimp only [A]
    ring
  calc
    _ = A ^ (-ν - 1) *
        ((Real.exp (-x * u / A) * Real.exp (-rate * (t : ℝ))) * Real.exp (rate * (s : ℝ))) *
        (besselPhi ν rate X / besselPhi ν rate x) := by dsimp only [C]; ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, hexp]

/-- Finiteness and the real-valued signed exponential moment. -/
theorem integral_wideBesqMarkovSemigroup_exp_neg_of_positive_scale {ν rate x u : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (t : Time) (ht : 0<t)
    (hscale : 0 < 1+2*(t : ℝ)*u) :
    let A := 1+2*(t : ℝ)*u
    Integrable (fun y => Real.exp (-u*y)) ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ∧
      (∫ y, Real.exp (-u*y) ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) =
        A^(-ν-1)*Real.exp (-(x*u+2*rate*(t : ℝ)^2*u)/A)*
          (besselPhi ν rate (x/A^2)/besselPhi ν rate x) := by
  dsimp only
  let μ := (wideBesqMarkovSemigroup ν rate hν hrate).kernel t x
  have he := lintegral_wideBesqMarkovSemigroup_exp_neg_of_positive_scale hν hrate hx t ht hscale
  have hfin : (∫⁻ y, ENNReal.ofReal (Real.exp (-u*y)) ∂μ) ≠ ⊤ := by
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top
    (show AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-u*y))) μ from by fun_prop) hfin
  have hpos : 0 ≤ (1+2*(t : ℝ)*u)^(-ν-1)*Real.exp (-(x*u+2*rate*(t : ℝ)^2*u)/(1+2*(t : ℝ)*u))*
      (besselPhi ν rate (x/(1+2*(t : ℝ)*u)^2)/besselPhi ν rate x) := by
    apply mul_nonneg (mul_nonneg (Real.rpow_nonneg hscale.le _) (Real.exp_nonneg _))
    exact div_nonneg (besselPhi_pos hν hrate (div_nonneg hx (sq_nonneg _))).le (besselPhi_pos hν hrate hx).le
  refine ⟨?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hi
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Real.exp_nonneg _)) (by fun_prop),he,
      ENNReal.toReal_ofReal hpos]

/-- The exact exponential moment at the large-deviation scale X_t/t. -/
theorem wideBesq_scaled_exponential_moment {ν rate x θ : ℝ}
    (hν : 0 ≤ ν) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (hθ : 0 < 1-2*θ)
    (t : Time) (ht : 0<t) :
    let A := 1-2*θ
    Integrable (fun y => Real.exp (θ*(y/(t : ℝ)))) ((wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) ∧
      (∫ y, Real.exp (θ*(y/(t : ℝ))) ∂(wideBesqMarkovSemigroup ν rate hν hrate).kernel t x) =
        A^(-ν-1)*Real.exp ((x*θ/(t : ℝ)+2*rate*θ*(t : ℝ))/A)*
          (besselPhi ν rate (x/A^2)/besselPhi ν rate x) := by
  dsimp only
  let u := -θ/(t : ℝ)
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hA : 1+2*(t : ℝ)*u = 1-2*θ := by dsimp [u]; field_simp [ht']; ring
  have he := integral_wideBesqMarkovSemigroup_exp_neg_of_positive_scale hν hrate hx t ht (u := u) (hA ▸ hθ)
  have hf : (fun y : ℝ => Real.exp (-u*y)) = (fun y => Real.exp (θ*(y/(t : ℝ)))) := by
    funext y
    dsimp [u]
    congr 1
    ring
  rw [hf,hA] at he
  refine ⟨he.1,he.2.trans ?_⟩
  congr 2
  dsimp only [u]
  field_simp [ht',hθ.ne']
  ring_nf

end MatrixBMDrift
