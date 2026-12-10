module

public import InfiniteDyson.RelaxationLaw
public import InfiniteDyson.RelaxationHeat
public import Mathlib.Tactic.Abel

/-! Separating the saddle contribution (7.8) from the already checked
fixed-contour correction (7.12) and backward heat term (7.37). -/

@[expose] public section

open Filter Set
open scoped Topology

namespace InfiniteDyson

noncomputable section

/-- The double contour contribution at the scaled arguments, before the
fixed-contour residue correction. -/
def longTimeContour {b : ℝ} (v : ExtendedInitial b) (a : ℕ → ℝ)
    (T s x t y : ℝ) : ℂ :=
  let σ := sigma a T
  (σ : ℂ) * ((contourIntegral v (relaxationTime a T s) (σ * x) (relaxationTime a T t) (σ * y) (-1) -
    contourIntegral v (relaxationTime a T s) (σ * x) (relaxationTime a T t) (σ * y) 1) /
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I))

/-- The Fourier integral on the right of (7.8). -/
def sineAnalyticPart (ρ : ℝ) (s x t y : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ u in -(ρ * Real.pi)..(ρ * Real.pi),
      Complex.exp ((u : ℂ) ^ 2 * ((t - s : ℝ) : ℂ) / 2 +
        Complex.I * (u : ℂ) * ((y - x : ℝ) : ℂ))

/-- The analytic saddle limit (7.8), with its exact Fourier normalization.
The residue correction already has a separate checked vanishing proof. -/
def RelaxationSaddleLimitInput : Prop :=
  ∀ (ξ : Configuration) (ε : Bool) (a : ℕ → ℝ) (q c : ℝ),
    PowerCounting a q c → ξ.mass = symmetricRootMeasure ε a →
    ∀ (b : ℝ) (v : ExtendedInitial b), NaturalData ξ v →
      TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
        longTimeContour v a T p.1.1 p.1.2 p.2.1 p.2.2 -
          sineAnalyticPart (sineDensity q) p.1.1 p.1.2 p.2.1 p.2.2) (fun _ => 0) atTop

theorem longTimeKernel_sub_sineKernel {b : ℝ} (v : ExtendedInitial b) (a : ℕ → ℝ)
    (T s x t y ρ : ℝ) (hσ : 0 < sigma a T) :
    longTimeKernel v a T s x t y - sineKernel ρ s x t y =
      (longTimeContour v a T s x t y - sineAnalyticPart ρ s x t y) +
      (sigma a T : ℂ) * residueCorrection (relaxationTime a T s) (sigma a T * x)
        (relaxationTime a T t) (sigma a T * y) := by
  let σ := sigma a T
  let A := (contourIntegral v (relaxationTime a T s) (σ * x) (relaxationTime a T t) (σ * y) (-1) -
    contourIntegral v (relaxationTime a T s) (σ * x) (relaxationTime a T t) (σ * y) 1) /
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
  let R := residueCorrection (relaxationTime a T s) (σ * x) (relaxationTime a T t) (σ * y)
  let S := sineAnalyticPart ρ s x t y
  change (σ : ℂ) * (A + R - backwardHeat (relaxationTime a T s) (σ * x)
    (relaxationTime a T t) (σ * y)) - (S - backwardHeat s x t y) = (σ : ℂ) * A - S + (σ : ℂ) * R
  have hheat : (σ : ℂ) * backwardHeat (relaxationTime a T s) (σ * x)
    (relaxationTime a T t) (σ * y) = backwardHeat s x t y := scaled_backwardHeat a T s t x y hσ
  rw [mul_sub, mul_add, hheat]
  abel

theorem PowerCounting.tendstoLocallyUniformly_scaledResidueCorrection
    {a : ℕ → ℝ} {q c : ℝ} (h : PowerCounting a q c) :
    TendstoLocallyUniformly (fun T (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      (sigma a T : ℂ) * residueCorrection (relaxationTime a T p.1.1) (sigma a T * p.1.2)
        (relaxationTime a T p.2.1) (sigma a T * p.2.2)) (fun _ => 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR, hRK⟩ := hK.isBounded.exists_pos_norm_lt
  let C := 2 * Real.exp (1 + R ^ 2) / Real.pi
  have hInv : Tendsto (fun T => (relaxationLength a T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h.relaxationLength_tendsto_atTop
  have hlim : Tendsto (fun T => C / relaxationLength a T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hInv.const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),
    h.eventually_norm_scaled_residueCorrection_le R hR.le] with T hsmall hbound
  intro p hp
  have hpR := (hRK p hp).le
  have h₁ : ‖p.1‖ ≤ R := (le_max_left ‖p.1‖ ‖p.2‖).trans hpR
  have h₂ : ‖p.2‖ ≤ R := (le_max_right ‖p.1‖ ‖p.2‖).trans hpR
  have hs : |p.1.1| ≤ R := (le_max_left |p.1.1| |p.1.2|).trans h₁
  have hx : |p.1.2| ≤ R := (le_max_right |p.1.1| |p.1.2|).trans h₁
  have ht : |p.2.1| ≤ R := (le_max_left |p.2.1| |p.2.2|).trans h₂
  have hy : |p.2.2| ≤ R := (le_max_right |p.2.1| |p.2.2|).trans h₂
  rw [dist_zero_left]
  exact (hbound _ _ _ _ hs ht hx hy).trans_lt hsmall

theorem relaxationKernelLimit_of_saddleLimit (hSaddle : RelaxationSaddleLimitInput) :
    RelaxationKernelLimitInput := by
  intro ξ ε a q c h hξ b v hv
  have hA := hSaddle ξ ε a q c h hξ b v hv
  have hR := h.tendstoLocallyUniformly_scaledResidueCorrection
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hA hR ⊢
  intro K hK
  have ha := Metric.tendstoUniformlyOn_iff.mp (hA K hK)
  have hr := Metric.tendstoUniformlyOn_iff.mp (hR K hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [ha (η / 2) (half_pos hη), hr (η / 2) (half_pos hη),
    h.eventually_relaxationLength_bounds] with T hStepA hStepR hT
  intro p hp
  have hn : 0 < (criticalIndex a T : ℝ) := by
    exact_mod_cast (show 0 < criticalIndex a T from hT.2.1)
  have hσ : 0 < sigma a T := Real.sqrt_pos.mpr (div_pos hT.1 hn)
  have hα := hStepA p hp
  have hρ := hStepR p hp
  rw [dist_zero_left] at hα hρ ⊢
  rw [longTimeKernel_sub_sineKernel _ _ _ _ _ _ _ _ hσ]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Exact relaxation law with only the unresolved analytic saddle estimate
and determinantal construction/limit hypotheses explicit. -/
theorem theoremARelaxation_of_construction_and_saddle_limit (Xi : DysonFamily)
    (hXi : TheoremAConstruction Xi) (hLimit : DeterminantalKernelLimitInput)
    (hSaddle : RelaxationSaddleLimitInput) : TheoremARelaxation Xi :=
  theoremARelaxation_of_construction_and_kernel_limit Xi hXi hLimit
    (relaxationKernelLimit_of_saddleLimit hSaddle)

end
end InfiniteDyson
