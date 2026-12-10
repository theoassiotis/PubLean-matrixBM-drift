module

public import InfiniteDyson.DenseSaddleCurveBoundary
public import Mathlib.Analysis.Convex.Deriv

/-! Quadratic horizontal phase growth from the exact saddle-map
identity, for Assiotis–Li v1, §5.5–§5.6. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace InfiniteDyson

/-- An increasing saddle map with a uniform derivative lower bound
gives the exact quadratic gap for its boundary phase. -/
theorem boundaryPhase_quadratic_gap_of_saddle_map {D : Set ℝ} (hD : Convex ℝ D)
    {F G : ℝ → ℝ} {t x κ u₀ u : ℝ} (ht : 0 < t)
    (hF : ∀ r ∈ D, HasDerivAt F ((G r - x) / t) r)
    (hG : ∀ r ∈ D, DifferentiableAt ℝ G r)
    (hLower : ∀ r ∈ interior D, κ ≤ deriv G r)
    (hu₀ : u₀ ∈ D) (hu : u ∈ D) (hx : G u₀ = x) :
    (κ / (2 * t)) * (u - u₀) ^ 2 ≤ F u - F u₀ := by
  let Q : ℝ → ℝ := fun r => F r - (κ / (2 * t)) * (r - u₀) ^ 2
  have hQ₁ (r : ℝ) (hr : r ∈ D) :
      HasDerivAt Q ((G r - x) / t - (κ / t) * (r - u₀)) r := by
    have hPoly : HasDerivAt (fun r : ℝ => (κ / (2 * t)) * (r - u₀) ^ 2)
        ((κ / t) * (r - u₀)) r := by
      convert (((hasDerivAt_id r).sub_const u₀).pow 2).const_mul (κ / (2 * t)) using 1 <;>
        simp <;> ring
    exact (hF r hr).sub hPoly
  have hQ₂ (r : ℝ) (hr : r ∈ interior D) :
      HasDerivAt (deriv Q) (deriv G r / t - κ / t) r := by
    have hh := (((hG r (interior_subset hr)).hasDerivAt.sub_const x).div_const t).sub
      (((hasDerivAt_id r).sub_const u₀).const_mul (κ / t))
    simp only [mul_one] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hr] with y hy
    exact (hQ₁ y (interior_subset hy)).deriv
  have hConvex : ConvexOn ℝ D Q := by
    apply convexOn_of_deriv2_nonneg hD
    · intro r hr
      exact (hQ₁ r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hQ₁ r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      exact (hQ₂ r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, (hQ₂ r hr).deriv]
      exact div_nonneg (sub_nonneg.mpr (hLower r hr)) ht.le |>.trans_eq (by ring)
  have hzero : HasDerivAt Q 0 u₀ := by
    simpa only [hx, sub_self, zero_div, mul_zero, sub_zero] using hQ₁ u₀ hu₀
  have hmin : Q u₀ ≤ Q u := by
    rcases lt_trichotomy u u₀ with hlt | rfl | hgt
    · have hs := hConvex.slope_le_of_hasDerivAt hu hu₀ hlt hzero
      rw [slope_def_field] at hs
      have hp : 0 < u₀ - u := sub_pos.mpr hlt
      exact sub_nonpos.mp (by simpa only [zero_mul] using (div_le_iff₀ hp).mp hs)
    · exact le_rfl
    · have hs := hConvex.le_slope_of_hasDerivAt hu₀ hu hgt hzero
      rw [slope_def_field] at hs
      have hp : 0 < u - u₀ := sub_pos.mpr hgt
      exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hp).mp hs)
  dsimp only [Q] at hmin
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hmin
  linarith

/-- A genuine source window count supplies the horizontal quadratic
gap on any convex interval of the actual positive saddle curve. -/
theorem denseSaddleBoundaryPhase_quadratic_gap_of_count {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x κ u₀ u : ℝ}
    (ht : 0 < t) (hκ : 0 < κ) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ r ∈ D, 0 < denseSaddleHeight a N t r)
    (hCount : ∀ r ∈ D, 4 * κ * denseSaddleHeight a N t r ^ 2 ≤
      (densePairRoots a N (Icc (r - denseSaddleHeight a N t r)
        (r + denseSaddleHeight a N t r))).toReal)
    (hu₀ : u₀ ∈ D) (hu : u ∈ D) (hx : denseSaddleCurveMap a N t u₀ = x) :
    κ * (u - u₀) ^ 2 ≤ denseSaddleBoundaryPhase a N t x u - denseSaddleBoundaryPhase a N t x u₀ := by
  have hh := boundaryPhase_quadratic_gap_of_saddle_map hD ht
    (fun r hr => hasDerivAt_denseSaddleBoundaryPhase ha hN ht (hPos r hr))
    (fun r hr => (hasDerivAt_denseSaddleCurveMap a hN ht (hPos r hr)).differentiableAt)
    (κ := 2 * t * κ)
    (fun r hr => (denseSaddleCurve_derivative_bounds_of_count a hN ht hκ
      (hPos r (interior_subset hr)) (hCount r (interior_subset hr))).1) hu₀ hu hx
  have hc : (2 * t * κ) / (2 * t) = κ := by field_simp
  rwa [hc] at hh

end InfiniteDyson
