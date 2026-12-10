module

public import InfiniteDyson.DenseSaddleCurveBoundary

/-! Global boundary-phase monotonicity along the actual positive saddle
curve, used in Assiotis–Li v1, §5.5–§5.6. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace InfiniteDyson

/-- The boundary phase decreases strictly towards a saddle from the left. -/
theorem denseSaddleBoundaryPhase_strictAntiOn_left {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x u₀ : ℝ}
    (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ r ∈ D, 0 < denseSaddleHeight a N t r)
    (hu₀ : u₀ ∈ D) (hx : denseSaddleCurveMap a N t u₀ = x) :
    StrictAntiOn (denseSaddleBoundaryPhase a N t x) (D ∩ Iic u₀) := by
  have hMap := denseSaddleCurveMap_strictMonoOn a hN ht hD hPos
  apply strictAntiOn_of_deriv_neg (hD.inter (convex_Iic _))
  · intro r hr
    exact (hasDerivAt_denseSaddleBoundaryPhase ha hN ht (hPos r hr.1)).continuousAt.continuousWithinAt
  · intro r hr
    have hrD : r ∈ D := (interior_subset hr).1
    have hrI : r ∈ interior (Iic u₀) := interior_mono inter_subset_right hr
    have hru : r < u₀ := by simpa only [interior_Iic, mem_Iio] using hrI
    rw [(hasDerivAt_denseSaddleBoundaryPhase ha hN ht (hPos r hrD)).deriv]
    have hless := hMap hrD hu₀ hru
    rw [hx] at hless
    exact div_neg_of_neg_of_pos (sub_neg.mpr hless) ht

/-- The boundary phase increases strictly away from a saddle to its right. -/
theorem denseSaddleBoundaryPhase_strictMonoOn_right {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x u₀ : ℝ}
    (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ r ∈ D, 0 < denseSaddleHeight a N t r)
    (hu₀ : u₀ ∈ D) (hx : denseSaddleCurveMap a N t u₀ = x) :
    StrictMonoOn (denseSaddleBoundaryPhase a N t x) (D ∩ Ici u₀) := by
  have hMap := denseSaddleCurveMap_strictMonoOn a hN ht hD hPos
  apply strictMonoOn_of_deriv_pos (hD.inter (convex_Ici _))
  · intro r hr
    exact (hasDerivAt_denseSaddleBoundaryPhase ha hN ht (hPos r hr.1)).continuousAt.continuousWithinAt
  · intro r hr
    have hrD : r ∈ D := (interior_subset hr).1
    have hrI : r ∈ interior (Ici u₀) := interior_mono inter_subset_right hr
    have hru : u₀ < r := by simpa only [interior_Ici, mem_Ioi] using hrI
    rw [(hasDerivAt_denseSaddleBoundaryPhase ha hN ht (hPos r hrD)).deriv]
    have hless := hMap hu₀ hrD hru
    rw [hx] at hless
    exact div_pos (sub_pos.mpr hless) ht

/-- The selected saddle is the unique strict minimum of the actual
boundary phase on its connected positive-height contour interval. -/
theorem denseSaddleBoundaryPhase_strict_minimum {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ j < N, a (j + 1) ≠ 0) (hN : 1 ≤ N) {t x u₀ u : ℝ}
    (ht : 0 < t) {D : Set ℝ} (hD : Convex ℝ D)
    (hPos : ∀ r ∈ D, 0 < denseSaddleHeight a N t r)
    (hu₀ : u₀ ∈ D) (hu : u ∈ D) (hx : denseSaddleCurveMap a N t u₀ = x) (hne : u ≠ u₀) :
    denseSaddleBoundaryPhase a N t x u₀ < denseSaddleBoundaryPhase a N t x u := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact denseSaddleBoundaryPhase_strictAntiOn_left ha hN ht hD hPos hu₀ hx
      ⟨hu, hlt.le⟩ ⟨hu₀, le_rfl⟩ hlt
  · exact denseSaddleBoundaryPhase_strictMonoOn_right ha hN ht hD hPos hu₀ hx
      ⟨hu₀, le_rfl⟩ ⟨hu, hgt.le⟩ hgt

end InfiniteDyson
