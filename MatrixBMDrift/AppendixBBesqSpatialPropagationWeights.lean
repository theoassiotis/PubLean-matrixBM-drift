module

public import MatrixBMDrift.AppendixBBesqSpatialForward
public import MatrixBMDrift.AppendixBBesqSpatialPropagationChain

/-! Canonical BESQ physical weights on the positive carrier. Their zero
extensions are measurable input weights for the absolute-terminal receiver. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MatrixBMDrift.AppendixB

/-- Zero extension of a physical weight, which does not alter positive starts. -/
def spatialPropagation_positiveExtension (w : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (0:ℝ)).indicator w

@[simp] theorem spatialPropagation_positiveExtension_of_pos (w : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) : spatialPropagation_positiveExtension w x = w x :=
  indicator_of_mem hx w

theorem spatialPropagation_positiveExtension_measurable {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ioi (0:ℝ))) :
    Measurable (spatialPropagation_positiveExtension w) := by
  exact hw.measurable_piecewise continuousOn_const measurableSet_Ioi

theorem spatialPropagation_equalWeight_pos {ν ρ θ x : ℝ}
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (hx : 0 < x) :
    0 < besqArrayEqualWeight ν ρ θ x := by
  unfold besqArrayEqualWeight
  rw [speedDensity_bessel hx]
  exact mul_pos (mul_pos (besselPhi_pos hν hθ hx.le) (besselPhi_pos hν hρ hx.le))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _))

theorem spatialPropagation_unequalWeight_pos {ν θ x : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hx : 0 < x) :
    0 < besqArrayUnequalWeight ν θ x := by
  unfold besqArrayUnequalWeight
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr (besselPhi_pos hν hθ hx.le)))
    (scaleDensity_pos _ _ _)

theorem spatialPropagation_equalWeight_continuousOn {ν ρ θ : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (besqArrayEqualWeight ν ρ θ) (Ioi (0:ℝ)) := by
  apply ContinuousOn.mul
  · exact (contDiff_besselPhi hν θ).continuous.continuousOn.mul
      (contDiff_besselPhi hν ρ).continuous.continuousOn
  · exact speedDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
      (by fun_prop) continuousOn_const (fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx))

theorem spatialPropagation_unequalWeight_continuousOn {ν θ : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    ContinuousOn (besqArrayUnequalWeight ν θ) (Ioi (0:ℝ)) := by
  apply ContinuousOn.mul
  · exact ((contDiff_besselPhi hν θ).continuous.continuousOn.inv₀
      (fun x hx => (besselPhi_pos hν hθ hx.le).ne')).pow 2
  · exact scaleDensity_continuousOn isOpen_Ioi ordConnected_Ioi (by norm_num)
      (by fun_prop) continuousOn_const (fun x hx => mul_ne_zero (by norm_num) (ne_of_gt hx))

/-- The canonical equal physical weight has a measurable positive-carrier
version, without imposing any behavior at the nonphysical endpoint zero. -/
theorem spatialPropagation_equalWeight_measurable {ν ρ θ : ℝ} (hν : 0 ≤ ν) :
    Measurable (spatialPropagation_positiveExtension (besqArrayEqualWeight ν ρ θ)) :=
  spatialPropagation_positiveExtension_measurable
    (spatialPropagation_equalWeight_continuousOn hν)

/-- The canonical unequal physical weight before its factorized minus sign
has a measurable positive-carrier version. -/
theorem spatialPropagation_unequalWeight_measurable {ν θ : ℝ}
    (hν : 0 ≤ ν) (hθ : 0 ≤ θ) :
    Measurable (spatialPropagation_positiveExtension (besqArrayUnequalWeight ν θ)) :=
  spatialPropagation_positiveExtension_measurable
    (spatialPropagation_unequalWeight_continuousOn hν hθ)

/-- Zero extensions do not alter any physical forward integral. -/
theorem spatialPropagation_forward_positiveExtension (f w : ℝ → ℝ) :
    positiveThresholdForward (spatialPropagation_positiveExtension f)
      (spatialPropagation_positiveExtension w) = positiveThresholdForward f w := by
  funext y
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [spatialPropagation_positiveExtension_of_pos f hx.1,
    spatialPropagation_positiveExtension_of_pos w hx.1]

/-- A forward integral already vanishes off the positive physical carrier. -/
theorem spatialPropagation_positiveExtension_forward (f w : ℝ → ℝ) :
    spatialPropagation_positiveExtension (positiveThresholdForward f w) =
      positiveThresholdForward f w := by
  funext y
  by_cases hy : 0 < y
  · exact spatialPropagation_positiveExtension_of_pos _ hy
  · have he : Ioo (0:ℝ) y = ∅ := Ioo_eq_empty hy
    simp [spatialPropagation_positiveExtension, hy, positiveThresholdForward]

end MatrixBMDrift.AppendixB
