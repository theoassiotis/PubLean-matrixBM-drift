module

public import InfiniteDyson.Configuration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Fixed contour kernel (2.8)–(2.9) and the stationary extended Sine kernel (7.1). -/

@[expose] public section

open MeasureTheory Set
open scoped Interval Topology

namespace InfiniteDyson

noncomputable section

noncomputable def heat (s : ℝ) (x z : ℂ) : ℂ :=
  (Real.sqrt (2 * Real.pi * s) : ℂ)⁻¹ * Complex.exp (-(x - z) ^ 2 / (2 * (s : ℂ)))

noncomputable def contourHeight (x : ℝ) : ℝ := max 1 (|x| / Real.sqrt 3)

noncomputable def contourSlope (x : ℝ) : ℝ :=
  if x < -Real.sqrt 3 then -(Real.sqrt 3)⁻¹ else
    if Real.sqrt 3 < x then (Real.sqrt 3)⁻¹ else 0

noncomputable def contourPoint (sign x : ℝ) : ℂ :=
  (x : ℂ) + ((sign * contourHeight x : ℝ) : ℂ) * Complex.I

noncomputable def contourTangent (sign x : ℝ) : ℂ :=
  1 + ((sign * contourSlope x : ℝ) : ℂ) * Complex.I

noncomputable def contourIntegral {b : ℝ} (v : ExtendedInitial b)
    (s x t y sign : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ,
    let z := contourPoint sign p.1
    let w := Complex.I * (p.2 : ℂ)
    heat s (x : ℂ) z * heat t (-Complex.I * (y : ℂ)) (p.2 : ℂ) *
      (w - z)⁻¹ * (v.canonical w / v.canonical z) * contourTangent sign p.1

noncomputable def residueCorrection (s x t y : ℝ) : ℂ :=
  ∫ u in (-1 : ℝ)..1,
    heat s (x : ℂ) (Complex.I * (u : ℂ)) * heat t (-Complex.I * (y : ℂ)) (u : ℂ)

noncomputable def backwardHeat (s x t y : ℝ) : ℂ :=
  if t < s then heat (s - t) (x : ℂ) (y : ℂ) else 0

noncomputable def extendedKernel {b : ℝ} (v : ExtendedInitial b) : CorrelationKernel :=
  fun s x t y =>
    (contourIntegral v s x t y (-1) - contourIntegral v s x t y 1) /
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) +
    residueCorrection s x t y - backwardHeat s x t y

noncomputable def sineKernel (ρ : ℝ) : CorrelationKernel :=
  fun s x t y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ u in -(ρ * Real.pi)..(ρ * Real.pi),
        Complex.exp ((u : ℂ) ^ 2 * ((t - s : ℝ) : ℂ) / 2 +
          Complex.I * (u : ℂ) * ((y - x : ℝ) : ℂ))) -
    backwardHeat s x t y

end
end InfiniteDyson
