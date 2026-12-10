module

public import InfiniteDyson.RestartSymmetricDensityRegularity
public import Mathlib.MeasureTheory.Group.Integral

/-! Symmetry makes the source mean reciprocal-density tails identically zero. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace InfiniteDyson
noncomputable section

/-- Every finite annular principal value of an even density vanishes.
No limiting or integrability assumption is needed for this identity. -/
theorem densityReciprocalPartial_eq_zero_of_even (ρ : ℝ → ℝ) (hρ : Function.Even ρ)
    (L : ℝ) (N : ℕ) : densityReciprocalPartial ρ L N = 0 := by
  let A := {x : ℝ | L < |x| ∧ |x| ≤ (N : ℝ)}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  let f := A.indicator (fun x : ℝ => ρ x / x)
  have hodd : (fun x => f (-x)) = (fun x => -f x) := by
    funext x
    have he : -x ∈ A ↔ x ∈ A := by simp [A]
    by_cases hx : x ∈ A <;> simp [f, hx, he, hρ x, div_neg]
  have hi := integral_neg_eq_self f (volume : Measure ℝ)
  rw [hodd, integral_neg] at hi
  unfold densityReciprocalPartial
  rw [← integral_indicator hA]
  change (∫ x, f x) = 0
  linarith

theorem densityReciprocalPartial_tendsto_zero_of_even (ρ : ℝ → ℝ) (hρ : Function.Even ρ)
    (L : ℝ) : Tendsto (densityReciprocalPartial ρ L) atTop (𝓝 0) := by
  have he : densityReciprocalPartial ρ L = (fun _ : ℕ => (0 : ℝ)) :=
    funext (densityReciprocalPartial_eq_zero_of_even ρ hρ L)
  rw [he]
  exact tendsto_const_nhds

/-- For even actual densities, the restart control reduces to sublinear
density bounds and the stated original-law count events. -/
theorem RestartDensityCountControl.of_even
    {ι : Type*} (P : ι → ConfigurationLaw) (K : ι → CorrelationKernel) (t : ℝ)
    {α C δ : ℝ} (hα : 0 ≤ α) (hαδ : α < δ) (hδ : δ < 1) (hC : 0 < C)
    (hdensity : ∀ j, LocallyIntegrable (restartLawDensity K t j) volume)
    (hpos : ∀ j x, 0 ≤ restartLawDensity K t j x)
    (heven : ∀ j, Function.Even (restartLawDensity K t j))
    (hbound : ∀ j x, restartLawDensity K t j x ≤ C * (1 + |x| ^ α))
    (hcount : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ j, ∃ E : Set Configuration, MeasurableSet E ∧
        (∀ ξ ∈ E, RestartCountDiscrepancies ξ (restartLawDensity K t j) δ A L) ∧
        ((P j).map (fun x => x t)).real Eᶜ ≤ η) :
    RestartDensityCountControl P K t := by
  refine ⟨α, C, δ, 1, 1, hα, hαδ, hδ, hC, zero_lt_one, zero_lt_one,
    hdensity, hpos, hbound, ?_, hcount⟩
  intro j L hL
  refine ⟨0, densityReciprocalPartial_tendsto_zero_of_even _ (heven j) L, ?_⟩
  simp only [abs_zero, one_mul]
  exact Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hL) _

end
end InfiniteDyson
