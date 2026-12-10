module

public import InfiniteDyson.RestartTransitionMeasurability
public import InfiniteDyson.FiniteDysonRestart

/-! The measurable transition tests of Definition 6.6. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal BoundedContinuousFunction

namespace InfiniteDyson

theorem exists_measurable_finiteDysonTransition (t : Time) (ht : 0 < t)
    (φ : Configuration →ᵇ ℝ) :
    ∃ F : Configuration → ℝ, Measurable F ∧
      ∀ ξ P, FiniteDysonLaw ξ P → F ξ = ∫ x, φ (x t) ∂P := by
  apply exists_measurable_finiteDysonTransition_of_strict ht φ
    (fun n => finiteDysonChamberTransition (n := n) t φ)
    (fun n => measurable_finiteDysonChamberTransition (n := n) t φ)
  intro n y P hP
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  simpa only [Real.toNNReal_coe] using
    (FiniteDysonLaw.integral_eval_eq_chamberTransition (t := (t : ℝ)) y hP htR φ).symm

theorem TheoremAConstruction.exists_naturalRestartTransition
    {Xi : DysonFamily} (hXi : TheoremAConstruction Xi) :
    ∃ transition : ℝ → (Configuration →ᵇ ℝ) → Configuration → ℝ,
      (∀ t > 0, ∀ φ, Measurable (transition t φ)) ∧
      (∀ t > 0, ∀ φ (η : Configuration) (b : ℝ) (v : ExtendedInitial b),
        NaturalData η v → transition t φ η = ∫ x, φ (x t) ∂Xi b v) ∧
      (∀ t > 0, ∀ φ ξ P, FiniteDysonLaw ξ P → transition t φ ξ = ∫ x, φ (x t) ∂P) :=
  hXi.exists_measurable_naturalTransition_of_finiteBorel exists_measurable_finiteDysonTransition

end InfiniteDyson
