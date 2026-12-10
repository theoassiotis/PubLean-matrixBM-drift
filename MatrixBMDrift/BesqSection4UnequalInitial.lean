module

public import MatrixBMDrift.BesqSection4UnequalProjection
public import MatrixBMDrift.Section4InitialReadout

/-! The receiving initial mixture is precisely the upstream live pair link
after the strict chamber readout. This also gives the actual conditional
initial lower row used by the pinned arbitrary-start path theorem. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic ContinuousPathHorizon

namespace MatrixBMDrift

theorem wideBesqUnequal_initial_condDistrib
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {ν θ : ℝ} (hν : 0 ≤ ν)
    (rate : Row n) (hrate : orderedParametersBelow rate θ)
    (D : DiffusionFamily) (ha : D.a = fun z => 2*z) (hb : D.b = fun _ => 2*(ν+1))
    (hψ : D.eigenfunction = besselPhi ν)
    (μ : Measure Ω) (M : Measure (Row (n+1))) [IsProbabilityMeasure M]
    (hM : M (positiveChamber (n+1))ᶜ = 0)
    (X : Ω → Row n) (Y : Ω → Row (n+1)) (hX : Measurable X) (hY : Measurable Y)
    (hInit : μ.map (fun ω => (X ω, Y ω)) = twoLevelLaw M (unequalLevelLink D rate θ))
    (x₀ : interiorStrictChamber (Ioi 0) (n+1)) (y₀ : interiorStrictChamber (Ioi 0) n) :
    μ.map Y = M ∧
    HasCondDistrib (observationIn y₀ id ∘ X) (observationIn x₀ id ∘ Y)
      ((wideBesqUnequalLink ν rate θ).map liveYProjection) μ := by
  let Λ := wideBesqUnequalLink ν rate θ
  let : IsMarkovKernel Λ := (wideBesqUnequal_weightedDoob_intertwining hν rate hrate 0).1
  obtain ⟨hh, _, _⟩ := wideBesqUnequal_static_inputs hν rate hrate
  have hFibre (x : interiorStrictChamber (Ioi 0) (n+1)) : ∀ᵐ z ∂Λ x, z.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioi (isClosed_unequalInterlacing n)
      (ScalarStartLaw.measurable_actualPhysicalDualSpeed (wideBesq_regularOn hν hrate.1) zero_lt_one 1)
      ScalarStartLaw.actualPhysicalDualSpeed_ne_top (hh.comp measurable_liveYProjection) x
  exact section4_initial_condDistrib_of_live_pair μ M hM X Y hX hY
    (unequalLevelLink D rate θ) hInit x₀ y₀ Λ
    (wideBesqUnequalLink_map_pair hν rate hrate D ha hb hψ) hFibre

end MatrixBMDrift
