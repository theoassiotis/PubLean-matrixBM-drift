module

public import MatrixBMDrift.Section4GeneralEqualDensity
public import MatrixBMDrift.YamadaWatanabeCompatibility
public import InterlacingDiffusions.Stochastic.RandomInitialEqualContinuousCoupling

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

attribute [local instance] constructedScalarMeasure_probability

namespace MatrixBMDrift
namespace commonTwoLevelAssumptions

variable {n : ℕ} {D : DiffusionFamily} {rate : Row (n+1)} {θ : ℝ}
  {dualP : Time → ℝ → ℝ → ℝ} (h : commonTwoLevelAssumptions D rate θ dualP)

include h

/-- A genuine reflected reference supplies the actual equal pair transition family. -/
theorem exists_equalPairTransitionFamily (x₀ : interiorStrictChamber (Ioi 0) (n+1)) :
    ∃ J : MarkovTransitionFamily (GeneralEqualLive (n+1)),
      ∀ s t, J.kernel s t = h.equalPairKernel (t-s) := by
  obtain ⟨ρ,Lb,hρm,hρ0,hρ,hb,hNoise⟩ :=
    h.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨ρd,Ly,hρdm,hρd0,hρd,hyb,hNoiseD⟩ :=
    h.2.2.2.2.2.2.2.2.1.pinnedCompatibility
  obtain ⟨hh,hPos,hNorm⟩ := h.equal_static_inputs
  have hDouble : LipschitzOnWith Lb
      (fun z => deriv D.a z - (fun z => deriv D.a z-wideDrift D.a D.b (D.eigenfunction θ) z) z) (Ioi 0) := by
    rw [← h.equal_doubleDual_drift]
    exact hb
  let ι := Fin (n+1) ⊕ Fin (n+1)
  let P := Measure.pi (fun _ : ι => constructedScalarMeasure)
  let driver : ι → Time → (ι → ConstructedScalarSample) → ℝ := finiteBrownianCopy constructedScalarBrownian
  have hBm (t : Time) : Measurable (constructedScalarBrownian t) :=
    ((constructedScalarBrownian_adapted t).mono (constructedScalarFiltration.le t)).measurable
  have hD (i : ι) : IsBrownianReal (driver i) P :=
    finiteBrownianCopy_isBrownianReal constructedScalarMeasure constructedScalarBrownian
      constructedScalarBrownian_isBrownianReal i
  have hDm (i : ι) (t : Time) : Measurable (driver i t) := (hBm t).comp (measurable_pi_apply i)
  have hDi : iIndepFun (fun i ω t => driver i t ω) P :=
    finiteBrownianCopy_iIndepFun_paths constructedScalarMeasure constructedScalarBrownian hBm
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  obtain ⟨z₀,C,μ,F,hμ,hSDER,_,hInd,hFresh,hRank,_,_,_,hXPhys,hYJPhys,hXInit,_,hJInit,
      ⟨J,hJm,hJK,hJM⟩,hXM,hYM⟩ :=
    actualFellerEqualContinuousCoupling_nonregular_BC (h.scalarDualFamily)
      (h.equalPrimalAsDualFamily) (h.dual_regularOn)
      constructedScalarFiltration_null_initial zero_lt_one h.dualScaleFactor_pos
      P driver hD hDm hDi x₀ (∑ i, (rate i - θ))
      (fun x => ENNReal.ofReal (relativeDeterminantH D.eigenfunction rate θ x.val))
      zero_lt_one (h.equal_dual_lower_nonentrance) (h.scalarDualFamily_upper_nonarrival)
      Ly Lb 2 hyb hDouble hρ (fun s hs r hr _ => hNoise s hs r hr)
      hh hPos (h.equal_lower_eigen) hNorm
  exact ⟨J,hJK⟩


def equalPairTransitionFamily (x₀ : interiorStrictChamber (Ioi 0) (n+1)) :
    MarkovTransitionFamily (GeneralEqualLive (n+1)) :=
  (h.exists_equalPairTransitionFamily x₀).choose

theorem equalPairTransitionFamily_kernel (x₀ : interiorStrictChamber (Ioi 0) (n+1)) (s t : Time) :
    (h.equalPairTransitionFamily x₀).kernel s t = h.equalPairKernel (t-s) :=
  (h.exists_equalPairTransitionFamily x₀).choose_spec s t

end commonTwoLevelAssumptions
end MatrixBMDrift
