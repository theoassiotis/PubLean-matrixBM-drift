module

public import MatrixBMDrift.Section3ScalarTubeRestart

 

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace MatrixBMDrift

 
theorem section3 (n : ℕ) : section3Statement n := by
  intro D rate hD hAO hstrict hr
  obtain ⟨c,hc⟩ := hD.1.1
  let R := hD.scalarRegularOn
  let := constructedScalarMeasure_probability
  obtain ⟨E,⟨F⟩⟩ := exists_constructed_lifetimeScalarKernelFamily_of_regular R hc
  have hNull := constructedScalarFiltration_null_initial
  have hIdent := hD.baseLifetimeKernelIdentification F R hc (fun N _ hN => hNull N hN)
  apply section3_conditioning_of_actualLifetime_and_scalar_tubes D F R hNull hIdent rate hD hAO hstrict hr
  intro x hx
  exact ⟨1, zero_lt_one, fun i => hD.scalarCompactTubePositiveAt (hx.1 i) 1⟩

end MatrixBMDrift
