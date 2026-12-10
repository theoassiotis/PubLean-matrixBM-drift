module

public import InfiniteDyson.DenseWegnerModelCorrespondence
public import InfiniteDyson.DenseWegnerGUESamplerDensity
public import InfiniteDyson.DenseWegnerGUESpectralLaw
public import InfiniteDyson.DenseSaddleInteriorDensity

/-! Actual normalized GUE spectral correspondence and Theorem A.
The sole remaining premise is the explicitly displayed uniform APSSS
fixed-vector inverse-tail estimate on the constructed matrix models. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open InterlacingDiffusions
open scoped Topology BigOperators ENNReal NNReal
namespace InfiniteDyson
noncomputable section

/-- The actual normalized GUE sampler at physical scale sqrt(n*t) has
the exact intrinsic Gaussian entry law, including the empty size. -/
theorem denseWegnerGUEPhysicalLaw_eq_entryLaw {n : ℕ} (y : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) : denseWegnerGUEPhysicalLaw y t=denseGUEEntryLaw n y t := by
  unfold denseWegnerGUEPhysicalLaw
  apply denseGUELaw_map_intrinsic_physical_eq_entryLaw n y ht _
    (measurable_denseWegnerGUEIntrinsicPhysical y t)
  exact denseWegnerGUEIntrinsicPhysical_ae_coe y t

/-- The actual constructed GUE model has the native Dyson configuration
spectrum law. No spectral correspondence premise remains. -/
theorem denseWegnerNativeGUESpectralLaw : DenseWegnerNativeGUESpectralLaw := by
  intro n y t ht
  rw [denseWegnerGUEPhysicalLaw_eq_entryLaw y.val ht]
  exact denseGUEEntryLaw_spectralImage y ht

theorem denseWegnerGUEModels_actual_spectralCorrespondence :
    DenseWegnerMatrixSpectralCorrespondence denseWegnerGUEModels :=
  denseWegnerGUEModels_spectralCorrespondence denseWegnerNativeGUESpectralLaw

/-- The literal five-clause Theorem A follows from the uniform vector
inverse-tail estimate on the actual constructed GUE family. Matrix
construction, spectral law, and both dense density regions are proved. -/
theorem theoremA_of_GUE_vectorTail
    (hTail : DenseWegnerUniformVectorTail denseWegnerGUEModels) : TheoremA :=
  theoremA_of_wegner (denseWegnerIntervalInput_of_native_GUE_law denseWegnerNativeGUESpectralLaw hTail)

end
end InfiniteDyson
