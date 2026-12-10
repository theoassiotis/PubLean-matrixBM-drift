module

public import InfiniteDyson.DenseWegnerModelCorrespondenceGUE

/-! Actual GUE model family and its final correspondence. The sole law
premise is the native one-time spectral image supplied by source integration. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open InterlacingDiffusions
open scoped Topology BigOperators ENNReal NNReal
namespace InfiniteDyson
noncomputable section

/-- A concrete actual GUE model for every original finite simple row.
The strict source representation and particle count are derived. -/
def denseWegnerGUEModels : DenseWegnerMatrixModels := fun ξ P hs hf t ht =>
  let e := denseWegnerStrictEncoding ξ hs hf
  let M := denseWegnerGUEModel e.point.val t ht
  { size := M.size
    mass_eq_size := (congrArg (fun ζ : Configuration => ζ.mass univ) e.configuration_eq).symm.trans M.mass_eq_size
    law := M.law
    probability := M.probability
    physical := M.physical
    measurable_physical := M.measurable_physical
    hermitian := M.hermitian
    invertible := M.invertible }

/-- The actual remaining one-time law identity, stated on native finite
configurations of the constructed intrinsic physical GUE matrices. -/
def DenseWegnerNativeGUESpectralLaw : Prop :=
  ∀ (n : ℕ) (y : StrictY n) (t : ℝ), 0 < t →
    denseWegnerSpectralImage (denseWegnerGUEPhysicalLaw y.val t)=
      (gaussianDyson n t.toNNReal y).map strictChamberConfiguration

/-- Exact source representation of the concrete model's physical matrix. -/
theorem denseWegnerGUEModels_physical
    (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
    (t : ℝ) (ht : 0 < t) :
    (denseWegnerGUEModels ξ P hs hf t ht).physical=
      denseWegnerGUEPhysical (denseWegnerStrictEncoding ξ hs hf).point.val t := rfl

theorem denseWegnerGUEModels_size
    (ξ : Configuration) (P : ConfigurationLaw) (hs : ξ.Simple) (hf : FiniteDysonLaw ξ P)
    (t : ℝ) (ht : 0 < t) :
    (denseWegnerGUEModels ξ P hs hf t ht).size=(denseWegnerStrictEncoding ξ hs hf).size := rfl

/-- Source integration's native fixed-time law identity gives the exact
matrix/Dyson closed-hit correspondence for this actual model family. -/
theorem denseWegnerGUEModels_spectralCorrespondence (hLaw : DenseWegnerNativeGUESpectralLaw) :
    DenseWegnerMatrixSpectralCorrespondence denseWegnerGUEModels := by
  apply denseWegnerMatrixSpectralCorrespondence_of_native_spectral_images
  intro ξ P hs hf t ht
  let e := denseWegnerStrictEncoding ξ hs hf
  refine ⟨denseWegnerGUEIntrinsicPhysical e.point.val t,
    measurable_denseWegnerGUEIntrinsicPhysical e.point.val t,?_,?_⟩
  · exact denseWegnerGUEIntrinsicPhysical_ae_coe e.point.val t
  · exact hLaw e.size e.point t ht

/-- Once the native law identity and the displayed APSSS vector estimate
are supplied, the literal source interval-density input follows. -/
theorem denseWegnerIntervalInput_of_native_GUE_law
    (hLaw : DenseWegnerNativeGUESpectralLaw)
    (hTail : DenseWegnerUniformVectorTail denseWegnerGUEModels) : DenseWegnerIntervalInput :=
  denseWegnerIntervalInput_of_matrix_inputs denseWegnerGUEModels
    (denseWegnerGUEModels_spectralCorrespondence hLaw) hTail

end
end InfiniteDyson
