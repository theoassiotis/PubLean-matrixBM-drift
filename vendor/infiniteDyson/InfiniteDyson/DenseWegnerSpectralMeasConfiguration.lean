module

public import InfiniteDyson.DenseWegnerSpectralMeasOrdered
public import InfiniteDyson.ConfigurationStandardBorel

/-! The measurable actual finite Hermitian spectral configuration, its
unitary action, and native law pushforwards. No matrix--Dyson identity is
assumed or asserted here. -/

@[expose] public section
open Set Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace InfiniteDyson
noncomputable section

/-- The native finite configuration of actual Hermitian eigenvalues. -/
def denseWegnerSpectralConfiguration {N : ℕ} (H : CauchyMoments.HermitianMatrix N) : Configuration :=
  Configuration.ofTuple (denseWegnerAscendingSpectrum H)

theorem measurable_denseWegnerSpectralConfiguration (N : ℕ) :
    Measurable (@denseWegnerSpectralConfiguration N) :=
  (Configuration.continuous_ofTuple N).measurable.comp (measurable_denseWegnerAscendingSpectrum N)

/-- Sorting changes no labels in the actual counting measure. -/
theorem denseWegnerSpectralConfiguration_eq_ofTuple {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    denseWegnerSpectralConfiguration H=Configuration.ofTuple H.isHermitian.eigenvalues := by
  apply Configuration.ext_mass
  change (∑ i : Fin N, Measure.dirac (denseWegnerAscendingSpectrum H i))=
    ∑ i : Fin N, Measure.dirac (H.isHermitian.eigenvalues i)
  exact Equiv.sum_comp (Tuple.sort H.isHermitian.eigenvalues)
    (fun i => Measure.dirac (H.isHermitian.eigenvalues i))

/-- The finite spectral configuration retains all eigenvalue multiplicities. -/
theorem denseWegnerSpectralConfiguration_mass {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    (denseWegnerSpectralConfiguration H).mass=∑ i : Fin N, Measure.dirac (H.isHermitian.eigenvalues i) := by
  rw [denseWegnerSpectralConfiguration_eq_ofTuple]
  rfl

theorem denseWegnerSpectralConfiguration_mass_univ {N : ℕ} (H : CauchyMoments.HermitianMatrix N) :
    (denseWegnerSpectralConfiguration H).mass univ=(N : ℝ≥0∞) := by
  rw [denseWegnerSpectralConfiguration_mass,Measure.finsetSum_apply]
  simp

/-- A diagonal matrix acts as its original native tuple configuration,
regardless of order or repeated entries. -/
theorem denseWegnerSpectralConfiguration_diagonal {N : ℕ} (x : Fin N → ℝ) :
    denseWegnerSpectralConfiguration (CauchyMoments.hermitianDiagonal x)=Configuration.ofTuple x := by
  apply Configuration.ext_mass
  change (∑ i : Fin N, Measure.dirac (denseWegnerAscendingSpectrum (CauchyMoments.hermitianDiagonal x) i))=
    ∑ i : Fin N, Measure.dirac (x i)
  rw [denseWegnerAscendingSpectrum_diagonal]
  exact Equiv.sum_comp (Tuple.sort x) (fun i => Measure.dirac (x i))

theorem denseWegnerSpectralConfiguration_classFunction (N : ℕ) :
    CauchyMoments.HermitianClassFunction (@denseWegnerSpectralConfiguration N) := by
  intro U H
  exact congrArg Configuration.ofTuple (denseWegnerAscendingSpectrum_classFunction N U H)

/-- Arbitrary measurable Hermitian perturbations have a measurable native
spectral configuration, ready for either fixed-time law route. -/
theorem measurable_denseWegnerSpectralConfiguration_comp
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → CauchyMoments.HermitianMatrix N} (hH : Measurable H) :
    Measurable (fun ω => denseWegnerSpectralConfiguration (H ω)) :=
  (measurable_denseWegnerSpectralConfiguration N).comp hH

/-- The actual spectral image of any matrix measure is a native law. -/
def denseWegnerSpectralImage {N : ℕ} (μ : Measure (CauchyMoments.HermitianMatrix N)) : Measure Configuration :=
  μ.map denseWegnerSpectralConfiguration

theorem hasLaw_denseWegnerSpectralConfiguration {N : ℕ}
    (μ : Measure (CauchyMoments.HermitianMatrix N)) :
    HasLaw denseWegnerSpectralConfiguration (denseWegnerSpectralImage μ) μ :=
  hasLaw_map (measurable_denseWegnerSpectralConfiguration N).aemeasurable

/-- Unitary conjugation of a matrix measure preserves its exact native
spectral image. -/
theorem denseWegnerSpectralImage_conjugate {N : ℕ}
    (μ : Measure (CauchyMoments.HermitianMatrix N)) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    denseWegnerSpectralImage (μ.map (CauchyMoments.hermitianConjugate U))=denseWegnerSpectralImage μ := by
  unfold denseWegnerSpectralImage
  rw [Measure.map_map (measurable_denseWegnerSpectralConfiguration N)
    (CauchyMoments.continuous_hermitianConjugate U).measurable]
  exact congrArg (fun f => μ.map f) (funext fun H => denseWegnerSpectralConfiguration_classFunction N U H)

end
end InfiniteDyson
