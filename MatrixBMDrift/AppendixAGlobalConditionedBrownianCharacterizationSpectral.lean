module

public import MatrixBMDrift.AppendixAGlobalConditionedBrownianCharacterization

/-! # True projection exponential martingales produce Brownian drivers

The measurable conditional multiplier is handled by the checked scalar
spectral-martingale receiver. Scaling the complete vector frequency produces
all characteristic frequencies needed for Gaussian measure uniqueness.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.CharacteristicIncrementLaw

namespace MatrixBMDrift

/-- The literal vector exponential: the compensator is positive because
the exponent's oscillatory part is imaginary. -/
def appendixBrownianSpectralProcess {ι Ω : Type*} [Fintype ι]
    (B : ℝ≥0 → Ω → ι → ℝ) (θ : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp (((((∑ i, θ i ^ 2) * (t : ℝ) / 2) : ℝ) : ℂ) +
    (((∑ i, θ i * B t ω i) : ℝ) : ℂ) * Complex.I)

theorem appendix_projection_stronglyAdapted {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ι → ℝ) (hBa : StronglyAdapted ℱ B) (θ : ι → ℝ) :
    StronglyAdapted ℱ (fun t ω => ∑ i, θ i * B t ω i) := by
  intro t
  simpa only [Function.comp_def, linearProjection_apply] using
    (linearProjection θ).continuous.comp_stronglyMeasurable (hBa t)

/-- The scalar spectral test of a projection is exactly the vector test at
the scaled frequency, with no distributional premise. -/
theorem appendix_spectralProcess_projection {ι Ω : Type*} [Fintype ι]
    (B : ℝ≥0 → Ω → ι → ℝ) (θ : ι → ℝ) (ξ : ℝ) :
    spectralProcess (∑ i, θ i ^ 2).toNNReal ξ (fun t ω => ∑ i, θ i * B t ω i) =
      appendixBrownianSpectralProcess B (fun i => ξ * θ i) := by
  have hq : 0 ≤ ∑ i, θ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (θ i)
  have hs : (∑ i, (ξ * θ i)^2) = ξ^2 * ∑ i, θ i^2 := by
    simp only [mul_pow, Finset.mul_sum]
  have hp (t : ℝ≥0) (ω : Ω) : (∑ i, (ξ * θ i) * B t ω i) =
      ξ * ∑ i, θ i * B t ω i := by simp only [Finset.mul_sum, mul_assoc]
  funext t ω
  unfold spectralProcess appendixBrownianSpectralProcess
  rw [hs, hp, Real.coe_toNNReal _ hq]

/-- Conditional characteristic identities directly yield the original-
filtration Brownian contract. The characters are integrable by their unit norm. -/
theorem appendixBrownianDrivers_of_conditional_characteristic
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ι → ℝ)
    (hBa : StronglyAdapted ℱ B) (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hB0 : B 0 =ᵐ[P] 0)
    (hc : ∀ s t, s ≤ t → ∀ θ : ι → ℝ, ∀ ξ : ℝ,
      P[fun ω => Complex.exp ((ξ * (∑ i, θ i * (B t ω i - B s ω i)) : ℝ) * Complex.I) | ℱ s]
        =ᵐ[P] fun _ => Complex.exp
          (-((((t-s) * (∑ i, θ i ^ 2).toNNReal : ℝ≥0) : ℝ) * ξ ^ 2 / 2 : ℝ))) :
    AppendixBrownianDriverContract P ℱ B := by
  apply appendixBrownianDrivers_of_projection_event_characteristic ℱ B hBa hBc hB0
  intro s t hst θ A hA ξ
  have hm : StronglyMeasurable (fun ω => ∑ i, θ i * (B t ω i - B s ω i)) := by
    simpa only [Function.comp_def, linearProjection_apply, Pi.sub_apply] using
      (linearProjection θ).continuous.comp_stronglyMeasurable
        (((hBa t).mono (ℱ.le t)).sub ((hBa s).mono (ℱ.le s)))
  have hi := integrable_character (P := P) _ hm ξ
  rw [← setIntegral_condExp (ℱ.le s) hi hA]
  rw [setIntegral_congr_ae (ℱ.le s A hA) ((hc s t hst θ ξ).mono fun _ h _ => h), integral_const]
  simp only [Measure.restrict_apply_univ, measureReal_def, Complex.real_smul]

/-- The usual all-vector-frequency conditional characteristic formula suffices;
there is no separate scalar-frequency hypothesis. Scaling the complete vector
produces all scalar characteristic frequencies of each projection. -/
theorem appendixBrownianDrivers_of_vector_conditional_characteristic
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ι → ℝ)
    (hBa : StronglyAdapted ℱ B) (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hB0 : B 0 =ᵐ[P] 0)
    (hc : ∀ s t, s ≤ t → ∀ θ : ι → ℝ,
      P[fun ω => Complex.exp (((∑ i, θ i * (B t ω i-B s ω i)) : ℝ) * Complex.I) | ℱ s]
        =ᵐ[P] fun _ => Complex.exp (-(((t-s : ℝ≥0) : ℝ) * (∑ i, θ i^2) / 2 : ℝ))) :
    AppendixBrownianDriverContract P ℱ B := by
  apply appendixBrownianDrivers_of_conditional_characteristic ℱ B hBa hBc hB0
  intro s t hst θ ξ
  have hp (ω : Ω) : (∑ i, (ξ * θ i) * (B t ω i-B s ω i)) =
      ξ * ∑ i, θ i * (B t ω i-B s ω i) := by
    simp only [Finset.mul_sum, mul_assoc]
  have hs : (∑ i, (ξ * θ i)^2) = ξ^2 * ∑ i, θ i^2 := by
    simp only [mul_pow, Finset.mul_sum]
  have hq : 0 ≤ ∑ i, θ i^2 := Finset.sum_nonneg fun i _ => sq_nonneg (θ i)
  have h := hc s t hst (fun i => ξ * θ i)
  simp only [hp] at h
  apply h.trans
  apply Eventually.of_forall
  intro ω
  apply congrArg Complex.exp
  rw [hs, NNReal.coe_mul, Real.coe_toNNReal _ hq]
  push_cast
  ring

/-- True martingales for the actual vector characteristic exponentials imply
the conditional Gaussian increment formula. The proof multiplies by the
bounded past-measurable inverse character through the scalar receiver. -/
theorem appendix_conditional_characteristic_of_spectral_martingales
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ι → ℝ)
    (hBa : StronglyAdapted ℱ B)
    (hM : ∀ θ, Martingale (appendixBrownianSpectralProcess B θ) ℱ P)
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ι → ℝ) (ξ : ℝ) :
    P[fun ω => Complex.exp ((ξ * (∑ i, θ i * (B t ω i - B s ω i)) : ℝ) * Complex.I) | ℱ s]
      =ᵐ[P] fun _ => Complex.exp
        (-((((t-s) * (∑ i, θ i ^ 2).toNNReal : ℝ≥0) : ℝ) * ξ ^ 2 / 2 : ℝ)) := by
  let U := fun t ω => ∑ i, θ i * B t ω i
  have hUa := appendix_projection_stronglyAdapted ℱ B hBa θ
  have hm : Martingale (spectralProcess (∑ i, θ i^2).toNNReal ξ U) ℱ P := by
    rw [show spectralProcess (∑ i, θ i^2).toNNReal ξ U =
      appendixBrownianSpectralProcess B (fun i => ξ * θ i) from
        appendix_spectralProcess_projection B θ ξ]
    exact hM _
  have h := condExp_increment_characteristic ℱ U hUa _ ξ hm hst
  have he (ω : Ω) : U t ω-U s ω = ∑ i, θ i * (B t ω i-B s ω i) := by
    simp only [U, mul_sub, Finset.sum_sub_distrib]
  simpa only [he, mul_comm (∑ i, θ i ^ 2).toNNReal (t-s)] using h

/-- The final generic receiver: the actual continuous adapted zero-start
finite vector is an independent Brownian driver family on its original basis.
All Gaussian laws and all individual/pair increment-past conditions are proved. -/
theorem appendixBrownianDrivers_of_spectral_martingales
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ι → ℝ)
    (hBa : StronglyAdapted ℱ B) (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hB0 : B 0 =ᵐ[P] 0)
    (hM : ∀ θ, Martingale (appendixBrownianSpectralProcess B θ) ℱ P) :
    AppendixBrownianDriverContract P ℱ B :=
  appendixBrownianDrivers_of_conditional_characteristic ℱ B hBa hBc hB0
    (appendix_conditional_characteristic_of_spectral_martingales ℱ B hBa hM)

end MatrixBMDrift
