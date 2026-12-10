module

public import MatrixBougerol.BrownianCharacterizationAssembly
public import MatrixBougerol.CharacteristicIncrementLaw

/-! # Brownian drivers from conditional projection characteristic identities

Characteristic-function uniqueness identifies each restricted-event scalar
law, including events of zero mass. Finite-dimensional Cramér--Wold then
produces the joint Gaussian increment law and independence from the whole
specified filtration past. Gaussianity is a conclusion throughout.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open MatrixBougerol.BrownianCharacterizationAssembly

namespace MatrixBMDrift

/-- The complete finite Brownian-driver contract in the original filtration.
The pair increment is independent of the past even when its two labels coincide. -/
structure AppendixBrownianDriverContract {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ι → ℝ) : Prop where
  adapted : StronglyAdapted ℱ B
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)
  initial : B 0 =ᵐ[P] 0
  brownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P
  path_independent : iIndepFun (fun i ω t => B t ω i) P
  vector_increment_law : ∀ s t, s ≤ t →
    HasLaw (fun ω => B t ω - B s ω) (Measure.pi (fun _ : ι => gaussianReal 0 (t-s))) P
  vector_increment_past : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P
  increment_past : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω i - B s ω i) inferInstance) (ℱ s) P
  cross_increment : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B t ω i - B s ω i) (fun ω => B t ω j - B s ω j) P
  pair_increment_past : ∀ i j s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (B t ω i - B s ω i, B t ω j - B s ω j)) inferInstance) (ℱ s) P

/-- The scalar restricted-event bridge uses characteristic-function uniqueness
for finite measures and the explicit Gaussian characteristic function. No
Gaussian-law or independence hypothesis is required, including on null events. -/
theorem appendix_map_restrict_eq_smul_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (v : ℝ≥0) (A : Set Ω)
    (hc : ∀ θ : ℝ, (∫ ω in A, Complex.exp ((θ * X ω : ℝ) * Complex.I) ∂P) =
      (P.real A : ℂ) * Complex.exp (-((v : ℝ) * θ ^ 2 / 2 : ℝ))) :
    (P.restrict A).map X = (P A) • gaussianReal 0 v := by
  let : IsFiniteMeasure (P A • gaussianReal 0 v) :=
    (gaussianReal 0 v).smul_finite (measure_ne_top P A)
  apply Measure.ext_of_charFun
  funext θ
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  rw [hc, charFun_apply_real, integral_smul_measure]
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, measureReal_def]

private theorem appendix_increment_readout_indep_past
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {m : MeasurableSpace Ω} {X : Ω → E}
    (h : Indep (MeasurableSpace.comap X inferInstance) m P)
    (f : E → F) (hf : Measurable f) :
    Indep (MeasurableSpace.comap (f ∘ X) inferInstance) m P := by
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X :=
    Measurable.of_comap_le le_rfl
  exact indep_of_indep_of_le_left h (hf.comp hX).comap_le

/-- All projection characteristic identities on all original past events
produce genuine independent Brownian coordinates and every increment/past
condition required by the same-filtration vector Itô construction. -/
theorem appendixBrownianDrivers_of_projection_event_characteristic
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ι → ℝ)
    (hBa : StronglyAdapted ℱ B) (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hB0 : B 0 =ᵐ[P] 0)
    (hc : ∀ s t, s ≤ t → ∀ θ : ι → ℝ, ∀ A, MeasurableSet[ℱ s] A → ∀ ξ : ℝ,
      (∫ ω in A, Complex.exp ((ξ * (∑ i, θ i * (B t ω i - B s ω i)) : ℝ) * Complex.I) ∂P) =
        (P.real A : ℂ) * Complex.exp
          (-((((t-s) * (∑ i, θ i ^ 2).toNNReal : ℝ≥0) : ℝ) * ξ ^ 2 / 2 : ℝ))) :
    AppendixBrownianDriverContract P ℱ B := by
  have hevents (s t : ℝ≥0) (hst : s ≤ t) (θ : ι → ℝ) (A : Set Ω)
      (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map (fun ω => ∑ i, θ i * (B t ω i - B s ω i)) =
        (P A) • gaussianReal 0 ((t-s) * (∑ i, θ i ^ 2).toNNReal) := by
    apply appendix_map_restrict_eq_smul_gaussianReal _ ?_ _ A (hc s t hst θ A hA)
    simpa only [Function.comp_def, linearProjection_apply, Pi.sub_apply] using
      (linearProjection θ).measurable.comp
        (((hBa t).mono (ℱ.le t)).sub ((hBa s).mono (ℱ.le s))).measurable
  obtain ⟨_, hBrownian, hIndependent⟩ :=
    brownian_family_of_projection_event_laws ℱ B hBa hBc hB0 hevents
  have hvector (s t : ℝ≥0) (hst : s ≤ t) :=
    gaussianLaw_and_indep_of_projection_event_laws (ℱ s) (ℱ.le s)
      (fun ω => B t ω - B s ω)
      (((hBa t).mono (ℱ.le t)).sub ((hBa s).mono (ℱ.le s))).measurable
      (t-s) (hevents s t hst)
  refine ⟨hBa, hBc, hB0, hBrownian, hIndependent,
    fun s t hst => (hvector s t hst).1,
    fun s t hst => (hvector s t hst).2, ?_, ?_, ?_⟩
  · intro i s t hst
    exact appendix_increment_readout_indep_past (hvector s t hst).2
      (fun z : ι → ℝ => z i) (measurable_pi_apply i)
  · intro i j hij s t _
    exact (hIndependent.indepFun hij).comp
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
      ((measurable_pi_apply t).sub (measurable_pi_apply s))
  · intro i j s t hst
    exact appendix_increment_readout_indep_past (hvector s t hst).2
      (fun z : ι → ℝ => (z i,z j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

end MatrixBMDrift
