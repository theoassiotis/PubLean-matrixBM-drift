module

public import MatrixBMDrift.SpectralPathTilt
public import MatrixBMDrift.DriftGramMarkov
public import MatrixBMDrift.MatrixBesselNormalization
import MatrixBMDrift.HorizonDoob
import MatrixBMDrift.ConditionedLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace MatrixBMDrift

noncomputable def spectralOrbitH {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n)
    (x : ClosedChamber n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralOrbitWeight hkn M x)

theorem measurable_spectralOrbitH {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    Measurable (spectralOrbitH hkn M) :=
  (measurable_spectralOrbitWeight hkn M).ennreal_ofReal

theorem spectralOrbitH_pos_finite {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n)
    (x : ClosedChamber n) : 0 < spectralOrbitH hkn M x ∧ spectralOrbitH hkn M x < ∞ :=
  ⟨ENNReal.ofReal_pos.mpr (spectralOrbitWeight_pos hkn M x), ENNReal.ofReal_lt_top⟩

section

attribute [local irreducible] gramOrbitWeight spectralOrbitWeight spectralConjugate gram

/-- The spectral orbit weight inherits the Gram eigenrelation by Haar averaging
and equivariance of the central Gram transitions. -/
theorem lintegral_centralSpectralSemigroup_spectralOrbitH {k n : ℕ}
    (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (x : ClosedChamber n) :
    (∫⁻ y, spectralOrbitH hkn M y ∂(centralSpectralSemigroup hkn).kernel t x) =
      gramOrbitEigenvalue M t * spectralOrbitH hkn M x := by
  obtain ⟨X, rfl⟩ : ∃ X : PSDMatrix n, ascendingEigenvalues X = x :=
    ⟨spectralDiagonal x, ascendingEigenvalues_spectralDiagonal x⟩
  let μ := centralGramKernel hkn t X
  let ν := unitaryHaar n
  let U := Matrix.unitaryGroup (Fin n) ℂ
  let f := fun (Y : PSDMatrix n) (V : U) =>
    ENNReal.ofReal (gramOrbitWeight hkn M (spectralConjugate V Y))
  have hf : Measurable (Function.uncurry f) :=
    (measurable_gramOrbitWeight hkn M).ennreal_ofReal.comp
      ((continuous_spectralConjugate n).comp continuous_swap).measurable
  let _ : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  rw [centralSpectralSemigroup_kernel, lintegral_map (measurable_spectralOrbitH hkn M)
    (measurable_ascendingEigenvalues n)]
  simp only [spectralOrbitH, ofReal_spectralOrbitWeight_ascendingEigenvalues]
  change (∫⁻ Y, ∫⁻ V, f Y V ∂ν ∂μ) = gramOrbitEigenvalue M t * ∫⁻ V, f X V ∂ν
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have havg (V : U) : (∫⁻ Y, f Y V ∂μ) = gramOrbitEigenvalue M t * f X V := by
    change (∫⁻ Y, ENNReal.ofReal (gramOrbitWeight hkn M (spectralConjugate V Y)) ∂μ) = _
    rw [← lintegral_map (measurable_gramOrbitWeight hkn M).ennreal_ofReal
      (measurable_spectralConjugate_fixed V)]
    dsimp only [μ]
    rw [centralGramKernel_map_conjugate, lintegral_centralGramKernel_gramOrbitWeight,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  simp_rw [havg]
  exact lintegral_const_mul _ (hf.comp (measurable_const.prodMk measurable_id))

end

private theorem spectralOrbit_transformSemigroup {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    let Q := fun t =>
      let _ := (centralSpectralSemigroup hkn).isMarkov t
      InterlacingDiffusions.hTransform ((centralSpectralSemigroup hkn).kernel t)
        (gramOrbitEigenvalue M t) (spectralOrbitH hkn M)
    Q 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Q t)) ∧
      ∀ s t, Q (s+t) = (Q t).comp (Q s) := by
  let (t : Time) : IsMarkovKernel ((centralSpectralSemigroup hkn).kernel t) :=
    (centralSpectralSemigroup hkn).isMarkov t
  exact InterlacingDiffusions.hTransform_semigroup (centralSpectralSemigroup hkn).kernel
    (gramOrbitEigenvalue M) (measurable_spectralOrbitH hkn M) (spectralOrbitH_pos_finite hkn M)
    (gramOrbitEigenvalue_pos_finite M) (gramOrbitEigenvalue_zero M) (gramOrbitEigenvalue_add M)
    (centralSpectralSemigroup hkn).zero (centralSpectralSemigroup hkn).add
    (lintegral_centralSpectralSemigroup_spectralOrbitH hkn M)

/-- The spectral Doob transform on the entire closed chamber, with the actual
Haar weight. -/
noncomputable def driftSpectralOrbitSemigroup {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) :
    MarkovSemigroup (ClosedChamber n) where
  kernel t :=
    let _ := (centralSpectralSemigroup hkn).isMarkov t
    InterlacingDiffusions.hTransform ((centralSpectralSemigroup hkn).kernel t)
      (gramOrbitEigenvalue M t) (spectralOrbitH hkn M)
  isMarkov := by exact (spectralOrbit_transformSemigroup hkn M).2.1
  zero := by exact (spectralOrbit_transformSemigroup hkn M).1
  add := by exact (spectralOrbit_transformSemigroup hkn M).2.2

theorem driftSpectralOrbitSemigroup_kernel {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n)
    (t : Time) (x : ClosedChamber n) :
    (driftSpectralOrbitSemigroup hkn M).kernel t x =
      ((centralSpectralSemigroup hkn).kernel t x).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-driftEnergy M * (t : ℝ) / 2) *
          (spectralOrbitWeight hkn M y / spectralOrbitWeight hkn M x))) := by
  let _ := (centralSpectralSemigroup hkn).isMarkov t
  change InterlacingDiffusions.hTransform ((centralSpectralSemigroup hkn).kernel t)
    (gramOrbitEigenvalue M t) (spectralOrbitH hkn M) x = _
  rw [InterlacingDiffusions.hTransform, InterlacingDiffusions.weightedKernel,
    Kernel.withDensity_apply _ (InterlacingDiffusions.measurable_weight
      (measurable_spectralOrbitH hkn M) (measurable_spectralOrbitH hkn M) _)]
  congr 1
  funext y
  change (gramOrbitEigenvalue M t)⁻¹ * ENNReal.ofReal (spectralOrbitWeight hkn M y) /
      ENNReal.ofReal (spectralOrbitWeight hkn M x) = _
  rw [gramOrbitEigenvalue_inv, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_div_of_pos (spectralOrbitWeight_pos hkn M x), mul_div_assoc]

/-- The centered ordered spectrum is Markov in its own natural past. -/
theorem IsComplexMatrixBrownian.hasMarkovLaw_centralSpectrum
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (hkn : n ≤ k) :
    HasMarkovLaw P (fun t ω => ascendingEigenvalues (gram (B t ω)))
      (centralSpectralSemigroup hkn) :=
  (h.hasMarkovLaw_gram hkn).project ascendingEigenvalues (measurable_ascendingEigenvalues n)
    spectralDiagonal (continuous_spectralDiagonal n).measurable
    ascendingEigenvalues_spectralDiagonal (fun t X =>
      map_centralGramKernel_eq_of_spectrum_eq hkn t
        (ascendingEigenvalues_spectralDiagonal (ascendingEigenvalues X)))

/-- The ordered spectrum of the drifted Gram process has the spectral orbital
Doob Markov law, with no assumption about the multiplicities of the drift. -/
theorem IsComplexMatrixBrownian.hasMarkovLaw_driftedSpectrum
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B)
    (hkn : n ≤ k) (M : CMatrix k n) :
    HasMarkovLaw P (fun t ω => ascendingEigenvalues (driftedGram B M t ω))
      (driftSpectralOrbitSemigroup hkn M) := by
  apply hasMarkovLaw_of_horizon_doob
    (Y := fun t ω => ascendingEigenvalues (driftedGram B M t ω))
    (h.hasMarkovLaw_centralSpectrum hkn)
    (fun t => (measurable_ascendingEigenvalues n).comp
      (measurable_gram.comp ((h.2.1 t).add_const _)))
    (spectralOrbitH hkn M) (measurable_spectralOrbitH hkn M) (spectralOrbitH_pos_finite hkn M)
    (gramOrbitEigenvalue M) (gramOrbitEigenvalue_pos_finite M) (gramOrbitEigenvalue_add M)
    (fun t => rfl)
  intro T
  simpa only [spectralOrbitH, gramOrbitEigenvalue_inv, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    using h.map_spectralPath_drift hkn M T

theorem IsComplexMatrixBrownian.driftedSpectrum_zero_ae
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {P : Measure Ω}
    {B : Time → Ω → CMatrix k n} (h : IsComplexMatrixBrownian P B) (M : CMatrix k n) :
    ∀ᵐ ω ∂P, (ascendingEigenvalues (driftedGram B M 0 ω)).val = 0 := by
  filter_upwards [h.driftedGram_zero_ae M] with ω hω
  have hX : driftedGram B M 0 ω = (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) :=
    Subtype.ext hω
  rw [hX, ascendingEigenvalues_zero_for_normalization]

theorem driftEnergy_eq_sum_ascendingEigenvalues {k n : ℕ} (M : CMatrix k n) :
    driftEnergy M = ∑ i, (ascendingEigenvalues (gram M)).val i := by
  apply Complex.ofReal_injective
  rw [ofReal_driftEnergy, Complex.ofReal_sum, ← sum_ascendingEigenvalues (gram M)]
  exact (gram M).property.1.trace_eq_sum_eigenvalues

/-- The explicit transition density follows by inserting the central density
and double-unitary Bessel evaluation into the checked spectral transform. -/
theorem driftSpectralOrbitSemigroup_hasDensityOn_of_evaluations
    {k n : ℕ} (hkn : n ≤ k) (M : CMatrix k n) (t : Time) (x : ClosedChamber n)
    (hcentral : HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
      volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val))
    {c : ℝ} (hc : 0 < c) (hformula : ∀ x : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val x.val = c * spectralOrbitWeight hkn M x) :
    HasDensityOn (Measure.map Subtype.val ((driftSpectralOrbitSemigroup hkn M).kernel t x))
      volume (positiveChamber n)
      (driftSpectralDensity ((k - n : ℕ) : ℝ) (ascendingEigenvalues (gram M)).val t x.val) := by
  let g (y : ClosedChamber n) := Real.exp (-driftEnergy M * (t : ℝ) / 2) *
    (spectralOrbitWeight hkn M y / spectralOrbitWeight hkn M x)
  let e : ClosedChamber n → Row n := Subtype.val
  let G := Function.extend e g (fun _ => 0)
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (isClosed_closedChamber n).measurableSet
  have hg : Measurable g :=
    ((measurable_spectralOrbitWeight hkn M).div_const _).const_mul _
  have hG : Measurable G := he.measurable_extend hg measurable_const
  have hGe y : G (e y) = g y := he.injective.extend_apply _ _ _
  have hg0 y : 0 ≤ g y := mul_nonneg (Real.exp_nonneg _) (div_nonneg
    (spectralOrbitWeight_pos hkn M y).le (spectralOrbitWeight_pos hkn M x).le)
  have hG0 y : 0 ≤ G y := by
    by_cases h : y ∈ Set.range e
    · obtain ⟨z, rfl⟩ := h
      rw [hGe]
      exact hg0 z
    · change 0 ≤ Function.extend e g (fun _ => 0) y
      rw [Function.extend_apply' g _ _ h]
  rw [driftSpectralOrbitSemigroup_kernel]
  change HasDensityOn ((((centralSpectralSemigroup hkn).kernel t x).withDensity
    (fun y => ENNReal.ofReal (g y))).map e) _ _ _
  simp_rw [← hGe]
  rw [map_withDensity_comp _ e he.measurable _ hG.ennreal_ofReal]
  apply (hcentral.withDensity_mul hG hG0).congr_ae
  filter_upwards [ae_restrict_mem (isOpen_orderedIn isOpen_Ioi).measurableSet] with y hy
  have hy' : y ∈ closedChamber n := ⟨fun i => (hy.1 i).le, hy.2.monotone⟩
  let z : ClosedChamber n := ⟨y, hy'⟩
  change centralSpectralDensity _ t x.val (e z) * G (e z) =
    driftSpectralDensity _ _ t x.val (e z)
  rw [hGe, driftSpectralDensity, hformula z, hformula x, mul_div_mul_left _ _ hc.ne']
  simp only [g, driftEnergy_eq_sum_ascendingEigenvalues, mul_comm]

/-- Theorem 1.1 follows from the explicit central spectral density, the
double-unitary Bessel evaluation, and simultaneous positive-time interiority.
The drift and its multiplicities are unrestricted in this reduction. -/
theorem theorem11_of_spectral_evaluations_and_interiority
    {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} (hkn : n ≤ k)
    (hcentral : ∀ (t : Time), 0 < t → ∀ x : ClosedChamber n,
      HasDensityOn (Measure.map Subtype.val ((centralSpectralSemigroup hkn).kernel t x))
        volume (positiveChamber n) (centralSpectralDensity ((k - n : ℕ) : ℝ) t x.val))
    (horbit : ∀ M : CMatrix k n, ∃ c : ℝ, 0 < c ∧ ∀ x : ClosedChamber n,
      doubleAlternant (fun a z => besselSeries ((k - n : ℕ) : ℝ) (a * z))
        (ascendingEigenvalues (gram M)).val x.val = c * spectralOrbitWeight hkn M x)
    (hinterior : ∀ (P : Measure Ω) (B : Time → Ω → CMatrix k n) (M : CMatrix k n),
      IsComplexMatrixBrownian P B →
      ∀ᵐ ω ∂P, ∀ t : Time, 0 < t →
        (ascendingEigenvalues (driftedGram B M t ω)).val ∈ positiveChamber n) :
    theorem11Statement k n (Ω := Ω) := by
  intro _ P B M hB
  obtain ⟨c, hc, hformula⟩ := horbit M
  exact ⟨driftSpectralOrbitSemigroup hkn M, hB.hasMarkovLaw_driftedSpectrum hkn M,
    hB.driftedSpectrum_zero_ae M, hinterior P B M hB,
    fun t ht x => driftSpectralOrbitSemigroup_hasDensityOn_of_evaluations hkn M t x
      (hcentral t ht x) hc hformula⟩

end MatrixBMDrift
