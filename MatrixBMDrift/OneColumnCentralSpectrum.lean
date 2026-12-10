module

public import MatrixBMDrift.BesqSemigroup
public import MatrixBMDrift.SpectralOrbitSemigroup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace MatrixBMDrift

@[fun_prop]
theorem continuous_driftEnergy (k n : ℕ) : Continuous (driftEnergy : CMatrix k n → ℝ) := by
  unfold driftEnergy
  fun_prop

/-- Completing the square in a real Gaussian with variance `t`. -/
theorem integral_gaussianReal_exp_neg_shift_sq (t : Time) (ht : 0 < t)
    (u d : ℝ) (hu : 0 ≤ u) :
    (∫ z, Real.exp (-u * (z + d) ^ 2) ∂gaussianReal 0 t) =
      (√(1 + 2 * (t : ℝ) * u))⁻¹ *
        Real.exp (-u * d ^ 2 / (1 + 2 * (t : ℝ) * u)) := by
  have ht' : 0 < (t : ℝ) := ht
  let A := 1 + 2 * (t : ℝ) * u
  have hA : 0 < A := by dsimp [A]; positivity
  let a := A / (2 * (t : ℝ))
  let b := 2 * (t : ℝ) * u * d / A
  have hExp (z : ℝ) : -(z - 0) ^ 2 / (2 * (t : ℝ)) + -u * (z + d) ^ 2 =
      -u * d ^ 2 / A + -a * (z + b) ^ 2 := by
    dsimp [a, b, A] at *
    field_simp [ht'.ne', hA.ne']
    ring
  rw [integral_gaussianReal_eq_integral_smul ht.ne']
  simp_rw [smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add, hExp, Real.exp_add]
  rw [integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun z : ℝ => Real.exp (-a * z ^ 2)), integral_gaussian]
  have hπ : 0 < 2 * Real.pi * (t : ℝ) := by positivity
  have hsqrt : √(Real.pi / a) = √(2 * Real.pi * (t : ℝ)) / √A := by
    rw [← Real.sqrt_div hπ.le]
    congr 1
    dsimp only [a]
    field_simp [ht'.ne', hA.ne']
  rw [hsqrt]
  simp only [← mul_assoc]
  change (√(2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp (-u * d ^ 2 / A) * _ =
    (√A)⁻¹ * Real.exp (-u * d ^ 2 / A)
  field_simp [(Real.sqrt_pos.mpr hπ).ne', (Real.sqrt_pos.mpr hA).ne']

/-- Product of the real-coordinate Gaussian Laplace identities. The number of
coordinates is twice the number of complex entries. -/
theorem lintegral_matrixGaussian_exp_neg_driftEnergy_add {k n : ℕ}
    (A : CMatrix k n) (t : Time) (ht : 0 < t) (u : ℝ) (hu : 0 ≤ u) :
    (∫⁻ Z, ENNReal.ofReal (Real.exp (-u * driftEnergy (A + Z))) ∂matrixGaussian k n t) =
      ENNReal.ofReal ((1 + 2 * (t : ℝ) * u) ^ (-(k * n : ℕ) : ℝ) *
        Real.exp (-u * driftEnergy A / (1 + 2 * (t : ℝ) * u))) := by
  let ι := (Fin k × Fin n) × Bool
  let B := 1 + 2 * (t : ℝ) * u
  have hB : 0 < B := by dsimp [B]; positivity
  have hmeas : Measurable (fun Z : CMatrix k n =>
      ENNReal.ofReal (Real.exp (-u * driftEnergy (A + Z)))) :=
    (Real.continuous_exp.comp (((continuous_driftEnergy k n).comp
      (continuous_const.add continuous_id)).const_mul (-u))).measurable.ennreal_ofReal
  rw [matrixGaussian, lintegral_map hmeas measurable_complexCoordinates]
  let f (i : ι) (z : ℝ) := Real.exp (-u * (z + realCoordinate A i) ^ 2)
  have hf (i : ι) : Integrable (f i) (gaussianReal 0 t) := by
    apply Integrable.of_bound (C := 1) (by unfold f; fun_prop)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sq_nonneg _))
  have hrepr (z : ι → ℝ) : Real.exp (-u * driftEnergy (A + complexCoordinates z)) =
      ∏ i, f i (z i) := by
    rw [← sum_realCoordinate_sq, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    rintro ⟨⟨i, j⟩, e⟩ -
    cases e <;> simp [f, realCoordinate, complexCoordinates, add_comm]
  simp_rw [hrepr]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
      (Eventually.of_forall (fun z => Finset.prod_nonneg (fun i _ => Real.exp_nonneg _))),
    integral_fintype_prod_eq_prod]
  simp_rw [f, integral_gaussianReal_exp_neg_shift_sq t ht u _ hu]
  change ENNReal.ofReal (∏ i : ι, (√B)⁻¹ * Real.exp (-u * realCoordinate A i ^ 2 / B)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hcard : Fintype.card ι = (k * n) * 2 := by simp [ι]
  have hsum : (∑ i : ι, -u * realCoordinate A i ^ 2 / B) =
      -u * driftEnergy A / B := by rw [← Finset.sum_div, ← Finset.mul_sum, sum_realCoordinate_sq]
  rw [hcard, hsum, Nat.mul_comm (k * n) 2, pow_mul, inv_pow, Real.sq_sqrt hB.le,
    Real.rpow_neg hB.le, Real.rpow_natCast, inv_pow]

/-- A translated Gaussian column's squared norm has the squared-Bessel law
with starting squared norm equal to the deterministic shift's energy. -/
theorem matrixGaussian_map_driftEnergy_add {k : ℕ} (hkn : 1 ≤ k)
    (t : Time) (ht : 0 < t) (A : CMatrix k 1) :
    (matrixGaussian k 1 t).map (fun Z => driftEnergy (A + Z)) =
      besqTransition ((k - 1 : ℕ) : ℝ) t (driftEnergy A) := by
  let f := fun Z : CMatrix k 1 => driftEnergy (A + Z)
  let ν : ℝ := (k - 1 : ℕ)
  have hf : Measurable f := ((continuous_driftEnergy k 1).comp
    (continuous_const.add continuous_id)).measurable
  have hν : 0 ≤ ν := by positivity
  let _ : IsProbabilityMeasure ((matrixGaussian k 1 t).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ := isMarkovKernel_besqTransition hν t
  have hEn (B : CMatrix k 1) : 0 ≤ driftEnergy B :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hμ : ∀ᵐ y ∂(matrixGaussian k 1 t).map f, 0 ≤ y :=
    (ae_map_iff hf.aemeasurable measurableSet_Ici).mpr (Eventually.of_forall fun Z => hEn (A + Z))
  have hη : ∀ᵐ y ∂besqTransition ν t (driftEnergy A), 0 ≤ y := by
    rw [besqTransition_apply_of_nonneg hν (hEn A) t ht, densityOn]
    exact ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
      (fun y hy => le_of_lt hy)).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  change (matrixGaussian k 1 t).map f = besqTransition ν t _
  apply measure_eq_of_laplace_nonneg hμ hη
  intro u hu
  have hνk : -ν - 1 = -(k : ℝ) := by
    dsimp [ν]
    rw [Nat.cast_sub hkn]
    norm_num
  rw [lintegral_map (by fun_prop) hf, lintegral_matrixGaussian_exp_neg_driftEnergy_add _ t ht u hu,
    lintegral_besqTransition_laplace hν (hEn A) hu t ht, hνk, Nat.mul_one]
  simp only [neg_mul, mul_comm u (driftEnergy A)]

/-- For a single column the central Gram spectrum is precisely the scalar
squared-Bessel transition, at every nonnegative start. -/
theorem centralSpectralSemigroup_one_map_eval {k : ℕ} (hkn : 1 ≤ k)
    (t : Time) (ht : 0 < t) (x : ClosedChamber 1) :
    ((centralSpectralSemigroup hkn).kernel t x).map (fun y => y.val 0) =
      besqTransition ((k - 1 : ℕ) : ℝ) t (x.val 0) := by
  let e : ClosedChamber 1 → ℝ := fun y => y.val 0
  let A := gramSection hkn (spectralDiagonal x)
  have he : Measurable e := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hA : ascendingEigenvalues (gram A) = x := by
    dsimp only [A]
    rw [gram_gramSection, ascendingEigenvalues_spectralDiagonal]
  have hE (B : CMatrix k 1) : driftEnergy B = e (ascendingEigenvalues (gram B)) := by
    rw [driftEnergy_eq_sum_ascendingEigenvalues, Fin.sum_univ_one]
  have hMap : ((centralSpectralSemigroup hkn).kernel t x).map e =
      (matrixGaussian k 1 t).map (fun Z => driftEnergy (A + Z)) := by
    have hG : Measurable (fun Z : CMatrix k 1 => gram (A + Z)) :=
      measurable_gram.comp (measurable_const.add measurable_id)
    rw [← hA, centralSpectralSemigroup_kernel,
      Measure.map_map he (measurable_ascendingEigenvalues 1), centralGramKernel_apply,
      Measure.map_map (he.comp (measurable_ascendingEigenvalues 1)) hG]
    congr 1
    funext Z
    exact (hE _).symm
  change ((centralSpectralSemigroup hkn).kernel t x).map e = _
  rw [hMap, matrixGaussian_map_driftEnergy_add hkn t ht A, hE A, hA]

/-- The actual squared norm of a centered complex Brownian column has the
scalar BESQ Markov law, in the natural history of that squared norm. -/
theorem IsComplexMatrixBrownian.hasMarkovLaw_centralBesq_one {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {P : Measure Ω} {B : Time → Ω → CMatrix k 1}
    (h : IsComplexMatrixBrownian P B) (hkn : 1 ≤ k) :
    HasMarkovLaw P (fun t ω => driftEnergy (B t ω))
      (besqMarkovSemigroup ((k - 1 : ℕ) : ℝ) (by positivity)) := by
  let X (t : Time) (ω : Ω) := ascendingEigenvalues (gram (B t ω))
  let e : ClosedChamber 1 → ℝ := fun x => x.val 0
  let Q := centralSpectralSemigroup hkn
  let R := besqMarkovSemigroup ((k - 1 : ℕ) : ℝ) (by positivity)
  have he : Measurable e := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hQ : HasMarkovLaw P X Q := h.hasMarkovLaw_centralSpectrum hkn
  have hK (t : Time) (x : ClosedChamber 1) : (Q.kernel t x).map e = R.kernel t (e x) := by
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with ht | ht
    · subst t
      rw [Q.zero, R.zero, Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' he]
    · exact centralSpectralSemigroup_one_map_eval hkn t ht x
  have hE (A : CMatrix k 1) : driftEnergy A = e (ascendingEigenvalues (gram A)) := by
    rw [driftEnergy_eq_sum_ascendingEigenvalues, Fin.sum_univ_one]
  simp_rw [hE]
  change HasMarkovLaw P (fun t ω => e (X t ω)) R
  refine ⟨hQ.1, fun t => he.comp (hQ.2.1 t), ?_⟩
  intro s t A D hA hD
  have hsub : naturalPast (fun t ω => e (X t ω)) s ≤ naturalPast X s := by
    apply iSup_le
    intro u
    exact (MeasurableSpace.comap_le_comap_of_eq_comp e he rfl).trans <|
      le_iSup (fun v : Set.Iic s => MeasurableSpace.comap (X v) inferInstance) u
  have hp (y : ClosedChamber 1) : Q.kernel t y (e ⁻¹' D) = R.kernel t (e y) D := by
    rw [← Measure.map_apply he hD, hK]
  change P (A ∩ (e ∘ X (s + t)) ⁻¹' D) = _
  rw [Set.preimage_comp]
  simpa only [hp] using
    hQ.2.2 s t A (e ⁻¹' D) (hsub _ hA) (he hD)

end MatrixBMDrift
