module

public import MatrixBMDrift.SpectralPathTilt
public import MatrixBMDrift.SpectralOrbitSemigroup
public import MatrixBMDrift.BesselEntranceNormalization

/-!
# From the origin central spectral law to arbitrary starts

The fixed-time Gaussian change of measure is averaged over the two actual
unitary Haar probabilities. This step is independent of an evaluation of
those orbital integrals and of the origin Wishart density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal Matrix NNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- Exact fixed-time matrix Gaussian translation, with the real and imaginary
coordinates each having variance `t`. -/
theorem matrixGaussian_drift_withDensity {k n : ℕ} (M : CMatrix k n) (t : Time) :
    (matrixGaussian k n t).withDensity (fun Z => ENNReal.ofReal
      (Real.exp (((Mᴴ * Z).trace).re - driftEnergy M * (t : ℝ) / 2))) =
      (matrixGaussian k n t).map (fun Z => Z + (t : ℝ) • M) := by
  let ι := (Fin k × Fin n) × Bool
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ => gaussianReal 0 t)
  let c := realCoordinate M
  let w : CMatrix k n → ℝ≥0∞ := fun Z => ENNReal.ofReal
    (Real.exp (((Mᴴ * Z).trace).re - driftEnergy M * (t : ℝ) / 2))
  have hw : Measurable w := by
    have hm : Continuous (fun Z : CMatrix k n => Mᴴ * Z) :=
      continuous_const.matrix_mul continuous_id
    exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((Complex.continuous_re.comp hm.matrix_trace).sub continuous_const))).measurable
  have h := map_gaussian_coordinate_drift_of_hasLaw
    (fun _ : ι => t) c id measurable_id
    (show HasLaw id μ μ from ⟨measurable_id.aemeasurable, Measure.map_id⟩)
    (@complexCoordinates k n) measurable_complexCoordinates
  have he (x : ι → ℝ) :
      ENNReal.ofReal (∏ i, Real.exp (c i * x i - c i ^ 2 * t / 2)) =
        w (complexCoordinates x) := by
    rw [finite_gaussian_coordinate_drift_product]
    simp only [w, c, ← sum_realCoordinate_mul, ← sum_realCoordinate_sq,
      realCoordinate_complexCoordinates, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_mul]
  simp only [id_eq] at h
  have hf : (fun x : ι → ℝ => ENNReal.ofReal
      (∏ i, Real.exp (c i * x i - c i ^ 2 * t / 2))) =
        fun x => w (complexCoordinates x) := funext he
  rw [hf] at h
  rw [map_withDensity_comp μ _ measurable_complexCoordinates w hw] at h
  have hs (x : ι → ℝ) :
      complexCoordinates (fun i => c i * (t : ℝ) + x i) =
        complexCoordinates x + (t : ℝ) • M := by
    ext i j; apply Complex.ext <;>
      simp [complexCoordinates, c, realCoordinate, mul_comm, add_comm]
  rw [show (fun x : ι → ℝ => complexCoordinates (fun i => c i * (t : ℝ) + x i)) =
    (fun x => complexCoordinates x + (t : ℝ) • M) from funext hs] at h
  have hshift : Measurable (fun Z : CMatrix k n => Z + (t : ℝ) • M) :=
    measurable_id.add_const _
  change (μ.map complexCoordinates).withDensity w =
    μ.map ((fun Z => Z + (t : ℝ) • M) ∘ complexCoordinates) at h
  rw [← Measure.map_map hshift measurable_complexCoordinates] at h
  exact h

/-- An arbitrary deterministic matrix translate is the Gaussian likelihood
whose drift parameter is the starting matrix divided by elapsed time. -/
theorem matrixGaussian_translate_withDensity {k n : ℕ} (A : CMatrix k n)
    (t : Time) (ht : 0 < t) :
    (matrixGaussian k n t).map (fun Z => A + Z) =
      (matrixGaussian k n t).withDensity (fun Z => ENNReal.ofReal
        (Real.exp (((((t : ℝ)⁻¹ • A)ᴴ * Z).trace).re -
          driftEnergy ((t : ℝ)⁻¹ • A) * (t : ℝ) / 2))) := by
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  rw [matrixGaussian_drift_withDensity, smul_smul, mul_inv_cancel₀ ht', one_smul]
  congr 1
  funext Z
  exact add_comm A Z

attribute [local irreducible] gramOrbitWeight spectralOrbitWeight ascendingEigenvalues
  spectralConjugate gram

/-- Left Haar averaging of the finite Gaussian likelihood. -/
theorem matrixGaussian_map_gram_drift {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (t : Time) :
    (matrixGaussian k n t).map (fun Z => gram (Z + (t : ℝ) • M)) =
      ((matrixGaussian k n t).map gram).withDensity (fun X => ENNReal.ofReal
        (Real.exp (-driftEnergy M * (t : ℝ) / 2) * gramOrbitWeight hkn M X)) := by
  let μ := matrixGaussian k n t
  let c := Real.exp (-driftEnergy M * (t : ℝ) / 2)
  let L : CMatrix k n → ℝ≥0∞ := fun Z => ENNReal.ofReal
    (Real.exp (((Mᴴ * Z).trace).re - driftEnergy M * (t : ℝ) / 2))
  let K : PSDMatrix n → ℝ≥0∞ := fun X => ENNReal.ofReal (c * gramOrbitWeight hkn M X)
  let A (U : Matrix.unitaryGroup (Fin k) ℂ) (Z : CMatrix k n) := U.val * Z
  have hA (U : Matrix.unitaryGroup (Fin k) ℂ) : Measurable (A U) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hL : Measurable L := by
    have hm : Continuous (fun Z : CMatrix k n => Mᴴ * Z) :=
      continuous_const.matrix_mul continuous_id
    exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((Complex.continuous_re.comp hm.matrix_trace).sub continuous_const))).measurable
  have hK : Measurable K := ((measurable_gramOrbitWeight hkn M).const_mul c).ennreal_ofReal
  have hμ (U : Matrix.unitaryGroup (Fin k) ℂ) : μ.map (A U) = μ := by
    simpa only [A, Matrix.UnitaryGroup.one_val, Matrix.mul_one] using
      matrixGaussian_map_unitary t U (1 : Matrix.unitaryGroup (Fin n) ℂ)
  have hGA (U : Matrix.unitaryGroup (Fin k) ℂ) (Z : CMatrix k n) :
      gram (A U Z) = gram Z := gram_mul_unitary U Z
  have hj : Measurable (Function.uncurry (fun U Z => L (A U Z))) :=
    hL.comp (continuous_fst.subtype_val.matrix_mul continuous_snd).measurable
  have havg (Z : CMatrix k n) : (∫⁻ U, L (A U Z) ∂unitaryHaar k) = K (gram Z) := by
    have he (U : Matrix.unitaryGroup (Fin k) ℂ) : L (A U Z) =
        ENNReal.ofReal c * ENNReal.ofReal (unitaryOrbitExponential M Z U) := by
      dsimp only [L, A, c, unitaryOrbitExponential]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_unitaryOrbitWeight, ← gramOrbitWeight_gram hkn M Z,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hfixed (U : Matrix.unitaryGroup (Fin k) ℂ) :
      (μ.withDensity (fun Z => L (A U Z))).map gram = (μ.withDensity L).map gram :=
    map_withDensity_eq_of_invariant μ (A U) gram L (hA U) measurable_gram hL (hμ U) (hGA U)
  have hav := map_withDensity_average μ (unitaryHaar k) gram measurable_gram
    (fun U Z => L (A U Z)) hj ((μ.withDensity L).map gram) hfixed
  simp_rw [havg] at hav
  rw [map_withDensity_comp μ gram measurable_gram K hK] at hav
  have hd := congrArg (fun ν : Measure (CMatrix k n) => ν.map gram)
    (matrixGaussian_drift_withDensity M t)
  have hshift : Measurable (fun Z : CMatrix k n => Z + (t : ℝ) • M) :=
    measurable_id.add_const _
  rw [Measure.map_map measurable_gram hshift] at hd
  exact hd.symm.trans hav.symm

/-- The origin Gram Gaussian law is invariant under right-unitary conjugation. -/
theorem matrixGaussian_map_gram_conjugate {k n : ℕ} (t : Time)
    (V : Matrix.unitaryGroup (Fin n) ℂ) :
    ((matrixGaussian k n t).map gram).map (spectralConjugate V) =
      (matrixGaussian k n t).map gram := by
  have hrot : Measurable (fun Z : CMatrix k n => Z * (V.val)ᴴ) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [Measure.map_map (measurable_spectralConjugate_fixed V) measurable_gram]
  dsimp only [Function.comp_def]
  simp_rw [← gram_mul_unitary_adjoint]
  change (matrixGaussian k n t).map (gram ∘ fun Z => Z * (V.val)ᴴ) = _
  rw [← Measure.map_map measurable_gram hrot]
  have hμ := matrixGaussian_map_unitary t (1 : Matrix.unitaryGroup (Fin k) ℂ) V⁻¹
  simp only [Matrix.UnitaryGroup.one_val, Matrix.one_mul,
    Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose] at hμ
  rw [hμ]

/-- Right Haar averaging completes the finite-time spectral likelihood. -/
theorem matrixGaussian_map_spectrum_drift {k n : ℕ} (hkn : n ≤ k)
    (M : CMatrix k n) (t : Time) :
    (matrixGaussian k n t).map (fun Z => ascendingEigenvalues (gram (Z + (t : ℝ) • M))) =
      ((matrixGaussian k n t).map (fun Z => ascendingEigenvalues (gram Z))).withDensity
        (fun y => ENNReal.ofReal
          (Real.exp (-driftEnergy M * (t : ℝ) / 2) * spectralOrbitWeight hkn M y)) := by
  let μ := (matrixGaussian k n t).map gram
  let c := Real.exp (-driftEnergy M * (t : ℝ) / 2)
  have hc : 0 ≤ c := Real.exp_nonneg _
  let L : PSDMatrix n → ℝ≥0∞ := fun X => ENNReal.ofReal (c * gramOrbitWeight hkn M X)
  let K : ClosedChamber n → ℝ≥0∞ := fun y => ENNReal.ofReal (c * spectralOrbitWeight hkn M y)
  have hL : Measurable L := ((measurable_gramOrbitWeight hkn M).const_mul c).ennreal_ofReal
  have hK : Measurable K := ((measurable_spectralOrbitWeight hkn M).const_mul c).ennreal_ofReal
  have hj : Measurable (Function.uncurry (fun V X => L (spectralConjugate V X))) :=
    hL.comp (continuous_spectralConjugate n).measurable
  have havg (X : PSDMatrix n) :
      (∫⁻ V, L (spectralConjugate V X) ∂unitaryHaar n) = K (ascendingEigenvalues X) := by
    dsimp only [L, K]
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_spectralOrbitWeight_ascendingEigenvalues hkn M X]
  have hfixed (V : Matrix.unitaryGroup (Fin n) ℂ) :
      (μ.withDensity (fun X => L (spectralConjugate V X))).map ascendingEigenvalues =
        (μ.withDensity L).map ascendingEigenvalues :=
    map_withDensity_eq_of_invariant μ (spectralConjugate V) ascendingEigenvalues L
      (measurable_spectralConjugate_fixed V) (measurable_ascendingEigenvalues n) hL
      (matrixGaussian_map_gram_conjugate t V) (ascendingEigenvalues_spectralConjugate V)
  have hav := map_withDensity_average μ (unitaryHaar n) ascendingEigenvalues
    (measurable_ascendingEigenvalues n) (fun V X => L (spectralConjugate V X)) hj
    ((μ.withDensity L).map ascendingEigenvalues) hfixed
  simp_rw [havg] at hav
  rw [map_withDensity_comp μ ascendingEigenvalues (measurable_ascendingEigenvalues n) K hK] at hav
  have hd := congrArg (fun ν : Measure (PSDMatrix n) => ν.map ascendingEigenvalues)
    (matrixGaussian_map_gram_drift hkn M t)
  have hshift : Measurable (fun Z : CMatrix k n => gram (Z + (t : ℝ) • M)) :=
    measurable_gram.comp (measurable_id.add_const _)
  rw [Measure.map_map (measurable_ascendingEigenvalues n) hshift] at hd
  dsimp only [μ] at hav
  rw [Measure.map_map (measurable_ascendingEigenvalues n) measurable_gram] at hav
  exact hd.trans hav.symm

/-- Gaussian translation and both Haar averages identify the actual central
spectral kernel at every closed starting spectrum, including repeated starts.
The only time restriction is strict positivity. -/
theorem centralSpectralSemigroup_kernel_withDensity_origin {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n) :
    let A := gramSection hkn (spectralDiagonal x)
    (centralSpectralSemigroup hkn).kernel t x =
      ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))).withDensity
        (fun y => ENNReal.ofReal
          (Real.exp (-driftEnergy ((t : ℝ)⁻¹ • A) * (t : ℝ) / 2) *
            spectralOrbitWeight hkn ((t : ℝ)⁻¹ • A) y)) := by
  let A := gramSection hkn (spectralDiagonal x)
  have hA : gram A = spectralDiagonal x := gram_gramSection hkn _
  have hx : ascendingEigenvalues (gram A) = x := by
    rw [hA, ascendingEigenvalues_spectralDiagonal]
  have hz : gram (0 : CMatrix k n) =
      (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n) := by
    apply Subtype.ext
    simp [gram]
  change (centralSpectralSemigroup hkn).kernel t x = _
  conv_lhs => rw [← hx]
  rw [centralSpectralSemigroup_kernel, centralGramKernel_apply,
    ← hz, centralSpectralSemigroup_kernel, centralGramKernel_apply]
  have htrans (B : CMatrix k n) : Measurable (fun Z : CMatrix k n => gram (B + Z)) :=
    measurable_gram.comp (measurable_const.add measurable_id)
  rw [Measure.map_map (measurable_ascendingEigenvalues n)
    (htrans A),
    Measure.map_map (measurable_ascendingEigenvalues n)
      (htrans 0)]
  simp only [zero_add]
  have h := matrixGaussian_map_spectrum_drift hkn ((t : ℝ)⁻¹ • A) t
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  rw [smul_smul, mul_inv_cancel₀ ht', one_smul] at h
  simpa only [Function.comp_def, add_comm A] using h

/-- The real Frobenius energy has quadratic real-scalar scaling. -/
theorem driftEnergy_real_smul {k n : ℕ} (r : ℝ) (A : CMatrix k n) :
    driftEnergy (r • A) = r ^ 2 * driftEnergy A := by
  unfold driftEnergy
  simp only [Matrix.smul_apply, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exponent in the arbitrary-start likelihood is exactly the trace of
the starting spectrum divided by `2t`. -/
theorem centralSpectralSemigroup_kernel_withDensity_origin_trace {k n : ℕ}
    (hkn : n ≤ k) (t : Time) (ht : 0 < t) (x : ClosedChamber n) :
    (centralSpectralSemigroup hkn).kernel t x =
      ((centralSpectralSemigroup hkn).kernel t
        (ascendingEigenvalues (⟨0, Matrix.PosSemidef.zero⟩ : PSDMatrix n))).withDensity
        (fun y => ENNReal.ofReal
          (Real.exp (-(∑ i, x.val i) / (2 * (t : ℝ))) *
            spectralOrbitWeight hkn ((t : ℝ)⁻¹ • gramSection hkn (spectralDiagonal x)) y)) := by
  rw [centralSpectralSemigroup_kernel_withDensity_origin hkn t ht x]
  congr 1
  funext y
  rw [driftEnergy_real_smul, driftEnergy_eq_sum_ascendingEigenvalues,
    gram_gramSection, ascendingEigenvalues_spectralDiagonal]
  congr 3
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
  field_simp

end
end MatrixBMDrift
