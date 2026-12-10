module

public import MatrixBMDrift.WishartGaussianColumn
public import MatrixBMDrift.CentralSpectralTranslationWeylJacobian
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Matrix.Order

/-! Exact entry-Lebesgue normalization for the Gaussian off-diagonal column. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- Entry coordinates identify a complex column with `n` copies of the complex plane. -/
def columnEntryEquiv (n : ℕ) : (Fin n → ℂ) ≃ᵐ CMatrix n 1 where
  toFun v i _ := v i
  invFun b i := b i 0
  left_inv _ := rfl
  right_inv b := by ext i j; exact congrArg (b i) (Subsingleton.elim _ _)
  measurable_toFun := Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    measurable_pi_apply i
  measurable_invFun := Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp (measurable_pi_apply i)

/-- Independent planar Lebesgue measure on the entries of a complex column. -/
def complexColumnLebesgue (n : ℕ) : Measure (CMatrix n 1) :=
  (volume : Measure (Fin n → ℂ)).map (columnEntryEquiv n)

/-- The real Jacobian of a complex linear equivalence is the squared complex determinant. -/
theorem complexLinearEquiv_real_det {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (e.toLinearMap.restrictScalars ℝ).det = Complex.normSq e.toLinearMap.det := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- Change of variables for independent complex entry Lebesgue measure. -/
theorem complexLinearEquiv_map_volume {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (volume : Measure (Fin n → ℂ)).map e =
      ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) • volume := by
  have hd : (e.toLinearMap.restrictScalars ℝ).det ≠ 0 :=
    (e.restrictScalars ℝ).isUnit_det'.ne_zero
  have hp : 0 ≤ Complex.normSq e.toLinearMap.det := Complex.normSq_nonneg _
  change (volume : Measure (Fin n → ℂ)).map (e.toLinearMap.restrictScalars ℝ) = _
  simpa only [complexLinearEquiv_real_det, abs_of_nonneg (inv_nonneg.mpr hp)] using
    (Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℂ)) hd)

/-- The actual Brownian column has the independent standard complex Gaussian
entry law, scaled by the square root of time. Each real coordinate has variance `t`. -/
theorem matrixGaussian_column_entries_eq_scaled_stdGaussian (k : ℕ) (t : Time) :
    (matrixGaussian k 1 t).map (fun b i => b i 0) =
      (Measure.pi (fun _ : Fin k => stdGaussian ℂ)).map
        (fun v => Real.sqrt (t : ℝ) • v) := by
  let e := MeasurableEquiv.toLp 2 (Fin k → ℂ)
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable (by fun_prop),
    Measure.map_map e.measurable (by fun_prop)]
  change (matrixGaussian k 1 t).map (fun b => toLp 2 (fun i => b i 0)) = _
  rw [matrixGaussian_column_eq_scaled_stdGaussian,
    ← OV.MatrixModel.stdGaussian_complex_pi]
  rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  rfl

/-- The off-diagonal law is the linear image of the actual independent complex
Gaussian column, in the entry coordinates used by the Lebesgue reference. -/
theorem wishartOffDiagonalLaw_eq_map_scaled_complex_entries {k n : ℕ}
    (t : Time) (A : CMatrix k n) :
    wishartOffDiagonalLaw t A =
      ((Measure.pi (fun _ : Fin k => stdGaussian ℂ)).map
        (fun v => Real.sqrt (t : ℝ) • v)).map
          (fun v => columnEntryEquiv n (Aᴴ *ᵥ v)) := by
  have hf : Measurable (fun v : Fin k → ℂ => columnEntryEquiv n (Aᴴ *ᵥ v)) := by
    change Measurable ((columnEntryEquiv n) ∘ fun v => Aᴴ *ᵥ v)
    exact (columnEntryEquiv n).measurable.comp (by fun_prop)
  rw [← matrixGaussian_column_entries_eq_scaled_stdGaussian]
  rw [Measure.map_map hf (by fun_prop)]
  unfold wishartOffDiagonalLaw
  congr 1
  funext b
  ext i j
  simp only [Function.comp_apply, columnEntryEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg (fun z => star (A l i) * z)
    (congrArg (b l) (Subsingleton.elim _ _))

/-- Exact density of an invertible complex linear image of independent
standard complex Gaussians, with the determinant Jacobian included. -/
theorem complexLinearEquiv_map_stdGaussian_density {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map e =
      (volume : Measure (Fin n → ℂ)).withDensity (fun v =>
        ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) *
          OV.MatrixModel.isotropicVectorPDF (e.symm v)) := by
  let em := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : Measurable (@OV.MatrixModel.isotropicVectorPDF n) := by
    unfold OV.MatrixModel.isotropicVectorPDF
    fun_prop
  change (Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map em = _
  rw [OV.MatrixModel.isotropicVectorGaussian_density,
    OV.MatrixModel.map_withDensity_equiv _ em hm]
  have hv : (volume : Measure (Fin n → ℂ)).map em =
      ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) • volume :=
    complexLinearEquiv_map_volume e
  rw [hv, withDensity_smul_measure]
  exact (withDensity_smul _ (show Measurable (fun y =>
    OV.MatrixModel.isotropicVectorPDF (em.symm y)) from hm.comp em.symm.measurable)).symm

private theorem euclidean_complex_real_inner {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    inner ℝ u v = (inner ℂ u v).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  rfl

/-- A matrix image of an isotropic Gaussian has the characteristic function
specified by the norm of the adjoint image. -/
theorem charFun_stdGaussian_conjTranspose_mulVec {k n : ℕ}
    (A : CMatrix k n) (x : EuclideanSpace ℂ (Fin n)) :
    charFun ((stdGaussian (EuclideanSpace ℂ (Fin k))).map
      (fun v => toLp 2 (Aᴴ *ᵥ ofLp v))) x =
      charFun (stdGaussian (EuclideanSpace ℂ (Fin k)))
        (toLp 2 (A *ᵥ ofLp x)) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  congr 1
  funext v
  congr 2
  congr 1
  rw [euclidean_complex_real_inner, euclidean_complex_real_inner]
  congr 1
  change inner ℂ (Aᴴ.toEuclideanLin v) x = inner ℂ v (A.toEuclideanLin x)
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- Equality of Gram matrices gives equality of the squared adjoint norms,
even when the two ambient row dimensions differ. -/
theorem norm_sq_mulVec_eq_of_gram_eq {k l n : ℕ}
    {A : CMatrix k n} {B : CMatrix l n} (hAB : Aᴴ*A = Bᴴ*B)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖toLp 2 (A *ᵥ ofLp x)‖^2 = ‖toLp 2 (B *ᵥ ofLp x)‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (A.toEuclideanLin x) (A.toEuclideanLin x)).re =
    (inner ℂ (B.toEuclideanLin x) (B.toEuclideanLin x)).re
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (inner ℂ x (((Aᴴ).toEuclideanLin.comp A.toEuclideanLin) x)).re =
    (inner ℂ x (((Bᴴ).toEuclideanLin.comp B.toEuclideanLin) x)).re
  rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hAB]

/-- The complex Gaussian linear image depends only on its Gram covariance,
including changes in the ambient source dimension. -/
theorem complex_entries_conjTranspose_law_eq_of_gram_eq {k l n : ℕ}
    {A : CMatrix k n} {B : CMatrix l n} (hAB : Aᴴ*A = Bᴴ*B) :
    (Measure.pi (fun _ : Fin k => stdGaussian ℂ)).map (fun v => Aᴴ *ᵥ v) =
      (Measure.pi (fun _ : Fin l => stdGaussian ℂ)).map (fun v => Bᴴ *ᵥ v) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable (by fun_prop),
    Measure.map_map e.measurable (by fun_prop)]
  have hA : (fun v : Fin k → ℂ => e (Aᴴ *ᵥ v)) =
      (fun v : EuclideanSpace ℂ (Fin k) => toLp 2 (Aᴴ *ᵥ ofLp v)) ∘ toLp 2 := rfl
  have hB : (fun v : Fin l → ℂ => e (Bᴴ *ᵥ v)) =
      (fun v : EuclideanSpace ℂ (Fin l) => toLp 2 (Bᴴ *ᵥ ofLp v)) ∘ toLp 2 := rfl
  change (Measure.pi (fun _ : Fin k => stdGaussian ℂ)).map (fun v => e (Aᴴ *ᵥ v)) =
    (Measure.pi (fun _ : Fin l => stdGaussian ℂ)).map (fun v => e (Bᴴ *ᵥ v))
  rw [hA, hB, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
    ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
    OV.MatrixModel.stdGaussian_complex_pi, OV.MatrixModel.stdGaussian_complex_pi]
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_stdGaussian_conjTranspose_mulVec, charFun_stdGaussian_conjTranspose_mulVec,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, norm_sq_mulVec_eq_of_gram_eq hAB]

/-- The ambient row count can change without changing the off-diagonal law
when the two preceding matrices have the same Gram matrix. -/
theorem wishartOffDiagonalLaw_eq_of_gram_eq_rows {k l n : ℕ}
    (t : Time) {A : CMatrix k n} {B : CMatrix l n} (hAB : Aᴴ*A = Bᴴ*B) :
    wishartOffDiagonalLaw t A = wishartOffDiagonalLaw t B := by
  rw [wishartOffDiagonalLaw_eq_map_scaled_complex_entries,
    wishartOffDiagonalLaw_eq_map_scaled_complex_entries,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hA : (fun v : Fin k → ℂ => columnEntryEquiv n (Aᴴ *ᵥ (Real.sqrt (t : ℝ) • v))) =
      (fun v => columnEntryEquiv n (Real.sqrt (t : ℝ) • v)) ∘ (fun v => Aᴴ *ᵥ v) := by
    funext v
    simp only [Function.comp_apply, Matrix.mulVec_smul]
  have hB : (fun v : Fin l → ℂ => columnEntryEquiv n (Bᴴ *ᵥ (Real.sqrt (t : ℝ) • v))) =
      (fun v => columnEntryEquiv n (Real.sqrt (t : ℝ) • v)) ∘ (fun v => Bᴴ *ᵥ v) := by
    funext v
    simp only [Function.comp_apply, Matrix.mulVec_smul]
  change (Measure.pi (fun _ : Fin k => stdGaussian ℂ)).map
    (fun v => columnEntryEquiv n (Aᴴ *ᵥ (Real.sqrt (t : ℝ) • v))) =
    (Measure.pi (fun _ : Fin l => stdGaussian ℂ)).map
      (fun v => columnEntryEquiv n (Bᴴ *ᵥ (Real.sqrt (t : ℝ) • v)))
  rw [hA, hB, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    complex_entries_conjTranspose_law_eq_of_gram_eq hAB]

/-- Isotropic complex Gaussian density with variance `t` in each real coordinate. -/
def complexEntriesGaussianPDF {n : ℕ} (t : Time) (v : Fin n → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi * (t : ℝ))⁻¹)^n *
    Real.exp (-(∑ i, ‖v i‖^2) / (2 * (t : ℝ))))

/-- Exact density of the Brownian complex entry vector. -/
theorem scaled_complex_entries_density (n : ℕ) {t : Time} (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map
      (fun v => Real.sqrt (t : ℝ) • v) =
        (volume : Measure (Fin n → ℂ)).withDensity (complexEntriesGaussianPDF t) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let c := Real.sqrt (t : ℝ)
  have hc : 0 < c := Real.sqrt_pos.mpr ht'
  let e := LinearEquiv.smulOfNeZero ℂ (Fin n → ℂ) (c : ℂ)
    (Complex.ofReal_ne_zero.mpr hc.ne')
  have he (v : Fin n → ℂ) : e v = c • v := by
    ext i
    simp [e, Complex.real_smul]
  have hei (v : Fin n → ℂ) : e.symm v = c⁻¹ • v := by
    apply e.injective
    rw [e.apply_symm_apply, he, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hed : Complex.normSq e.toLinearMap.det = (t : ℝ)^n := by
    change Complex.normSq (LinearMap.det ((c : ℂ) •
      (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow]
    simp [Complex.normSq_ofReal, c]
  have hm : (fun v : Fin n → ℂ => Real.sqrt (t : ℝ) • v) = e := by
    funext v
    exact (he v).symm
  rw [hm, complexLinearEquiv_map_stdGaussian_density]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) *
    OV.MatrixModel.isotropicVectorPDF (e.symm v) = complexEntriesGaussianPDF t v
  rw [hed, hei, OV.MatrixModel.isotropicVectorPDF, complexEntriesGaussianPDF,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs : (∑ i : Fin n, ‖(c⁻¹ • v) i‖^2) = (t : ℝ)⁻¹ * ∑ i, ‖v i‖^2 := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hc, mul_pow, inv_pow, c, Real.sq_sqrt t.coe_nonneg,
      ← Finset.mul_sum]
  rw [hs]
  have hcoeff : ((t : ℝ)^n)⁻¹ * ((2 * Real.pi)⁻¹)^n =
      ((2 * Real.pi * (t : ℝ))⁻¹)^n := by
    simp only [_root_.mul_inv_rev, mul_pow, inv_pow]
  have hexp : -((t : ℝ)⁻¹ * ∑ i, ‖v i‖^2) / 2 =
      -(∑ i, ‖v i‖^2) / (2 * (t : ℝ)) := by ring
  rw [hexp, ← mul_assoc, hcoeff]

/-- The entry reference is the product of the planar Lebesgue measures. -/
theorem complexColumnLebesgue_eq_entry_product (n : ℕ) :
    complexColumnLebesgue n =
      (volume : Measure (Fin n → Fin 1 → ℂ)).map
        (Matrix.ofMeasurableEquiv (Fin n) (Fin 1) ℂ) := by
  unfold complexColumnLebesgue
  apply (Matrix.ofMeasurableEquiv (Fin n) (Fin 1) ℂ).symm.measurableEmbedding.map_injective
  rw [Measure.map_map (by fun_prop) (columnEntryEquiv n).measurable,
    (Matrix.ofMeasurableEquiv (Fin n) (Fin 1) ℂ).map_symm_map]
  change (Measure.pi (fun _ : Fin n => (volume : Measure ℂ))).map
    (fun v i => (MeasurableEquiv.funUnique (Fin 1) ℂ).symm (v i)) = _
  have hv := ((volume_preserving_funUnique (Fin 1) ℂ).symm
    (MeasurableEquiv.funUnique (Fin 1) ℂ)).map_eq
  have : SigmaFinite ((volume : Measure ℂ).map
      (MeasurableEquiv.funUnique (Fin 1) ℂ).symm) := by rw [hv]; infer_instance
  rw [Measure.pi_map_pi (fun _ =>
    (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurable.aemeasurable)]
  simp_rw [hv]
  rfl

/-- A complex linear change of coordinates in the nonzero-time isotropic density. -/
theorem complexLinearEquiv_map_scaled_stdGaussian_density {n : ℕ}
    {t : Time} (ht : 0 < t) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    ((Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map
      (fun v => Real.sqrt (t : ℝ) • v)).map e =
      (volume : Measure (Fin n → ℂ)).withDensity (fun v =>
        ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) *
          complexEntriesGaussianPDF t (e.symm v)) := by
  let em := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : Measurable (@complexEntriesGaussianPDF n t) := by
    unfold complexEntriesGaussianPDF
    fun_prop
  change ((Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map
    (fun v => Real.sqrt (t : ℝ) • v)).map em = _
  rw [scaled_complex_entries_density n ht,
    OV.MatrixModel.map_withDensity_equiv _ em hm]
  have hv : (volume : Measure (Fin n → ℂ)).map em =
      ENNReal.ofReal ((Complex.normSq e.toLinearMap.det)⁻¹) • volume :=
    complexLinearEquiv_map_volume e
  rw [hv, withDensity_smul_measure]
  exact (withDensity_smul _ (show Measurable (fun y =>
    complexEntriesGaussianPDF t (em.symm y)) from hm.comp em.symm.measurable)).symm

/-- The inverse norm form of the exact density for any nonsingular square
complex matrix acting on the Brownian entry vector. -/
theorem complexMatrix_map_scaled_stdGaussian_density {n : ℕ}
    {t : Time} (ht : 0 < t) (C : CMatrix n n) (hC : C.det ≠ 0) :
    ((Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map
      (fun v => Real.sqrt (t : ℝ) • v)).map (fun v => C *ᵥ v) =
      (volume : Measure (Fin n → ℂ)).withDensity (fun v =>
        ENNReal.ofReal ((Complex.normSq C.det)⁻¹) *
          complexEntriesGaussianPDF t (C⁻¹ *ᵥ v)) := by
  let e := C.toLinearEquiv (Pi.basisFun ℂ (Fin n)) (isUnit_iff_ne_zero.mpr hC)
  have he : (e : (Fin n → ℂ) → (Fin n → ℂ)) = (fun v => C *ᵥ v) := by
    funext v
    change Matrix.toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) C v = _
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  have hei (v : Fin n → ℂ) : e.symm v = C⁻¹ *ᵥ v := by
    rfl
  have hed : e.toLinearMap.det = C.det := by
    change LinearMap.det (Matrix.toLin (Pi.basisFun ℂ (Fin n))
      (Pi.basisFun ℂ (Fin n)) C) = C.det
    rw [LinearMap.det_toLin]
  rw [← he, complexLinearEquiv_map_scaled_stdGaussian_density ht]
  simp only [hed, hei]

/-- The nonsingular Wishart off-diagonal density in determinant-trace form. -/
def wishartOffDiagonalPDF {n : ℕ} (t : Time) (X : CMatrix n n)
    (b : CMatrix n 1) : ℝ≥0∞ :=
  ENNReal.ofReal ((((2 * Real.pi * (t : ℝ))⁻¹)^n / X.det.re) *
    Real.exp (-((bᴴ * X⁻¹ * b).trace).re / (2 * (t : ℝ))))

/-- The covariance determinant is the squared complex determinant of a
square column transformation. -/
theorem gram_det_re_eq_normSq_det_conjTranspose {n : ℕ} (A : CMatrix n n) :
    (Aᴴ*A).det.re = Complex.normSq Aᴴ.det := by
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.normSq_conj]
  rw [← Complex.normSq_eq_conj_mul_self]
  rfl

/-- The inverse Euclidean norm is exactly the inverse-Gram trace form. -/
theorem inverse_conjTranspose_norm_sq_eq_trace {n : ℕ} (A : CMatrix n n)
    (v : Fin n → ℂ) :
    (∑ i, ‖((Aᴴ)⁻¹ *ᵥ v) i‖^2) =
      (((columnEntryEquiv n v)ᴴ * (Aᴴ*A)⁻¹ * columnEntryEquiv n v).trace).re := by
  have he : (∑ i, ‖((Aᴴ)⁻¹ *ᵥ v) i‖^2) =
      driftEnergy ((Aᴴ)⁻¹ * columnEntryEquiv n v) := by
    simp only [driftEnergy, Fin.sum_univ_one, Complex.normSq_eq_norm_sq,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  rw [he, driftEnergy_matrix_mul_eq_gram_quadratic]
  simp only [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_inv_rev]

/-- Exact off-diagonal density for a nonsingular square preceding matrix. -/
theorem wishartOffDiagonalLaw_density_square {n : ℕ} {t : Time} (ht : 0 < t)
    (A : CMatrix n n) (hA : A.det ≠ 0) :
    wishartOffDiagonalLaw t A =
      (complexColumnLebesgue n).withDensity (wishartOffDiagonalPDF t (Aᴴ*A)) := by
  have hAH : Aᴴ.det ≠ 0 := by simpa only [Matrix.det_conjTranspose, star_ne_zero] using hA
  rw [wishartOffDiagonalLaw_eq_map_scaled_complex_entries]
  change ((Measure.pi (fun _ : Fin n => stdGaussian ℂ)).map
    (fun v => Real.sqrt (t : ℝ) • v)).map ((columnEntryEquiv n) ∘ (fun v => Aᴴ *ᵥ v)) = _
  rw [← Measure.map_map (columnEntryEquiv n).measurable (by fun_prop),
    complexMatrix_map_scaled_stdGaussian_density ht _ hAH]
  have hm : Measurable (fun v : Fin n → ℂ =>
      ENNReal.ofReal ((Complex.normSq Aᴴ.det)⁻¹) *
        complexEntriesGaussianPDF t ((Aᴴ)⁻¹ *ᵥ v)) := by
    unfold complexEntriesGaussianPDF
    fun_prop
  rw [OV.MatrixModel.map_withDensity_equiv _ (columnEntryEquiv n) hm]
  change (complexColumnLebesgue n).withDensity _ = _
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro b
  let v := (columnEntryEquiv n).symm b
  have hv : columnEntryEquiv n v = b := (columnEntryEquiv n).apply_symm_apply b
  change ENNReal.ofReal ((Complex.normSq Aᴴ.det)⁻¹) *
      complexEntriesGaussianPDF t ((Aᴴ)⁻¹ *ᵥ v) = _
  rw [complexEntriesGaussianPDF, ← ENNReal.ofReal_mul
    (inv_nonneg.mpr (Complex.normSq_nonneg _)),
    inverse_conjTranspose_norm_sq_eq_trace, hv, wishartOffDiagonalPDF,
    gram_det_re_eq_normSq_det_conjTranspose]
  congr 1
  ring

open scoped MatrixOrder ComplexOrder in
/-- Every nonsingular rectangular Gram matrix has a nonsingular square
Gram factor, without a positive-dimension restriction. -/
theorem exists_nonsingular_square_gram_factor {k n : ℕ} (A : CMatrix k n)
    (hA : (Aᴴ*A).det ≠ 0) :
    ∃ B : CMatrix n n, B.det ≠ 0 ∧ Bᴴ*B = Aᴴ*A := by
  let X := Aᴴ*A
  have hX : X.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let B := CFC.sqrt X
  have hBherm : Bᴴ = B := (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq
  have hBgram : Bᴴ*B = X := by
    rw [hBherm]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  refine ⟨B, ?_, hBgram⟩
  intro hd
  apply hA
  change X.det = 0
  rw [← hBgram, Matrix.det_mul, Matrix.det_conjTranspose, hd, mul_zero]

/-- Exact off-diagonal Gaussian density for any preceding rectangular matrix
with nonsingular Gram matrix. Each real Brownian coordinate has variance `t`. -/
theorem wishartOffDiagonalLaw_density {k n : ℕ} {t : Time} (ht : 0 < t)
    (A : CMatrix k n) (hA : (Aᴴ*A).det ≠ 0) :
    wishartOffDiagonalLaw t A =
      (complexColumnLebesgue n).withDensity (wishartOffDiagonalPDF t (Aᴴ*A)) := by
  obtain ⟨B, hB, hBA⟩ := exists_nonsingular_square_gram_factor A hA
  rw [wishartOffDiagonalLaw_eq_of_gram_eq_rows t hBA.symm,
    wishartOffDiagonalLaw_density_square ht B hB, hBA]

/-- Invertible-Gram version of the exact off-diagonal density. -/
theorem wishartOffDiagonalLaw_density_of_invertible {k n : ℕ} {t : Time}
    (ht : 0 < t) (A : CMatrix k n) [Invertible (Aᴴ*A)] :
    wishartOffDiagonalLaw t A =
      (complexColumnLebesgue n).withDensity (wishartOffDiagonalPDF t (Aᴴ*A)) :=
  wishartOffDiagonalLaw_density ht A (Matrix.isUnit_det_of_invertible _).ne_zero

open scoped ComplexOrder in
/-- Full-column-rank version of the exact off-diagonal density. -/
theorem wishartOffDiagonalLaw_density_of_injective {k n : ℕ} {t : Time}
    (ht : 0 < t) (A : CMatrix k n) (hA : Function.Injective A.mulVec) :
    wishartOffDiagonalLaw t A =
      (complexColumnLebesgue n).withDensity (wishartOffDiagonalPDF t (Aᴴ*A)) := by
  apply wishartOffDiagonalLaw_density ht A
  exact (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mp
    (Matrix.PosDef.conjTranspose_mul_self A hA)

end MatrixBMDrift
