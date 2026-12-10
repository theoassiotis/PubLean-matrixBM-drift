module

public import MatrixBMDrift.CentralSpectralTranslationSchur

/-!
# The Gaussian off-diagonal block in a Wishart column update

These are fixed-column conditional laws, for the actual complex Gaussian
column used by the central matrix kernel. They identify the full exponential
quadratic form and show that the off-diagonal law depends only on the old
Gram matrix. The nonsingular Gaussian density change of variables remains
a separate analytic step.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift
noncomputable section

/-- The Gaussian off-diagonal block `b=A*v` at a fixed preceding matrix `A`. -/
def wishartOffDiagonalLaw {k n : ℕ} (t : Time) (A : CMatrix k n) : Measure (CMatrix n 1) :=
  (matrixGaussian k 1 t).map (fun v => Aᴴ*v)

private def complexCoordinateLinearMap (k n : ℕ) :
    (((Fin k × Fin n) × Bool) → ℝ) →ₗ[ℝ] CMatrix k n where
  toFun := complexCoordinates
  map_add' := complexCoordinates_add
  map_smul' c x := by
    ext i j
    apply Complex.ext
    · simp only [complexCoordinates, Matrix.of_apply, Matrix.smul_apply,
        Complex.smul_re, Pi.smul_apply, RingHom.id_apply]
    · simp only [complexCoordinates, Matrix.of_apply, Matrix.smul_apply,
        Complex.smul_im, Pi.smul_apply, RingHom.id_apply]

/-- The actual centered matrix-Gaussian law is jointly Gaussian as a finite
real vector, including the degenerate law at zero time. -/
theorem matrixGaussian_isGaussian (k n : ℕ) (t : Time) :
    IsGaussian (matrixGaussian k n t) := by
  let ι := (Fin k × Fin n) × Bool
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ => gaussianReal 0 t)
  have hi : iIndepFun (fun i (x : ι → ℝ) => x i) μ :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hg (i : ι) : HasGaussianLaw (fun x : ι → ℝ => x i) μ :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 t) i).hasLaw.hasGaussianLaw
  have hG : HasGaussianLaw (id : (ι → ℝ) → ι → ℝ) μ :=
    iIndepFun.hasGaussianLaw hg hi
  have h := hG.map_of_measurable (complexCoordinateLinearMap k n).toContinuousLinearMap
    measurable_complexCoordinates
  exact h.isGaussian_map

/-- At every fixed preceding column matrix `A`, the actual off-diagonal
block is a joint complex Gaussian (regarded as its finite real vector). -/
theorem wishartOffDiagonalLaw_isGaussian {k n : ℕ} (t : Time) (A : CMatrix k n) :
    IsGaussian (wishartOffDiagonalLaw t A) := by
  let L : CMatrix k 1 →ₗ[ℝ] CMatrix n 1 :=
    { toFun := fun v => Aᴴ*v
      map_add' := fun v w => Matrix.mul_add _ _ _
      map_smul' := fun c v => by simp only [Matrix.mul_smul, RingHom.id_apply] }
  let _ := matrixGaussian_isGaussian k 1 t
  have hG : HasGaussianLaw (id : CMatrix k 1 → CMatrix k 1) (matrixGaussian k 1 t) :=
    IsGaussian.hasGaussianLaw_id
  exact (hG.map_of_measurable L.toContinuousLinearMap
    (continuous_const.matrix_mul continuous_id).measurable).isGaussian_map

theorem driftEnergy_matrix_mul_eq_gram_quadratic {k n : ℕ}
    (A : CMatrix k n) (Z : CMatrix n 1) :
    driftEnergy (A*Z) = ((Zᴴ * (Aᴴ*A) * Z).trace).re := by
  rw [← Complex.ofReal_re (driftEnergy (A*Z)), ofReal_driftEnergy]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The exact Gaussian exponential moment of the new off-diagonal block.
Its real quadratic form is `t Re tr(Z* X Z)/2`, with `X=A*A`; equivalently
the complex covariance is `2t X` in the paper's coordinate convention. -/
theorem lintegral_wishartOffDiagonalLaw_exp_trace {k n : ℕ}
    (t : Time) (A : CMatrix k n) (Z : CMatrix n 1) :
    (∫⁻ b, ENNReal.ofReal (Real.exp (((Zᴴ*b).trace).re)) ∂wishartOffDiagonalLaw t A) =
      ENNReal.ofReal (Real.exp (((Zᴴ*(Aᴴ*A)*Z).trace).re * (t : ℝ)/2)) := by
  have hf : Measurable (fun b : CMatrix n 1 => ENNReal.ofReal (Real.exp (((Zᴴ*b).trace).re))) := by
    have hc : Continuous (fun b : CMatrix n 1 => Zᴴ*b) :=
      continuous_const.matrix_mul continuous_id
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (Complex.continuous_re.comp hc.matrix_trace))).measurable
  have hA : Measurable (fun v : CMatrix k 1 => Aᴴ*v) :=
    (continuous_const.matrix_mul continuous_id).measurable
  rw [wishartOffDiagonalLaw, lintegral_map hf hA]
  have he (v : CMatrix k 1) : (Zᴴ*(Aᴴ*v)).trace = ((A*Z)ᴴ*v).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [he]
  rw [lintegral_matrixGaussian_exp_trace, driftEnergy_matrix_mul_eq_gram_quadratic]

/-- The off-diagonal Gaussian block depends on the preceding columns only
through their actual Gram matrix. This is valid even at deficient rank. -/
theorem wishartOffDiagonalLaw_eq_of_gram_eq {k n : ℕ} (t : Time)
    {A B : CMatrix k n} (hAB : Aᴴ*A = Bᴴ*B) :
    wishartOffDiagonalLaw t A = wishartOffDiagonalLaw t B := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hAB
  rw [← hU]
  let R (v : CMatrix k 1) := (U.val)ᴴ*v
  let f (v : CMatrix k 1) := Aᴴ*v
  have hR : Measurable R := (continuous_const.matrix_mul continuous_id).measurable
  have hf : Measurable f := (continuous_const.matrix_mul continuous_id).measurable
  have hμ : (matrixGaussian k 1 t).map R = matrixGaussian k 1 t := by
    simpa only [R, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
      Matrix.UnitaryGroup.one_val, Matrix.mul_one] using
      matrixGaussian_map_unitary t U⁻¹ (1 : Matrix.unitaryGroup (Fin 1) ℂ)
  change (matrixGaussian k 1 t).map f =
    (matrixGaussian k 1 t).map (fun v => (U.val*A)ᴴ*v)
  have he : (fun v : CMatrix k 1 => (U.val*A)ᴴ*v) = f ∘ R := by
    funext v
    simp only [f, R, Function.comp_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, ← Measure.map_map hf hR, hμ]

end
end MatrixBMDrift
