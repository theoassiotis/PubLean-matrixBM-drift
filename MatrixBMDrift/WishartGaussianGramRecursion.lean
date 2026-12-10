module

public import MatrixBMDrift.WishartGaussianColumnSplit
public import MatrixBMDrift.CentralSpectralTranslationWeylWishart
public import MatrixBMDrift.WishartHermitianBlock
public import MatrixBMDrift.WishartGaussianJoint

/-! Exact centered-Gaussian Gram recursion under the actual column product
law. The law identities do not require full rank or positive time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift

/-- The actual Hermitian Gram observable of a rectangular matrix. -/
def gaussianHermitianGram {k n : ℕ} (A : CMatrix k n) : Hermitian n :=
  psdToHermitian (gram A)

@[fun_prop] theorem measurable_gaussianHermitianGram (k n : ℕ) :
    Measurable (@gaussianHermitianGram k n) :=
  (measurable_psdToHermitian n).comp measurable_gram

/-- The actual appended Gram is exactly the Hermitian block chart in
its old Gram, cross-column, and final-energy coordinates. -/
theorem gaussianHermitianGram_appendWishartColumn {k n : ℕ}
    (A : CMatrix k n) (v : CMatrix k 1) :
    gaussianHermitianGram (appendWishartColumn A v) =
      wishartHermitianColumnBlockEquiv n
        (gaussianHermitianGram A, (Aᴴ*v, driftEnergy v)) := by
  apply Subtype.ext
  ext i j
  change ((appendWishartColumn A v)ᴴ * appendWishartColumn A v) i j = _
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [wishartHermitianColumnBlockEquiv_bottomRight, ofReal_driftEnergy,
        Matrix.trace_fin_one]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, appendWishartColumn_last]
    · rw [wishartHermitianColumnBlockEquiv_bottomLeft]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        appendWishartColumn_last, appendWishartColumn_castSucc,
        star_sum, star_mul, star_star]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [wishartHermitianColumnBlockEquiv_topRight]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        appendWishartColumn_last, appendWishartColumn_castSucc]
    · rw [wishartHermitianColumnBlockEquiv_topLeft]
      simp only [gaussianHermitianGram, psdToHermitian, gram, Matrix.mul_apply,
        Matrix.conjTranspose_apply, appendWishartColumn_castSucc]

/-- Conditional Gram law after adjoining one independent Gaussian column. -/
def wishartAppendGramKernel (k n : ℕ) (t : Time) :
    Kernel (CMatrix k n) (Hermitian (n+1)) :=
  (Kernel.id.prod (Kernel.const _ (matrixGaussian k 1 t))).map
    (fun p => gaussianHermitianGram (appendWishartColumn p.1 p.2))

instance wishartAppendGramKernel_isMarkov (k n : ℕ) (t : Time) :
    IsMarkovKernel (wishartAppendGramKernel k n t) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The conditional kernel is the literal pushforward of the new column. -/
theorem wishartAppendGramKernel_apply {k n : ℕ} (t : Time) (A : CMatrix k n) :
    wishartAppendGramKernel k n t A =
      (matrixGaussian k 1 t).map (fun v => gaussianHermitianGram (appendWishartColumn A v)) := by
  have hm : Measurable (fun p : CMatrix k n × CMatrix k 1 =>
      gaussianHermitianGram (appendWishartColumn p.1 p.2)) := by fun_prop
  rw [wishartAppendGramKernel, Kernel.map_apply _ hm, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

/-- The exact fixed-column next-Gram law in the unshifted Hermitian
block chart. The affine Schur shift can be inserted into this pair law. -/
theorem wishartAppendGramKernel_eq_block_pushforward {k n : ℕ}
    (t : Time) (A : CMatrix k n) :
    wishartAppendGramKernel k n t A =
      ((matrixGaussian k 1 t).map (fun v => (Aᴴ*v, driftEnergy v))).map
        (fun q => wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A, q)) := by
  have hp : Measurable (fun q : CMatrix n 1 × ℝ =>
      wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A, q)) :=
    (wishartHermitianColumnBlockEquiv n).measurable.comp
      (measurable_const.prodMk measurable_id)
  have he : Measurable (@driftEnergy k 1) := by unfold driftEnergy; fun_prop
  have hq : Measurable (fun v : CMatrix k 1 => (Aᴴ*v, driftEnergy v)) :=
    (continuous_const.matrix_mul continuous_id).measurable.prodMk he
  rw [wishartAppendGramKernel_apply, Measure.map_map hp hq]
  congr 1
  funext v
  exact gaussianHermitianGram_appendWishartColumn A v

/-- The final column energy is the residual energy plus the exact
inverse-Gram quadratic term appearing in the affine Schur chart. -/
theorem wishartColumn_energy_decomposition {k n : ℕ}
    (A : CMatrix k n) [Invertible (Aᴴ*A)] (v : CMatrix k 1) :
    driftEnergy v = driftEnergy (wishartColumnResidual A v) +
      (((Aᴴ*v)ᴴ * (Aᴴ*A)⁻¹ * (Aᴴ*v)) 0 0).re := by
  have h := congrArg (fun M : CMatrix 1 1 => M.trace.re) (wishartColumnResidual_gram A v)
  simp only [Matrix.trace_sub, Complex.sub_re] at h
  rw [← ofReal_driftEnergy, ← ofReal_driftEnergy] at h
  simp only [Complex.ofReal_re] at h
  have hstar : (Aᴴ*v)ᴴ = vᴴ*A := by simp
  rw [← hstar, Matrix.trace_fin_one] at h
  linarith

/-- The exact conditional Gaussian Gram update is the affine Schur image
of its independent off-diagonal Gaussian and residual Gamma coordinates. -/
theorem wishartAppendGramKernel_eq_schur_product {k n : ℕ}
    (A : CMatrix k n) [Invertible (Aᴴ*A)] (hn : n < k) {t : Time} (ht : 0 < t) :
    wishartAppendGramKernel k n t A =
      ((wishartOffDiagonalLaw t A).prod
        (gammaMeasure ((k-n : ℕ) : ℝ) ((2*(t : ℝ))⁻¹))).map
          (fun q => wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A,
            (q.1, q.2 + ((q.1ᴴ * (Aᴴ*A)⁻¹ * q.1) 0 0).re))) := by
  have hc : Continuous (fun b : CMatrix n 1 => bᴴ * (Aᴴ*A)⁻¹ * b) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
  have hq : Measurable (fun b : CMatrix n 1 => ((bᴴ * (Aᴴ*A)⁻¹ * b) 0 0).re) :=
    Complex.continuous_re.measurable.comp (Matrix.measurable_apply.comp hc.measurable)
  have hp : Measurable (fun q : CMatrix n 1 × ℝ =>
      wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A,
        (q.1, q.2 + ((q.1ᴴ * (Aᴴ*A)⁻¹ * q.1) 0 0).re))) :=
    (wishartHermitianColumnBlockEquiv n).measurable.comp
      (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_snd.add (hq.comp measurable_fst))))
  have hR : Continuous (fun v : CMatrix k 1 => wishartColumnResidual A v) :=
    continuous_id.sub (continuous_const.matrix_mul
      (continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id)))
  have hE : Measurable (@driftEnergy k 1) := by unfold driftEnergy; fun_prop
  have hr : Measurable (fun v : CMatrix k 1 => driftEnergy (wishartColumnResidual A v)) :=
    hE.comp hR.measurable
  have hj : Measurable (fun v : CMatrix k 1 =>
      (Aᴴ*v, driftEnergy (wishartColumnResidual A v))) :=
    (continuous_const.matrix_mul continuous_id).measurable.prodMk hr
  rw [← matrixGaussian_wishartColumnResidual_joint_gamma A hn ht,
    Measure.map_map hp hj, wishartAppendGramKernel_apply]
  congr 1
  funext v
  rw [gaussianHermitianGram_appendWishartColumn]
  change wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A, (Aᴴ*v, driftEnergy v)) =
    wishartHermitianColumnBlockEquiv n (gaussianHermitianGram A,
      (Aᴴ*v, driftEnergy (wishartColumnResidual A v) +
        (((Aᴴ*v)ᴴ * (Aᴴ*A)⁻¹ * (Aᴴ*v)) 0 0).re))
  rw [wishartColumn_energy_decomposition A v]

/-- The successor Hermitian Gram law is the exact bind of the preceding
Gaussian matrix law with its conditional append-Gram kernel. -/
theorem matrixGaussian_hermitianGram_succ_bind (k n : ℕ) (t : Time) :
    (matrixGaussian k (n+1) t).map gaussianHermitianGram =
      (matrixGaussian k n t).bind (wishartAppendGramKernel k n t) := by
  rw [← matrixGaussian_appendColumn k n t,
    Measure.map_map (measurable_gaussianHermitianGram k (n+1))
      (measurable_appendWishartColumn k n)]
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable (by fun_prop)]
  congr 1
  funext A
  rw [Measure.map_map (by fun_prop) measurable_prodMk_left,
    wishartAppendGramKernel_apply]
  rfl

/-- Any measurable Gram-state kernel agreeing with the actual conditional
law almost everywhere gives the exact successor-law bind. This is the
interface for inserting the full-rank one-step density in an induction. -/
theorem matrixGaussian_hermitianGram_succ_bind_of_kernel {k n : ℕ} (t : Time)
    (K : Kernel (Hermitian n) (Hermitian (n+1)))
    (hK : ∀ᵐ A ∂matrixGaussian k n t,
      wishartAppendGramKernel k n t A = K (gaussianHermitianGram A)) :
    (matrixGaussian k (n+1) t).map gaussianHermitianGram =
      ((matrixGaussian k n t).map gaussianHermitianGram).bind K := by
  rw [matrixGaussian_hermitianGram_succ_bind,
    Measure.bind_map (measurable_gaussianHermitianGram k n).aemeasurable
      (Kernel.measurable K).aemeasurable]
  exact Measure.bind_congr_right hK

/-- Left multiplication commutes with the concrete column append operation. -/
theorem appendWishartColumn_mul_left {k n : ℕ} (U : CMatrix k k)
    (A : CMatrix k n) (v : CMatrix k 1) :
    appendWishartColumn (U*A) (U*v) = U * appendWishartColumn A v := by
  ext i j
  refine Fin.lastCases ?_ (fun q => ?_) j
  · simp only [appendWishartColumn_last, Matrix.mul_apply]
  · simp only [appendWishartColumn_castSucc, Matrix.mul_apply]

/-- Fixed preceding columns determine the conditional next-Gram law only
through their actual Gram matrix. No rank assumption is needed. -/
theorem wishartAppendGramKernel_eq_of_gram_eq {k n : ℕ} (t : Time)
    {A B : CMatrix k n} (hAB : Aᴴ*A = Bᴴ*B) :
    wishartAppendGramKernel k n t A = wishartAppendGramKernel k n t B := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_gram_eq hAB
  rw [wishartAppendGramKernel_apply, wishartAppendGramKernel_apply, ← hU]
  have hmap : (matrixGaussian k 1 t).map (fun v => U.val * v) = matrixGaussian k 1 t := by
    simpa only [Matrix.UnitaryGroup.one_val, Matrix.conjTranspose_one, Matrix.mul_one] using
      matrixGaussian_map_unitary t U (1 : Matrix.unitaryGroup (Fin 1) ℂ)
  have he (v : CMatrix k 1) :
      gaussianHermitianGram (appendWishartColumn (U.val*A) (U.val*v)) =
        gaussianHermitianGram (appendWishartColumn A v) := by
    rw [appendWishartColumn_mul_left]
    unfold gaussianHermitianGram
    rw [gram_mul_unitary]
  have h := congrArg (fun μ : Measure (CMatrix k 1) => μ.map
    (fun v => gaussianHermitianGram (appendWishartColumn (U.val*A) v))) hmap
  have hpost : Measurable (fun v : CMatrix k 1 =>
      gaussianHermitianGram (appendWishartColumn (U.val*A) v)) :=
    (measurable_gaussianHermitianGram k (n+1)).comp
      ((measurable_appendWishartColumn k n).comp (measurable_const.prodMk measurable_id))
  have hleft : Measurable (fun v : CMatrix k 1 => U.val*v) :=
    (continuous_const.matrix_mul continuous_id).measurable
  rw [Measure.map_map hpost hleft] at h
  have hc : (fun v : CMatrix k 1 =>
      gaussianHermitianGram (appendWishartColumn (U.val*A) v)) ∘
      (fun v => U.val*v) = (fun v => gaussianHermitianGram (appendWishartColumn A v)) :=
    funext he
  rw [hc] at h
  exact h

/-- The same conditional law descended to actual PSD Gram states. -/
def wishartAppendGramStateKernel {k n : ℕ} (hnk : n ≤ k) (t : Time) :
    Kernel (PSDMatrix n) (Hermitian (n+1)) :=
  (wishartAppendGramKernel k n t).comap (gramSection hnk) (measurable_gramSection hnk)

instance wishartAppendGramStateKernel_isMarkov {k n : ℕ} (hnk : n ≤ k) (t : Time) :
    IsMarkovKernel (wishartAppendGramStateKernel hnk t) := by
  unfold wishartAppendGramStateKernel
  infer_instance

@[simp] theorem wishartAppendGramStateKernel_apply {k n : ℕ} (hnk : n ≤ k)
    (t : Time) (A : CMatrix k n) :
    wishartAppendGramStateKernel hnk t (gram A) = wishartAppendGramKernel k n t A := by
  rw [wishartAppendGramStateKernel, Kernel.comap_apply]
  apply wishartAppendGramKernel_eq_of_gram_eq
  exact congrArg Subtype.val (gram_gramSection hnk (gram A))

/-- The centered Gaussian Gram law obeys the column recursion directly on
Gram states, with all normalization inherited from the actual Gaussian law. -/
theorem matrixGaussian_hermitianGram_succ_bind_gram {k n : ℕ} (hnk : n ≤ k) (t : Time) :
    (matrixGaussian k (n+1) t).map gaussianHermitianGram =
      ((matrixGaussian k n t).map gram).bind (wishartAppendGramStateKernel hnk t) := by
  rw [matrixGaussian_hermitianGram_succ_bind,
    Measure.bind_map measurable_gram.aemeasurable (Kernel.measurable _).aemeasurable]
  congr 1
  funext A
  exact (wishartAppendGramStateKernel_apply hnk t A).symm

/-- The zero-column Gaussian Gram law is the unique zero-dimensional
Hermitian state, for every time and every ambient row count. -/
theorem matrixGaussian_hermitianGram_zero (k : ℕ) (t : Time) :
    (matrixGaussian k 0 t).map gaussianHermitianGram =
      Measure.dirac (rawDiagonal (0 : Fin 0 → ℝ)) := by
  have he : (@gaussianHermitianGram k 0) =
      (fun _ => rawDiagonal (0 : Fin 0 → ℝ)) := by
    funext A
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  rw [he, Measure.map_const]
  simp

/-- Exact rank-zero base case of the literal Hermitian Wishart density. -/
theorem matrixGaussian_hermitianGram_density_zero (k : ℕ) (t : Time) :
    (matrixGaussian k 0 t).map gaussianHermitianGram =
      (hermitianLebesgue 0).withDensity (fun X => ENNReal.ofReal
        (complexWishartMatrixSpectralBody k 0 t (ascendingHermitianSpectrum X))) := by
  rw [matrixGaussian_hermitianGram_zero, hermitianLebesgue_zero]
  have he : (fun X : Hermitian 0 => ENNReal.ofReal
      (complexWishartMatrixSpectralBody k 0 t (ascendingHermitianSpectrum X))) = 1 := by
    funext X
    simp [complexWishartMatrixSpectralBody, complexWishartMatrixCoefficient]
  rw [he, withDensity_one]

end MatrixBMDrift
