module

public import MatrixBMDrift.WishartHermitianBlock
public import MatrixBMDrift.CentralSpectralTranslationWeylWishart
public import Mathlib.MeasureTheory.Group.Prod

/-! Schur coordinates for the one-column Wishart density step. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace MatrixBMDrift

/-- The real quadratic correction from the off-diagonal Schur block. -/
def wishartSchurQuadratic {n : ℕ} (X : Hermitian n) (b : CMatrix n 1) : ℝ :=
  ((bᴴ * X.val⁻¹ * b) 0 0).re

/-- The Hermitian Schur chart, parametrized by the residual pivot. -/
def wishartSchurBlock {n : ℕ} (X : Hermitian n) (b : CMatrix n 1) (s : ℝ) :
    Hermitian (n+1) :=
  wishartHermitianColumnBlockEquiv n (X, (b, s + wishartSchurQuadratic X b))

theorem measurable_wishartSchurQuadratic (n : ℕ) :
    Measurable (fun p : Hermitian n × CMatrix n 1 => wishartSchurQuadratic p.1 p.2) := by
  have hval : Continuous (fun X : Hermitian n => X.val) := continuous_subtype_val
  have hdet : Measurable (fun X : Hermitian n => X.val.det⁻¹) :=
    hval.matrix_det.measurable.inv
  have hadj : Measurable (fun X : Hermitian n => X.val.adjugate) :=
    hval.matrix_adjugate.measurable
  have hi : Measurable (fun X : Hermitian n => X.val⁻¹) := by
    apply Measurable.of_eval_matrix
    intro i j
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Pi.mul_def] using
      hdet.mul (hadj.eval_matrix (i := i) (j := j))
  have hquad : Continuous (fun p : CMatrix n 1 × CMatrix n n =>
      ((p.1ᴴ * p.2 * p.1) 0 0).re) := by fun_prop
  change Measurable ((fun p : CMatrix n 1 × CMatrix n n =>
      ((p.1ᴴ * p.2 * p.1) 0 0).re) ∘
    (fun p : Hermitian n × CMatrix n 1 => (p.2, p.1.val⁻¹)))
  exact hquad.measurable.comp (measurable_snd.prodMk (hi.comp measurable_fst))

@[fun_prop] theorem measurable_wishartSchurQuadratic_comp
    {α : Type*} [MeasurableSpace α] {n : ℕ} {X : α → Hermitian n} {b : α → CMatrix n 1}
    (hX : Measurable X) (hb : Measurable b) :
    Measurable (fun a => wishartSchurQuadratic (X a) (b a)) := by
  change Measurable ((fun p : Hermitian n × CMatrix n 1 => wishartSchurQuadratic p.1 p.2) ∘
    (fun a => (X a, b a)))
  exact (measurable_wishartSchurQuadratic n).comp (hX.prodMk hb)

@[fun_prop] theorem measurable_wishartSchurBlock (n : ℕ) :
    Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      wishartSchurBlock p.1 p.2.1 p.2.2) := by
  unfold wishartSchurBlock
  apply (wishartHermitianColumnBlockEquiv n).measurable.comp
  fun_prop

theorem wishartSchurQuadratic_ofReal {n : ℕ} (X : Hermitian n) (b : CMatrix n 1) :
    (wishartSchurQuadratic X b : ℂ) = (bᴴ * X.val⁻¹ * b) 0 0 := by
  exact hermitian_diagonal_real
    ⟨bᴴ * X.val⁻¹ * b, Matrix.isHermitian_conjTranspose_mul_mul b X.property.inv⟩ 0

theorem wishartSchurQuadratic_eq_trace {n : ℕ} (X : Hermitian n) (b : CMatrix n 1) :
    wishartSchurQuadratic X b = (bᴴ * X.val⁻¹ * b).trace.re := by
  rw [Matrix.trace_fin_one]
  rfl

theorem wishartSchurBlock_fromBlocks {n : ℕ} (X : Hermitian n) (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.submatrix
      (finSumFinEquiv : Fin n ⊕ Fin 1 → Fin (n+1)) finSumFinEquiv =
      Matrix.fromBlocks X.val b bᴴ
        (fun _ _ : Fin 1 => (s : ℂ) + (bᴴ * X.val⁻¹ * b) 0 0) := by
  rw [wishartSchurBlock, wishartHermitianColumnBlockEquiv_fromBlocks]
  simp only [Complex.ofReal_add, wishartSchurQuadratic_ofReal]

theorem wishartSchurBlock_det {n : ℕ} (X : Hermitian n) [Invertible X.val]
    (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.det = X.val.det * (s : ℂ) := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    wishartSchurBlock_fromBlocks]
  exact det_wishart_schur_coordinates X.val b (s : ℂ)

theorem wishartSchurBlock_det_re {n : ℕ} (X : Hermitian n) [Invertible X.val]
    (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.det.re = X.val.det.re * s := by
  rw [wishartSchurBlock_det]
  simp

theorem wishartSchurBlock_trace_re {n : ℕ} (X : Hermitian n)
    (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.trace.re = X.val.trace.re + s + wishartSchurQuadratic X b := by
  unfold Matrix.trace Matrix.diag
  rw [Fin.sum_univ_castSucc]
  simp only [wishartSchurBlock, wishartHermitianColumnBlockEquiv_topLeft,
    wishartHermitianColumnBlockEquiv_bottomRight, Complex.add_re, Complex.ofReal_re]
  ring

/-- For a positive old block, nonnegative residual pivot is exactly positive
semidefiniteness of the Schur block. -/
theorem wishartSchurBlock_posSemidef_iff {n : ℕ} (X : Hermitian n)
    (hX : X.val.PosDef) (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.PosSemidef ↔ 0 ≤ s := by
  let : Invertible X.val := hX.isUnit.invertible
  rw [← Matrix.posSemidef_submatrix_equiv
    (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)), wishartSchurBlock_fromBlocks,
    Matrix.PosDef.fromBlocks₁₁ b _ hX]
  have he : (Matrix.of fun _ _ : Fin 1 => (s : ℂ) + (bᴴ * X.val⁻¹ * b) 0 0) -
      bᴴ * X.val⁻¹ * b = Matrix.diagonal (fun _ : Fin 1 => (s : ℂ)) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp
  change ((Matrix.of fun _ _ : Fin 1 => (s : ℂ) + (bᴴ * X.val⁻¹ * b) 0 0) -
    bᴴ * X.val⁻¹ * b).PosSemidef ↔ 0 ≤ s
  rw [he, Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h
    exact (RCLike.nonneg_iff.mp (h 0)).1
  · intro hs i
    exact RCLike.nonneg_iff.mpr ⟨hs, rfl⟩

/-- At a positive old block, strict positivity of the residual pivot is
exactly positive definiteness of the enlarged matrix. -/
theorem wishartSchurBlock_posDef_iff {n : ℕ} (X : Hermitian n)
    (hX : X.val.PosDef) (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.PosDef ↔ 0 < s := by
  let : Invertible X.val := hX.isUnit.invertible
  have hXd : X.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det X.val).mp hX.isUnit |>.ne_zero
  have hd : (wishartSchurBlock X b s).val.det ≠ 0 ↔ s ≠ 0 := by
    rw [wishartSchurBlock_det, mul_ne_zero_iff]
    simp [hXd]
  constructor
  · intro h
    have hs := (wishartSchurBlock_posSemidef_iff X hX b s).mp h.posSemidef
    have hne := hd.mp ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
    exact lt_of_le_of_ne hs (Ne.symm hne)
  · intro hs
    have hpsd := (wishartSchurBlock_posSemidef_iff X hX b s).mpr hs.le
    exact hpsd.posDef_iff_det_ne_zero.mpr (hd.mpr hs.ne')

/-- The old principal block of a positive Schur block is positive. -/
theorem wishartSchurBlock_posDef_old {n : ℕ} (X : Hermitian n)
    (b : CMatrix n 1) (s : ℝ) (h : (wishartSchurBlock X b s).val.PosDef) :
    X.val.PosDef := by
  have hp := h.submatrix (e := Fin.castSucc) (Fin.castSucc_injective n)
  have he : (wishartSchurBlock X b s).val.submatrix Fin.castSucc Fin.castSucc = X.val := by
    ext i j
    exact wishartHermitianColumnBlockEquiv_topLeft n X b _ i j
  rwa [he] at hp

/-- The Schur chart has positive-definite support precisely when the old
matrix and the new residual pivot are both positive. -/
theorem wishartSchurBlock_posDef_iff_and {n : ℕ} (X : Hermitian n)
    (b : CMatrix n 1) (s : ℝ) :
    (wishartSchurBlock X b s).val.PosDef ↔ X.val.PosDef ∧ 0 < s := by
  constructor
  · intro h
    have hX := wishartSchurBlock_posDef_old X b s h
    exact ⟨hX, (wishartSchurBlock_posDef_iff X hX b s).mp h⟩
  · rintro ⟨hX, hs⟩
    exact (wishartSchurBlock_posDef_iff X hX b s).mpr hs

/-- Translation of the diagonal coordinate by the Schur correction. -/
def wishartSchurShiftEquiv (n : ℕ) :
    (Hermitian n × (CMatrix n 1 × ℝ)) ≃ᵐ (Hermitian n × (CMatrix n 1 × ℝ)) where
  toFun p := (p.1, (p.2.1, p.2.2 + wishartSchurQuadratic p.1 p.2.1))
  invFun p := (p.1, (p.2.1, p.2.2 - wishartSchurQuadratic p.1 p.2.1))
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      (p.1, (p.2.1, p.2.2 + wishartSchurQuadratic p.1 p.2.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Hermitian n × (CMatrix n 1 × ℝ) =>
      (p.1, (p.2.1, p.2.2 - wishartSchurQuadratic p.1 p.2.1)))
    fun_prop

/-- The affine Schur correction preserves product entry Lebesgue measure. -/
theorem wishartSchurShiftEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartSchurShiftEquiv n)
      ((hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ)))
      ((hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ))) := by
  have h := (MeasurePreserving.id ((hermitianLebesgue n).prod (complexColumnLebesgue n))).skew_product
    (g := fun p : Hermitian n × CMatrix n 1 => fun s : ℝ => s + wishartSchurQuadratic p.1 p.2)
    (by fun_prop)
    (Filter.Eventually.of_forall fun p => (measurePreserving_add_right volume
      (wishartSchurQuadratic p.1 p.2)).map_eq)
  have hfirst := (measurePreserving_prodAssoc (hermitianLebesgue n) (complexColumnLebesgue n)
    (volume : Measure ℝ)).symm
  have hlast := measurePreserving_prodAssoc (hermitianLebesgue n) (complexColumnLebesgue n)
    (volume : Measure ℝ)
  exact hlast.comp (h.comp hfirst)

/-- The residual-pivot version of the Hermitian block chart. -/
def wishartSchurBlockEquiv (n : ℕ) :
    (Hermitian n × (CMatrix n 1 × ℝ)) ≃ᵐ Hermitian (n+1) :=
  (wishartSchurShiftEquiv n).trans (wishartHermitianColumnBlockEquiv n)

@[simp] theorem wishartSchurBlockEquiv_apply {n : ℕ}
    (X : Hermitian n) (b : CMatrix n 1) (s : ℝ) :
    wishartSchurBlockEquiv n (X,(b,s)) = wishartSchurBlock X b s := rfl

theorem wishartSchurBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartSchurBlockEquiv n)
      ((hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ)))
      (hermitianLebesgue (n+1)) :=
  (wishartHermitianColumnBlockEquiv_measurePreserving n).comp
    (wishartSchurShiftEquiv_measurePreserving n)

end MatrixBMDrift
