module

public import MatrixBMDrift.CentralSpectralTranslationWeylJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod




























/-! Source section: `OV/InterlacingCharts.lean`. -/

/-! # Exact closed and open coordinate charts for interlacing roots

For a simple top row the actual root map is a homeomorphism from the
closed weight simplex to the closed interlacing region. It restricts to
positive weights and open interlacing gaps, with explicit residue inverse.
-/

@[expose] public section WeylSourcePart56

open Set

namespace OV.Orbital

abbrev InterlacingRegion {N : ℕ} (y : Tuple (N + 1)) := {x : Tuple N // Interlaces x y}
abbrev OpenInterlacingRegion {N : ℕ} (y : Tuple (N + 1)) := {x : Tuple N // StrictInterlaces x y}
abbrev PositiveWeights (N : ℕ) := {d : Weights N // ∀ j, 0 < d.val j}

noncomputable def weightsOfInterlaces {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : Interlaces x y) : Weights N :=
  ⟨residueWeights y x, residueWeights_nonneg hy hx, residueWeights_sum y hy.injective x⟩

theorem interlacingRoots_weightsOfInterlaces {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : Interlaces x y) :
    interlacingRoots y (weightsOfInterlaces y hy x hx) = x := by
  apply rootPolynomial_injective N
  exact (interlacingRoots_spec y (weightsOfInterlaces y hy x hx)).2.symm.trans
    (weightedDeletePolynomial_residueWeights y hy.injective x)

theorem strictInterlaces_interlacingRoots_iff {N : ℕ} (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (d : Weights N) :
    StrictInterlaces (interlacingRoots y d) y ↔ ∀ j, 0 < d.val j := by
  constructor
  · intro hx j
    have hp := residueWeights_pos hy hx j
    rwa [residueWeights_interlacingRoots y hy.injective d] at hp
  · exact strictInterlaces_interlacingRoots y hy d

noncomputable def interlacingHomeomorph {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    Weights N ≃ₜ InterlacingRegion y where
  toFun d := ⟨interlacingRoots y d, (interlacingRoots_spec y d).1⟩
  invFun x := weightsOfInterlaces y hy x.val x.property
  left_inv d := Subtype.ext (residueWeights_interlacingRoots y hy.injective d)
  right_inv x := Subtype.ext (interlacingRoots_weightsOfInterlaces y hy x.val x.property)
  continuous_toFun := ((continuous_interlacingRoots N).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := ((continuous_residueWeights y).comp continuous_subtype_val).subtype_mk _

noncomputable def openInterlacingHomeomorph {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    PositiveWeights N ≃ₜ OpenInterlacingRegion y where
  toFun d := ⟨interlacingRoots y d.val, strictInterlaces_interlacingRoots y hy d.val d.property⟩
  invFun x := ⟨weightsOfInterlaces y hy x.val x.property.interlaces, residueWeights_pos hy x.property⟩
  left_inv d := Subtype.ext (Subtype.ext (residueWeights_interlacingRoots y hy.injective d.val))
  right_inv x := Subtype.ext (interlacingRoots_weightsOfInterlaces y hy x.val x.property.interlaces)
  continuous_toFun := ((continuous_interlacingRoots N).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((continuous_residueWeights y).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The strict region is open in the existing tuple topology. -/
theorem isOpen_strictInterlaces {N : ℕ} (y : Tuple (N + 1)) :
    IsOpen {x : Tuple N | StrictInterlaces x y} := by
  simp only [StrictInterlaces, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (Tuple.continuous_entry i) continuous_const).inter
      (isOpen_lt continuous_const (Tuple.continuous_entry i)))

/-- Positive Dirichlet weights place the kernel entirely in the open gaps
when the top row is simple. The boundary is proved null for this actual kernel. -/
theorem dixonAndersonKernel_ae_strictInterlaces {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∀ᵐ x ∂dixonAndersonKernel N θ hθ y, StrictInterlaces x y := by
  rw [dixonAndersonKernel_apply]
  apply (MeasureTheory.ae_map_iff
    ((measurable_interlacingRoots N).comp measurable_prodMk_left).aemeasurable
    (isOpen_strictInterlaces y).measurableSet).mpr
  filter_upwards [symmetricDirichlet_ae_pos N hθ] with d hd
  exact strictInterlaces_interlacingRoots y hy d hd

end OV.Orbital


end WeylSourcePart56

/-! Source section: `OV/AugmentedResidueJacobian.lean`. -/

/-! # Algebraic determinant for the Gamma-to-root coordinate change

Adding the total-Gamma coordinate avoids a separate simplex density theorem.
The evaluation matrix is factored through a Vandermonde matrix and the
coefficient matrix of the delete-one polynomials and the monic root polynomial.
-/

@[expose] public section WeylSourcePart57

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def augmentedRootPolynomials {N : ℕ} (x : Fin N → ℝ) : Fin (N + 1) → ℝ[X] :=
  Fin.lastCases (∏ k, (X - C (x k))) (coordinateDeletePolynomial x)

noncomputable def augmentedCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun k i => (augmentedRootPolynomials x i).coeff k)

theorem augmentedRootPolynomials_natDegree_le {N : ℕ} (x : Fin N → ℝ) (i : Fin (N + 1)) :
    (augmentedRootPolynomials x i).natDegree ≤ N := by
  induction i using Fin.lastCases with
  | last =>
    simp only [augmentedRootPolynomials, Fin.lastCases_last]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
    simp
  | cast i =>
    simp only [augmentedRootPolynomials, Fin.lastCases_castSucc, coordinateDeletePolynomial_natDegree]
    omega

theorem det_augmentedCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    (augmentedCoefficientMatrix x).det = (rootCoefficientMatrix x).det := by
  have hrow (i : Fin N) : augmentedCoefficientMatrix x (Fin.last N) i.castSucc = 0 := by
    simp only [augmentedCoefficientMatrix, Matrix.of_apply, augmentedRootPolynomials,
      Fin.lastCases_castSucc, Fin.val_last]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [coordinateDeletePolynomial_natDegree]
    have := i.isLt
    omega
  have hlast : augmentedCoefficientMatrix x (Fin.last N) (Fin.last N) = 1 := by
    simp only [augmentedCoefficientMatrix, Matrix.of_apply, augmentedRootPolynomials,
      Fin.lastCases_last, Fin.val_last]
    have hm := Polynomial.monic_prod_X_sub_C x (univ : Finset (Fin N))
    have hd : (∏ k : Fin N, (X - C (x k))).natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
      simp
    simpa only [hd] using hm.coeff_natDegree
  rw [Matrix.det_succ_row _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ) ^ ((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]
      norm_num
    rw [hsign, one_mul]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last, augmentedCoefficientMatrix,
      augmentedRootPolynomials, rootCoefficientMatrix]
  · intro j _ hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => rw [hrow]; simp
  · simp

noncomputable def augmentedEvaluationMatrix {N : ℕ} (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun j i => (augmentedRootPolynomials x i).eval (y j))

theorem augmentedEvaluationMatrix_factorization {N : ℕ}
    (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) :
    augmentedEvaluationMatrix y x = Matrix.vandermonde y * augmentedCoefficientMatrix x :=
  eval_coefficientMatrix y (augmentedRootPolynomials x)
    (fun i => lt_of_le_of_lt (augmentedRootPolynomials_natDegree_le x i) (Nat.lt_succ_self N))

theorem abs_det_augmentedEvaluationMatrix {N : ℕ}
    (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) (hx : Function.Injective x) :
    |(augmentedEvaluationMatrix y x).det| =
      |(Matrix.vandermonde y).det| * |(Matrix.vandermonde x).det| := by
  rw [augmentedEvaluationMatrix_factorization, Matrix.det_mul, abs_mul,
    det_augmentedCoefficientMatrix, abs_det_rootCoefficientMatrix x hx]

end OV.Orbital


end WeylSourcePart57

/-! Source section: `OV/GammaRootJacobian.lean`. -/

/-! # Exact augmented residue Jacobian determinant -/

@[expose] public section WeylSourcePart58

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def topDeleteProduct {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∏ k ∈ univ.erase j, (y j - y k)

/-- Columns 0,...,N-1 differentiate the roots; the final column differentiates
the total Gamma mass. The signs and powers are explicit. -/
noncomputable def gammaRootJacobianMatrix {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun j i => (topDeleteProduct y j)⁻¹ *
    (Fin.lastCases 1 (fun _ => -t) i * augmentedEvaluationMatrix y x j i))

theorem abs_prod_topDeleteProduct {N : ℕ} (y : Fin (N + 1) → ℝ) :
    |∏ j, topDeleteProduct y j| = |(Matrix.vandermonde y).det| ^ 2 := by
  rw [Finset.abs_prod]
  simp only [topDeleteProduct, Finset.abs_prod]
  exact prod_offDiagonal_abs y

/-- The exact determinant needed for the Gamma-to-(roots,total) substitution.
It has no assumptions about the density or the parameter theta. -/
theorem abs_det_gammaRootJacobianMatrix {N : ℕ} (y : Fin (N + 1) → ℝ)
    (hy : Function.Injective y) (x : Fin N → ℝ) (hx : Function.Injective x) (t : ℝ) :
    |(gammaRootJacobianMatrix y x t).det| =
      |t| ^ N * |(Matrix.vandermonde x).det| / |(Matrix.vandermonde y).det| := by
  have hc : (∏ i : Fin (N + 1), Fin.lastCases (1 : ℝ) (fun _ => -t) i) = (-t) ^ N := by
    rw [Fin.prod_univ_castSucc]
    simp
  have hd : (gammaRootJacobianMatrix y x t).det =
      (∏ j, (topDeleteProduct y j)⁻¹) *
        ((-t) ^ N * (augmentedEvaluationMatrix y x).det) := by
    calc
      _ = (∏ j, (topDeleteProduct y j)⁻¹) *
          (Matrix.of (fun (j i : Fin (N + 1)) =>
            Fin.lastCases 1 (fun _ => -t) i * augmentedEvaluationMatrix y x j i)).det :=
        Matrix.det_mul_column _ _
      _ = _ := by rw [Matrix.det_mul_row, hc]
  rw [hd, abs_mul, abs_mul, abs_pow, abs_neg, Finset.prod_inv_distrib,
    abs_inv, abs_prod_topDeleteProduct, abs_det_augmentedEvaluationMatrix y x hx]
  have hn : |(Matrix.vandermonde y).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  field_simp

end OV.Orbital


end WeylSourcePart58

/-! Source section: `OV/GammaRootDerivative.lean`. -/

/-! # Differentiability of the augmented residue substitution -/

@[expose] public section WeylSourcePart59

open Finset Matrix

namespace OV.Orbital

/-- The Gamma vector corresponding to roots r_0,...,r_(N-1) and total r_N.
It is a polynomial map, with a constant denominator for each top-row point. -/
noncomputable def gammaRootMap {N : ℕ} (y : Fin (N + 1) → ℝ)
    (r : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (topDeleteProduct y j)⁻¹ * (r (Fin.last N) * ∏ i : Fin N, (y j - r i.castSucc))

noncomputable def gammaRootDerivative {N : ℕ} (y : Fin (N + 1) → ℝ)
    (r : Fin (N + 1) → ℝ) : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (gammaRootJacobianMatrix y (fun i => r i.castSucc) (r (Fin.last N)))).toContinuousLinearMap

theorem hasFDerivAt_gammaRootMap {N : ℕ} (y : Fin (N + 1) → ℝ) (r : Fin (N + 1) → ℝ) :
    HasFDerivAt (gammaRootMap y) (gammaRootDerivative y r) r := by
  classical
  let dp (j : Fin (N + 1)) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin N, (∏ k ∈ univ.erase i, (y j - r k.castSucc)) •
      (-ContinuousLinearMap.proj (R := ℝ) i.castSucc)
  have hp (j : Fin (N + 1)) :
      HasFDerivAt (fun u : Fin (N + 1) → ℝ => ∏ i : Fin N, (y j - u i.castSucc)) (dp j) r :=
    HasFDerivAt.finsetProd (fun i _ => (hasFDerivAt_apply i.castSucc r).const_sub (y j))
  let dg (j : Fin (N + 1)) := (topDeleteProduct y j)⁻¹ •
    (r (Fin.last N) • dp j + (∏ k : Fin N, (y j - r k.castSucc)) •
      ContinuousLinearMap.proj (R := ℝ) (Fin.last N))
  have hg : HasFDerivAt (gammaRootMap y) (ContinuousLinearMap.pi dg) r :=
    hasFDerivAt_pi.mpr (fun j => ((hasFDerivAt_apply (Fin.last N) r).mul (hp j)).const_mul _)
  apply hg.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext j i
  rw [LinearMap.toMatrix'_apply]
  induction i using Fin.lastCases with
  | last =>
    simp [gammaRootDerivative, Matrix.toLin'_apply, gammaRootJacobianMatrix,
      augmentedEvaluationMatrix, augmentedRootPolynomials, Polynomial.eval_prod,
      dg, dp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  | cast i =>
    simp [gammaRootDerivative, Matrix.toLin'_apply, gammaRootJacobianMatrix,
      augmentedEvaluationMatrix, augmentedRootPolynomials, coordinateDeletePolynomial,
      Polynomial.eval_prod, dg, dp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm, mul_left_comm, Finset.mul_sum]

end OV.Orbital


end WeylSourcePart59

/-! Source section: `OV/GammaRootChart.lean`. -/

/-! # The augmented root substitution maps onto the positive Gamma orthant -/

@[expose] public section WeylSourcePart60

open Finset Set

namespace OV.Orbital

def GammaRootDomain {N : ℕ} (y : Tuple (N + 1)) : Set (Fin (N + 1) → ℝ) :=
  {r | 0 < r (Fin.last N) ∧ ∀ i : Fin N, r i.castSucc < y.x i.castSucc ∧ y.x i.succ < r i.castSucc}

def gammaRootTuple {N : ℕ} (y : Tuple (N + 1)) (r : Fin (N + 1) → ℝ)
    (hr : r ∈ GammaRootDomain y) : Tuple N where
  x i := r i.castSucc
  ordered := by
    intro i j hij
    rcases eq_or_lt_of_le hij with he | hlt
    · subst j; exact le_rfl
    · have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
      exact (((hr.2 j).1.trans_le (y.ordered hm)).trans (hr.2 i).2).le

theorem gammaRootTuple_strictInterlaces {N : ℕ} (y : Tuple (N + 1))
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    StrictInterlaces (gammaRootTuple y r hr) y := hr.2

theorem isOpen_gammaRootDomain {N : ℕ} (y : Tuple (N + 1)) : IsOpen (GammaRootDomain y) := by
  unfold GammaRootDomain
  simp only [ofPred_and, ofPred_forall]
  apply (isOpen_lt continuous_const (continuous_apply (Fin.last N))).inter
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (continuous_apply i.castSucc) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply i.castSucc)))

theorem gammaRootMap_eq_residues {N : ℕ} (y : Tuple (N + 1))
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) (j : Fin (N + 1)) :
    gammaRootMap y.x r j = r (Fin.last N) * residueWeights y (gammaRootTuple y r hr) j := by
  simp only [gammaRootMap, residueWeights, rootPolynomial, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, gammaRootTuple, topDeleteProduct]
  ring

theorem gammaRootMap_sum {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    ∑ j, gammaRootMap y.x r j = r (Fin.last N) := by
  simp_rw [gammaRootMap_eq_residues y r hr]
  rw [← Finset.mul_sum, residueWeights_sum y hy.injective, mul_one]

theorem gammaRootMap_positive {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    ∀ j, 0 < gammaRootMap y.x r j := by
  intro j
  rw [gammaRootMap_eq_residues y r hr]
  exact mul_pos hr.1 (residueWeights_pos hy (gammaRootTuple_strictInterlaces y r hr) j)

noncomputable def gammaRootInverse {N : ℕ} (y : Tuple (N + 1))
    (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (interlacingRoots y (normalizeGammaVector u)).x (∑ j, u j)

theorem gammaRootInverse_mem {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (u : Fin (N + 1) → ℝ) (hu : ∀ j, 0 < u j) : gammaRootInverse y u ∈ GammaRootDomain y := by
  have ht : 0 < ∑ j, u j := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  have hd : ∀ j, 0 < (normalizeGammaVector u).val j := by
    rw [normalizeGammaVector_of_pos hu]
    exact fun j => div_pos (hu j) ht
  refine ⟨?_, ?_⟩
  · simpa only [gammaRootInverse, Fin.snoc_last] using ht
  · intro i
    simpa only [gammaRootInverse, Fin.snoc_castSucc] using
      (strictInterlaces_interlacingRoots y hy (normalizeGammaVector u) hd i)

theorem gammaRootMap_inverse {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (u : Fin (N + 1) → ℝ) (hu : ∀ j, 0 < u j) :
    gammaRootMap y.x (gammaRootInverse y u) = u := by
  have ht : (∑ j, u j) ≠ 0 := (Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty).ne'
  funext j
  have he := gammaRootMap_eq_residues y (gammaRootInverse y u) (gammaRootInverse_mem y hy u hu) j
  have hx : gammaRootTuple y (gammaRootInverse y u) (gammaRootInverse_mem y hy u hu) =
      interlacingRoots y (normalizeGammaVector u) := by
    apply Tuple.ext
    funext i
    simp [gammaRootTuple, gammaRootInverse]
  rw [he, hx, residueWeights_interlacingRoots y hy.injective,
    normalizeGammaVector_of_pos hu]
  simp only [gammaRootInverse, Fin.snoc_last]
  exact mul_div_cancel₀ (u j) ht

theorem gammaRootInverse_map {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    gammaRootInverse y (gammaRootMap y.x r) = r := by
  have hp := gammaRootMap_positive y hy r hr
  have hd : normalizeGammaVector (gammaRootMap y.x r) =
      weightsOfInterlaces y hy (gammaRootTuple y r hr) (gammaRootTuple_strictInterlaces y r hr).interlaces := by
    apply Subtype.ext
    rw [normalizeGammaVector_of_pos hp]
    funext j
    rw [gammaRootMap_sum y hy r hr, gammaRootMap_eq_residues y r hr]
    exact mul_div_cancel_left₀ _ hr.1.ne'
  unfold gammaRootInverse
  rw [hd, interlacingRoots_weightsOfInterlaces, gammaRootMap_sum y hy r hr]
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [gammaRootTuple]

theorem gammaRootMap_injOn {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    InjOn (gammaRootMap y.x) (GammaRootDomain y) := by
  intro r hr s hs he
  calc
    r = gammaRootInverse y (gammaRootMap y.x r) := (gammaRootInverse_map y hy r hr).symm
    _ = gammaRootInverse y (gammaRootMap y.x s) := congrArg (gammaRootInverse y) he
    _ = s := gammaRootInverse_map y hy s hs

theorem gammaRootMap_image {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    gammaRootMap y.x '' GammaRootDomain y = {u | ∀ j, 0 < u j} := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact gammaRootMap_positive y hy r hr
  · intro hu
    exact ⟨gammaRootInverse y u, gammaRootInverse_mem y hy u hu, gammaRootMap_inverse y hy u hu⟩

end OV.Orbital


end WeylSourcePart60

/-! Source section: `OV/GammaRootChangeVariables.lean`. -/

/-! # Checked change of variables for the actual Gamma/root substitution -/

@[expose] public section WeylSourcePart61

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.Orbital

theorem abs_det_gammaRootDerivative {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    |(gammaRootDerivative y.x r).det| = r (Fin.last N) ^ N *
      |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| / |(Matrix.vandermonde y.x).det| := by
  unfold gammaRootDerivative
  have hx : Function.Injective (fun i : Fin N => r i.castSucc) :=
    (gammaRootTuple_strictInterlaces y r hr).strictAnti.injective
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    abs_det_gammaRootJacobianMatrix y.x hy.injective _ hx,
    abs_of_pos hr.1]

/-- No density theorem is assumed: this is the measure-theoretic substitution
with its proved inverse, derivative, image and exact Jacobian. -/
theorem lintegral_gammaRootMap {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j}, g u =
      ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (r (Fin.last N) ^ N *
          |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
            |(Matrix.vandermonde y.x).det|) * g (gammaRootMap y.x r) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ)))
    (isOpen_gammaRootDomain y).measurableSet
    (fun r _ => (hasFDerivAt_gammaRootMap y.x r).hasFDerivWithinAt)
    (gammaRootMap_injOn y hy) g
  rw [gammaRootMap_image y hy] at he
  rw [he]
  apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
  intro r hr
  dsimp only
  rw [abs_det_gammaRootDerivative y hy r hr]

end OV.Orbital


end WeylSourcePart61

/-! Source section: `OV/GammaRootIntegral.lean`. -/

/-! # An exact integral formula for the actual Dixon–Anderson kernel

This is the augmented (roots,total Gamma mass) density formula. The change
of variables, normalizations and agreement with the existing kernel are proved.
-/

@[expose] public section WeylSourcePart62

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem integrable_gammaPDFReal (θ : ℝ) (hθ : 0 < θ) :
    Integrable (gammaPDFReal θ 1) (volume : Measure ℝ) := by
  constructor
  · exact (measurable_gammaPDFReal θ 1).aestronglyMeasurable
  · apply (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg hθ (by norm_num)))).mpr
    change (∫⁻ u : ℝ, gammaPDF θ 1 u) < ∞
    rw [lintegral_gammaPDF_eq_one hθ (by norm_num)]
    exact ENNReal.one_lt_top

theorem gammaVector_density (N : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    gammaVector N θ = (volume : Measure (Fin (N + 1) → ℝ)).withDensity
      (fun u => ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j))) := by
  exact OV.finiteProduct_withDensity (fun _ : Fin (N + 1) => gammaPDFReal θ 1)
    (fun _ => integrable_gammaPDFReal θ hθ) (fun _ => gammaPDFReal_nonneg hθ (by norm_num))

/-- The actual root kernel has this integral representation. The displayed test
function is Borel measurable; no boundary or consistency input is used. -/
theorem lintegral_dixonAndersonKernel_augmented {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x.x ∂dixonAndersonKernel N θ hθ y =
      ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (r (Fin.last N) ^ N *
          |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
            |(Matrix.vandermonde y.x).det|) *
          (ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) *
            f (fun i : Fin N => r i.castSucc)) := by
  have hm : Measurable (fun u : Fin (N + 1) → ℝ => interlacingRoots y (normalizeGammaVector u)) :=
    (measurable_interlacingRoots N).comp (measurable_const.prodMk (measurable_normalizeGammaVector N))
  have hpdf : Measurable (fun u : Fin (N + 1) → ℝ =>
      ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j))) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_prod _ (fun j _ => (measurable_gammaPDFReal θ 1).comp (measurable_pi_apply j))
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter
      (fun j => measurableSet_lt measurable_const (measurable_pi_apply j))
  rw [dixonAndersonKernel_gamma_sampling]
  have htst : Measurable (fun x : Tuple N => f x.x) := hf.comp Tuple.measurable_x
  rw [lintegral_map htst hm]
  calc
    _ = ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j},
        f (interlacingRoots y (normalizeGammaVector u)).x ∂gammaVector N θ := by
      have hre : (gammaVector N θ).restrict
          {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j} = gammaVector N θ :=
        Measure.restrict_eq_self_of_ae_mem (gammaVector_ae_pos N hθ)
      exact (congrArg (fun μ : Measure (Fin (N + 1) → ℝ) =>
        ∫⁻ u, f (interlacingRoots y (normalizeGammaVector u)).x ∂μ) hre).symm
    _ = ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j},
        ENNReal.ofReal (∏ j, gammaPDFReal θ 1 (u j)) *
          f (interlacingRoots y (normalizeGammaVector u)).x := by
      rw [gammaVector_density N θ hθ]
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ hpdf (hf.comp (Tuple.measurable_x.comp hm)) hpos
    _ = _ := by
      rw [lintegral_gammaRootMap y hy]
      apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
      intro r hr
      dsimp only
      have he := gammaRootInverse_map y hy r hr
      have hx : (interlacingRoots y (normalizeGammaVector (gammaRootMap y.x r))).x =
          fun i : Fin N => r i.castSucc := by
        funext i
        have hh := congrFun he i.castSucc
        simpa only [gammaRootInverse, Fin.snoc_castSucc] using hh
      rw [hx]

end OV.Orbital


end WeylSourcePart62

/-! Source section: `OV/GammaRootFactorization.lean`. -/

/-! # Separation of the total-Gamma density from the root density -/

@[expose] public section WeylSourcePart63

open Matrix MeasureTheory ProbabilityTheory Finset

namespace OV.Orbital

noncomputable def residueDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
    (|(Matrix.vandermonde x).det| / |(Matrix.vandermonde y).det|) *
      ∏ j, ((∏ i, (y j - x i)) / topDeleteProduct y j) ^ (θ - 1)

/-- The exact scalar identity in the augmented substitution. The radial
factor is a normalized Gamma density of shape (N+1)*theta and rate one. -/
theorem gammaRoot_density_factorization {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    (r (Fin.last N) ^ N * |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
        |(Matrix.vandermonde y.x).det|) *
      (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) =
      gammaPDFReal ((N + 1 : ℝ) * θ) 1 (r (Fin.last N)) *
        residueDensityReal θ y.x (fun i => r i.castSucc) := by
  let t := r (Fin.last N)
  let d := residueWeights y (gammaRootTuple y r hr)
  have ht : 0 < t := hr.1
  have hd (j) : 0 < d j := residueWeights_pos hy (gammaRootTuple_strictInterlaces y r hr) j
  have hu (j) : 0 < gammaRootMap y.x r j := gammaRootMap_positive y hy r hr j
  have ha : 0 < (N + 1 : ℝ) * θ := mul_pos (by positivity) hθ
  have hp (j : Fin (N + 1)) : gammaPDFReal θ 1 (gammaRootMap y.x r j) =
      (Real.Gamma θ)⁻¹ * (t ^ (θ - 1) * (d j) ^ (θ - 1)) *
        Real.exp (-gammaRootMap y.x r j) := by
    rw [gammaPDFReal, ite_eq_left (hu j).le]
    simp only [Real.one_rpow, one_mul, one_div]
    congr 1
    rw [gammaRootMap_eq_residues y r hr, Real.mul_rpow ht.le (hd j).le]
  have hprod : (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) =
      (Real.Gamma θ)⁻¹ ^ (N + 1) * (t ^ (θ - 1)) ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) := by
    simp_rw [hp, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, gammaRootMap_sum y hy r hr]
    ring
  have hpow : t ^ N * (t ^ (θ - 1)) ^ (N + 1) = t ^ ((N + 1 : ℝ) * θ - 1) := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_natCast t N, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hres : (∏ j, ((∏ i : Fin N, (y.x j - r i.castSucc)) / topDeleteProduct y.x j) ^ (θ - 1)) =
      ∏ j, (d j) ^ (θ - 1) := by
    simp [d, residueWeights, rootPolynomial, gammaRootTuple, topDeleteProduct, Polynomial.eval_prod]
  rw [hprod, residueDensityReal, hres, gammaPDFReal, ite_eq_left ht.le]
  simp only [Real.one_rpow, one_mul]
  have hΓ : Real.Gamma ((N + 1 : ℝ) * θ) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have he : t ^ N * (t ^ (θ - 1)) ^ (N + 1) *
      (|(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
        |(Matrix.vandermonde y.x).det|) * (Real.Gamma θ)⁻¹ ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) =
      t ^ ((N + 1 : ℝ) * θ - 1) *
        (|(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
          |(Matrix.vandermonde y.x).det|) * (Real.Gamma θ)⁻¹ ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) := by rw [hpow]
  convert he using 1 <;> dsimp only [t] <;> simp only [inv_pow] <;>
    field_simp [hΓ, hΓθ]

end OV.Orbital


end WeylSourcePart63

/-! Source section: `OV/GammaRootSeparation.lean`. -/

/-! # Integrating out the total-Gamma coordinate -/

@[expose] public section WeylSourcePart64

open MeasureTheory Set
open scoped ENNReal

namespace OV.Orbital

def OpenGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i < y.x i.castSucc ∧ y.x i.succ < x i}

theorem isOpen_openGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : IsOpen (OpenGapCoordinates y) := by
  simp only [OpenGapCoordinates, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply i)))

theorem lintegral_gammaRootDomain_separated {N : ℕ} (y : Tuple (N + 1))
    (g : ℝ → ℝ≥0∞) (h : (Fin N → ℝ) → ℝ≥0∞) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ r in GammaRootDomain y, g (r (Fin.last N)) * h (fun i => r i.castSucc) =
      (∫⁻ t in Ioi (0 : ℝ), g t) * ∫⁻ x in OpenGapCoordinates y, h x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)
  have hl (p : ℝ × (Fin N → ℝ)) : e.symm p (Fin.last N) = p.1 := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  have hi (p : ℝ × (Fin N → ℝ)) (i : Fin N) : e.symm p i.castSucc = p.2 i := by
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [← lintegral_indicator (isOpen_gammaRootDomain y).measurableSet]
  rw [← hp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  have he : (fun p : ℝ × (Fin N → ℝ) =>
      (GammaRootDomain y).indicator
        (fun r => g (r (Fin.last N)) * h (fun i => r i.castSucc)) (e.symm p)) =
      fun p => (Ioi (0 : ℝ)).indicator g p.1 * (OpenGapCoordinates y).indicator h p.2 := by
    funext p
    have hc : (fun i : Fin N => e.symm p i.castSucc) = p.2 := funext (hi p)
    have hm : e.symm p ∈ GammaRootDomain y ↔ 0 < p.1 ∧ p.2 ∈ OpenGapCoordinates y := by
      simp only [GammaRootDomain, OpenGapCoordinates, mem_ofPred_eq, hl, hi]
    by_cases ht : 0 < p.1 <;> by_cases hx : p.2 ∈ OpenGapCoordinates y <;>
      simp [Set.indicator, hm, ht, hx, hl, hc]
  rw [he]
  change (∫⁻ p : ℝ × (Fin N → ℝ), (Ioi (0 : ℝ)).indicator g p.1 *
    (OpenGapCoordinates y).indicator h p.2 ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod_mul
    (hg.indicator (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).aemeasurable
    (hh.indicator (isOpen_openGapCoordinates y).measurableSet).aemeasurable,
    lintegral_indicator measurableSet_Ioi,
    lintegral_indicator (isOpen_openGapCoordinates y).measurableSet]

end OV.Orbital


end WeylSourcePart64

/-! Source section: `OV/DixonAndersonResidueDensity.lean`. -/

/-! # Density of the actual Dixon–Anderson kernel, in residue coordinates -/

@[expose] public section WeylSourcePart65

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem measurable_residueDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ) :
    Measurable (residueDensityReal θ y) := by
  have hv : Measurable (fun x : Fin N → ℝ => |(Matrix.vandermonde x).det|) := by
    simp_rw [abs_det_vandermonde]
    apply Finset.measurable_prod
    intro p _
    fun_prop
  unfold residueDensityReal
  apply Measurable.mul
  · exact measurable_const.mul (hv.div_const _)
  · apply Finset.measurable_prod
    intro j _
    fun_prop

theorem lintegral_gammaPDFReal_Ioi (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a 1 t) = 1 := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha (by norm_num)
  change (∫⁻ t in Ioi (0 : ℝ), gammaPDF a 1 t) = 1
  have he : gammaMeasure a 1 (Ioi 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp (gammaMeasure_ae_pos a)
  exact (withDensity_apply _ measurableSet_Ioi).symm.trans he

/-- Exact integration formula after integrating out the independent radial
Gamma factor. No density or consistency statement has been assumed. -/
theorem lintegral_dixonAndersonKernel_residues {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x.x ∂dixonAndersonKernel N θ hθ y =
      ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal (residueDensityReal θ y.x x) * f x := by
  rw [lintegral_dixonAndersonKernel_augmented θ hθ y hy f hf]
  calc
    _ = ∫⁻ r in GammaRootDomain y,
        ENNReal.ofReal (gammaPDFReal ((N + 1 : ℝ) * θ) 1 (r (Fin.last N))) *
          (ENNReal.ofReal (residueDensityReal θ y.x (fun i => r i.castSucc)) *
            f (fun i : Fin N => r i.castSucc)) := by
      apply setLIntegral_congr_fun (isOpen_gammaRootDomain y).measurableSet
      intro r hr
      dsimp only
      have ht : 0 < r (Fin.last N) := hr.1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), gammaRoot_density_factorization θ hθ y hy r hr,
        ENNReal.ofReal_mul (gammaPDFReal_nonneg (mul_pos (by positivity) hθ) (by norm_num) _), mul_assoc]
    _ = _ := by
      rw [lintegral_gammaRootDomain_separated y
        (fun t => ENNReal.ofReal (gammaPDFReal ((N + 1 : ℝ) * θ) 1 t))
        (fun x => ENNReal.ofReal (residueDensityReal θ y.x x) * f x)
        (measurable_gammaPDFReal _ _).ennreal_ofReal
        ((measurable_residueDensityReal θ y.x).ennreal_ofReal.mul hf),
        lintegral_gammaPDFReal_Ioi _ (mul_pos (by positivity) hθ), one_mul]

/-- Lebesgue density of the actual kernel on root coordinates. The open-gap
restriction has no hidden normalization factor or simplex volume factor. -/
theorem dixonAndersonKernel_density_residues {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ y).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict (OpenGapCoordinates y)).withDensity
        (fun x => ENNReal.ofReal (residueDensityReal θ y.x x)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf Tuple.measurable_x,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_residueDensityReal θ y.x).ennreal_ofReal hf]
  exact lintegral_dixonAndersonKernel_residues θ hθ y hy f hf

end OV.Orbital


end WeylSourcePart65

/-! Source section: `OV/ResidueProduct.lean`. -/

/-! # Rewriting the residue density in the standard Dixon–Anderson form -/

@[expose] public section WeylSourcePart66

open Matrix Polynomial Finset

namespace OV.Orbital

private theorem real_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))), ih]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem residueWeights_eq_abs_products {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : StrictInterlaces x y) (j : Fin (N + 1)) :
    residueWeights y x j = (∏ i, |y.x j - x.x i|) / |topDeleteProduct y.x j| := by
  calc
    _ = |residueWeights y x j| := (abs_of_pos (residueWeights_pos hy hx j)).symm
    _ = _ := by
      simp [residueWeights, rootPolynomial, Polynomial.eval_prod, abs_div,
        Finset.abs_prod, topDeleteProduct]

theorem prod_residueWeights_rpow {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : StrictInterlaces x y) (a : ℝ) :
    (∏ j, (residueWeights y x j) ^ a) =
      (∏ i, ∏ j, |x.x i - y.x j| ^ a) / |(Matrix.vandermonde y.x).det| ^ (2 * a) := by
  have hden : (∏ j, |topDeleteProduct y.x j|) = |(Matrix.vandermonde y.x).det| ^ 2 := by
    rw [← Finset.abs_prod, abs_prod_topDeleteProduct]
  simp_rw [residueWeights_eq_abs_products y hy x hx]
  simp_rw [Real.div_rpow (Finset.prod_nonneg (fun i _ => abs_nonneg _)) (abs_nonneg _),
    real_rpow_prod univ (fun i : Fin N => |y.x _ - x.x i|) (fun _ _ => abs_nonneg _) a]
  rw [Finset.prod_div_distrib, ← real_rpow_prod univ (fun j => |topDeleteProduct y.x j|)
    (fun _ _ => abs_nonneg _) a, hden, ← Real.rpow_natCast_mul (abs_nonneg _) 2 a]
  congr 1
  rw [Finset.prod_comm]
  simp_rw [abs_sub_comm]

noncomputable def dixonAndersonDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
    |(Matrix.vandermonde y).det| ^ (1 - 2 * θ) * |(Matrix.vandermonde x).det| *
      (∏ i, ∏ j, |x i - y j| ^ (θ - 1))

/-- This is exactly the Vandermonde / cross-distance expression in AN
Proposition 1.2, with the Gamma normalization and theta=beta/2 convention. -/
theorem residueDensityReal_eq_standard {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (x : Tuple N) (hx : StrictInterlaces x y) :
    residueDensityReal θ y.x x.x = dixonAndersonDensityReal θ y.x x.x := by
  have hv : 0 < |(Matrix.vandermonde y.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective)
  have he : |(Matrix.vandermonde y.x).det| ^ (1 - 2 * θ) =
      (|(Matrix.vandermonde y.x).det| * |(Matrix.vandermonde y.x).det| ^ (2 * (θ - 1)))⁻¹ := by
    calc
      _ = |(Matrix.vandermonde y.x).det| ^ (-(1 + 2 * (θ - 1))) := by congr 1; ring
      _ = (|(Matrix.vandermonde y.x).det| ^ (1 + 2 * (θ - 1)))⁻¹ := Real.rpow_neg hv.le _
      _ = _ := by rw [Real.rpow_add hv, Real.rpow_one]
  have hr : (∏ j, ((∏ i, (y.x j - x.x i)) / topDeleteProduct y.x j) ^ (θ - 1)) =
      ∏ j, (residueWeights y x j) ^ (θ - 1) := by
    simp [residueWeights, rootPolynomial, topDeleteProduct, Polynomial.eval_prod]
  rw [residueDensityReal, hr, prod_residueWeights_rpow y hy x hx,
    dixonAndersonDensityReal, he]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end OV.Orbital


end WeylSourcePart66

/-! Source section: `OV/DixonAndersonDensity.lean`. -/

/-! # AN Proposition 1.2: the density of the actual Dixon–Anderson kernel

The starting kernel is the normalized-independent-Gamma weighted-root law.
No density formula is supplied as an input. The proof includes the exact
Gamma constant, Vandermonde exponents, and null gap boundaries.
-/

@[expose] public section WeylSourcePart67

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

def ClosedGapCoordinates {N : ℕ} (y : Tuple (N + 1)) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i ≤ y.x i.castSucc ∧ y.x i.succ ≤ x i}

theorem antitone_of_closedGapCoordinates {N : ℕ} (y : Tuple (N + 1))
    (x : Fin N → ℝ) (hx : x ∈ ClosedGapCoordinates y) : Antitone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · subst j; exact le_rfl
  · have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
    exact ((hx j).1).trans ((y.ordered hm).trans (hx i).2)

/-- The absolute determinants in the implementation are exactly the positive
decreasing-chamber Vandermonde products used in AN equation (2). -/
theorem dixonAndersonDensityReal_eq_source {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (x : Fin N → ℝ) (hx : x ∈ ClosedGapCoordinates y) :
    dixonAndersonDensityReal θ y.x x =
      Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
        (∏ p ∈ OV.Ensembles.indexPairs (N + 1), (y.x p.1 - y.x p.2)) ^ (1 - 2 * θ) *
        (∏ p ∈ OV.Ensembles.indexPairs N, (x p.1 - x p.2)) *
        (∏ i, ∏ j, |x i - y.x j| ^ (θ - 1)) := by
  rw [dixonAndersonDensityReal, abs_det_vandermonde_of_antitone y.x y.ordered,
    abs_det_vandermonde_of_antitone x (antitone_of_closedGapCoordinates y x hx)]

theorem residueDensityReal_eq_standard_on_gaps {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (x : Fin N → ℝ) (hx : x ∈ OpenGapCoordinates y) :
    residueDensityReal θ y.x x = dixonAndersonDensityReal θ y.x x := by
  let r : Fin (N + 1) → ℝ := Fin.snoc x (1 : ℝ)
  have hr : r ∈ GammaRootDomain y := by
    constructor
    · simp [r]
    · intro i; simpa [r] using hx i
  have he := residueDensityReal_eq_standard θ y hy (gammaRootTuple y r hr)
    (gammaRootTuple_strictInterlaces y r hr)
  have hx' : (gammaRootTuple y r hr).x = x := by
    funext i
    simp [gammaRootTuple, r]
  rwa [hx'] at he

/-- The open and closed interlacing boxes differ by a Lebesgue-null boundary. -/
theorem open_closed_gap_restrict {N : ℕ} (y : Tuple (N + 1)) :
    (volume : Measure (Fin N → ℝ)).restrict (OpenGapCoordinates y) =
      (volume : Measure (Fin N → ℝ)).restrict (ClosedGapCoordinates y) := by
  apply Measure.restrict_congr_set
  have ho : OpenGapCoordinates y =
      Set.pi univ (fun i => Ioo (y.x i.succ) (y.x i.castSucc)) := by
    ext x
    simp [OpenGapCoordinates, Set.mem_pi, and_comm]
  have hc : ClosedGapCoordinates y =
      Icc (fun i : Fin N => y.x i.succ) (fun i => y.x i.castSucc) := by
    ext x
    simp [ClosedGapCoordinates, Set.mem_Icc, Pi.le_def, forall_and, and_comm]
  rw [ho, hc]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

/-- **AN Proposition 1.2**, with the exact normalization and the existing
Gamma-sampling kernel. The top row is strictly decreasing as in the source;
the general kernel remains defined at collisions. -/
theorem dixonAndersonKernel_density {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    (dixonAndersonKernel N θ hθ y).map Tuple.x =
      ((volume : Measure (Fin N → ℝ)).restrict (ClosedGapCoordinates y)).withDensity
        (fun x => ENNReal.ofReal (dixonAndersonDensityReal θ y.x x)) := by
  rw [dixonAndersonKernel_density_residues θ hθ y hy, ← open_closed_gap_restrict]
  apply withDensity_congr_ae
  apply (ae_restrict_iff' (isOpen_openGapCoordinates y).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun x hx => congrArg ENNReal.ofReal
    (residueDensityReal_eq_standard_on_gaps θ y hy x hx))

/-- The explicit Dixon–Anderson integral equals one, derived from the
probability kernel rather than taken as a Selberg-integral assumption. -/
theorem dixonAndersonDensity_normalized {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∫⁻ x in ClosedGapCoordinates y, ENNReal.ofReal (dixonAndersonDensityReal θ y.x x) = 1 := by
  have he := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) (dixonAndersonKernel_density θ hθ y hy)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at he
  exact he.symm.trans (by simp)

end OV.Orbital


end WeylSourcePart67
