module

public import MatrixBMDrift.WishartGaussianColumn

/-! The actual matrix Gaussian splits into its preceding columns and one
independent final column, in the `finSumFinEquiv` append convention. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace MatrixBMDrift

/-- Append one complex column and put the columns in `Fin (n+1)` order. -/
def appendWishartColumn {k n : ℕ} (A : CMatrix k n) (v : CMatrix k 1) : CMatrix k (n+1) :=
  (Matrix.fromCols A v).reindex (Equiv.refl _) finSumFinEquiv

@[simp] theorem appendWishartColumn_castSucc {k n : ℕ}
    (A : CMatrix k n) (v : CMatrix k 1) (i : Fin k) (j : Fin n) :
    appendWishartColumn A v i j.castSucc = A i j := by
  simp [appendWishartColumn, Matrix.reindex_apply, Matrix.submatrix_apply]

@[simp] theorem appendWishartColumn_last {k n : ℕ}
    (A : CMatrix k n) (v : CMatrix k 1) (i : Fin k) :
    appendWishartColumn A v i (Fin.last n) = v i 0 := by
  simp [appendWishartColumn, Matrix.reindex_apply, Matrix.submatrix_apply]

@[fun_prop] theorem measurable_appendWishartColumn (k n : ℕ) :
    Measurable (fun p : CMatrix k n × CMatrix k 1 => appendWishartColumn p.1 p.2) := by
  apply Measurable.of_eval_matrix
  intro i j
  unfold appendWishartColumn
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  cases finSumFinEquiv.symm j <;> simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr] <;> fun_prop

private def appendRealCoordinateEquiv (k n : ℕ) :
    (((Fin k × Fin n) × Bool) ⊕ ((Fin k × Fin 1) × Bool)) ≃
      ((Fin k × Fin (n+1)) × Bool) :=
  (Equiv.sumProdDistrib (Fin k × Fin n) (Fin k × Fin 1) Bool).symm |>.trans
    ((Equiv.prodCongr (Equiv.prodSumDistrib (Fin k) (Fin n) (Fin 1)).symm
      (Equiv.refl Bool)).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin k)) finSumFinEquiv)
        (Equiv.refl Bool)))

/-- The matrix Gaussian is the pushforward of the product of the preceding
matrix law and the independent new-column law under actual column append. -/
theorem matrixGaussian_appendColumn (k n : ℕ) (t : Time) :
    ((matrixGaussian k n t).prod (matrixGaussian k 1 t)).map
      (fun p => appendWishartColumn p.1 p.2) = matrixGaussian k (n+1) t := by
  let I := (Fin k × Fin n) × Bool
  let J := (Fin k × Fin 1) × Bool
  let K := (Fin k × Fin (n+1)) × Bool
  let e := appendRealCoordinateEquiv k n
  let merge := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : K => ℝ) e
  let join := merge.trans reindex
  have hjoin : MeasurePreserving join
      ((Measure.pi (fun _ : I => gaussianReal 0 t)).prod
        (Measure.pi (fun _ : J => gaussianReal 0 t)))
      (Measure.pi (fun _ : K => gaussianReal 0 t)) :=
    (measurePreserving_piCongrLeft (fun _ : K => gaussianReal 0 t) e).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => gaussianReal 0 t))
  have hread (p : (I → ℝ) × (J → ℝ)) (q : I ⊕ J) :
      join p (e q) = Sum.elim p.1 p.2 q := by
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : K => ℝ) e (merge p) q
  have hl (p : (I → ℝ) × (J → ℝ)) (i : Fin k) (j : Fin n) (b : Bool) :
      join p ((i, finSumFinEquiv (Sum.inl j)), b) = p.1 ((i,j),b) := by
    exact hread p (Sum.inl ((i,j),b))
  have hr (p : (I → ℝ) × (J → ℝ)) (i : Fin k) (j : Fin 1) (b : Bool) :
      join p ((i, finSumFinEquiv (Sum.inr j)), b) = p.2 ((i,j),b) := by
    exact hread p (Sum.inr ((i,j),b))
  have hcomp : (fun p : (I → ℝ) × (J → ℝ) =>
      appendWishartColumn (complexCoordinates p.1) (complexCoordinates p.2)) =
      complexCoordinates ∘ join := by
    funext p
    ext i j
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective j
    cases q with
    | inl q => simp only [appendWishartColumn, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
        Function.comp_apply, complexCoordinates, Matrix.of_apply, hl]
    | inr q => simp only [appendWishartColumn, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Matrix.fromCols_apply_inr,
        Function.comp_apply, complexCoordinates, Matrix.of_apply, hr]
  rw [matrixGaussian, matrixGaussian,
    Measure.map_prod_map _ _ measurable_complexCoordinates measurable_complexCoordinates,
    Measure.map_map (measurable_appendWishartColumn k n) (by fun_prop)]
  change ((Measure.pi (fun _ : I => gaussianReal 0 t)).prod
    (Measure.pi (fun _ : J => gaussianReal 0 t))).map
      (fun p => appendWishartColumn (complexCoordinates p.1) (complexCoordinates p.2)) = _
  rw [hcomp, ← Measure.map_map measurable_complexCoordinates join.measurable, hjoin.map_eq]
  rfl

/-- The preceding columns of a matrix in the `Fin (n+1)` convention. -/
def precedingWishartColumns {k n : ℕ} (M : CMatrix k (n+1)) : CMatrix k n :=
  M.submatrix id Fin.castSucc

/-- The last column, retained as a one-column matrix. -/
def lastWishartColumn {k n : ℕ} (M : CMatrix k (n+1)) : CMatrix k 1 :=
  M.submatrix id (fun _ => Fin.last n)

@[simp] theorem precedingWishartColumns_append {k n : ℕ}
    (A : CMatrix k n) (v : CMatrix k 1) :
    precedingWishartColumns (appendWishartColumn A v) = A := by
  ext i j
  exact appendWishartColumn_castSucc A v i j

@[simp] theorem lastWishartColumn_append {k n : ℕ}
    (A : CMatrix k n) (v : CMatrix k 1) :
    lastWishartColumn (appendWishartColumn A v) = v := by
  ext i j
  change appendWishartColumn A v i (Fin.last n) = v i j
  rw [appendWishartColumn_last]
  exact congrArg (v i) (Subsingleton.elim _ _)

@[simp] theorem appendWishartColumn_extract {k n : ℕ} (M : CMatrix k (n+1)) :
    appendWishartColumn (precedingWishartColumns M) (lastWishartColumn M) = M := by
  ext i j
  refine Fin.lastCases ?_ (fun q => ?_) j
  · rw [appendWishartColumn_last]
    rfl
  · rw [appendWishartColumn_castSucc]
    rfl

@[fun_prop] theorem measurable_precedingWishartColumns (k n : ℕ) :
    Measurable (@precedingWishartColumns k n) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact Matrix.measurable_apply

@[fun_prop] theorem measurable_lastWishartColumn (k n : ℕ) :
    Measurable (@lastWishartColumn k n) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact Matrix.measurable_apply

/-- Extracting the first `n` and the final column gives the actual product law. -/
theorem matrixGaussian_splitColumns (k n : ℕ) (t : Time) :
    (matrixGaussian k (n+1) t).map
      (fun M => (precedingWishartColumns M, lastWishartColumn M)) =
        (matrixGaussian k n t).prod (matrixGaussian k 1 t) := by
  rw [← matrixGaussian_appendColumn k n t,
    Measure.map_map (by fun_prop) (measurable_appendWishartColumn k n)]
  have he : (fun M : CMatrix k (n+1) =>
      (precedingWishartColumns M, lastWishartColumn M)) ∘
      (fun p : CMatrix k n × CMatrix k 1 => appendWishartColumn p.1 p.2) = id := by
    funext p
    simp
  rw [he, Measure.map_id]

/-- Expanded form of the append law, exposing the exact matrix reindexing. -/
theorem matrixGaussian_fromCols_reindex (k n : ℕ) (t : Time) :
    ((matrixGaussian k n t).prod (matrixGaussian k 1 t)).map
      (fun p => (Matrix.fromCols p.1 p.2).reindex (Equiv.refl _) finSumFinEquiv) =
        matrixGaussian k (n+1) t := matrixGaussian_appendColumn k n t

end MatrixBMDrift
