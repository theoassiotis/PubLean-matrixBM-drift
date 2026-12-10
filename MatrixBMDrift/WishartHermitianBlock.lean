module

public import MatrixBMDrift.WishartHermitianBlockCoordinates
public import MatrixBMDrift.WishartOffDiagonalDensity

/-! The Hermitian block chart in the single-column matrix coordinates used
by the Wishart off-diagonal density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory OV.MatrixModel
open scoped ENNReal

namespace MatrixBMDrift

instance complexColumnLebesgue_sigmaFinite (n : ℕ) : SigmaFinite (complexColumnLebesgue n) :=
  (columnEntryEquiv n).sigmaFinite_map

/-- The Hermitian block chart with its upper-right column represented as a
single-column matrix, matching the off-diagonal density reference. -/
def wishartHermitianColumnBlockEquiv (n : ℕ) :
    (Hermitian n × (CMatrix n 1 × ℝ)) ≃ᵐ Hermitian (n+1) :=
  ((MeasurableEquiv.refl (Hermitian n)).prodCongr
    ((columnEntryEquiv n).symm.prodCongr (MeasurableEquiv.refl ℝ))).trans
      (wishartHermitianBlockEquiv n)

theorem wishartHermitianColumnBlockEquiv_apply (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) :
    wishartHermitianColumnBlockEquiv n (X, (b,c)) =
      wishartHermitianBlockEquiv n (X, ((fun i => b i 0),c)) := rfl

@[simp] theorem wishartHermitianColumnBlockEquiv_topLeft (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) (i j : Fin n) :
    (wishartHermitianColumnBlockEquiv n (X, (b,c))).val i.castSucc j.castSucc = X.val i j :=
  wishartHermitianBlockEquiv_topLeft n X _ c i j

@[simp] theorem wishartHermitianColumnBlockEquiv_topRight (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) (i : Fin n) :
    (wishartHermitianColumnBlockEquiv n (X, (b,c))).val i.castSucc (Fin.last n) = b i 0 :=
  wishartHermitianBlockEquiv_topRight n X _ c i

@[simp] theorem wishartHermitianColumnBlockEquiv_bottomLeft (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) (j : Fin n) :
    (wishartHermitianColumnBlockEquiv n (X, (b,c))).val (Fin.last n) j.castSucc = bᴴ 0 j :=
  wishartHermitianBlockEquiv_bottomLeft n X _ c j

@[simp] theorem wishartHermitianColumnBlockEquiv_bottomRight (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) :
    (wishartHermitianColumnBlockEquiv n (X, (b,c))).val (Fin.last n) (Fin.last n) = (c : ℂ) :=
  wishartHermitianBlockEquiv_bottomRight n X _ c

/-- Reindexing by the canonical final-index split gives the literal block
matrix with lower-left block `bᴴ` and real final diagonal. -/
theorem wishartHermitianColumnBlockEquiv_fromBlocks (n : ℕ) (X : Hermitian n)
    (b : CMatrix n 1) (c : ℝ) :
    (wishartHermitianColumnBlockEquiv n (X, (b,c))).val.submatrix
      (finSumFinEquiv : Fin n ⊕ Fin 1 → Fin (n+1)) finSumFinEquiv =
      Matrix.fromBlocks X.val b bᴴ (fun _ _ : Fin 1 => (c : ℂ)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact wishartHermitianColumnBlockEquiv_topLeft n X b c i j
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact wishartHermitianColumnBlockEquiv_topRight n X b c i
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact wishartHermitianColumnBlockEquiv_bottomLeft n X b c j
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact wishartHermitianColumnBlockEquiv_bottomRight n X b c

theorem wishartHermitianColumnBlockEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (wishartHermitianColumnBlockEquiv n)
      ((hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ)))
      (hermitianLebesgue (n+1)) := by
  have hcol : MeasurePreserving (columnEntryEquiv n)
      (volume : Measure (Fin n → ℂ)) (complexColumnLebesgue n) :=
    ⟨(columnEntryEquiv n).measurable, rfl⟩
  exact (wishartHermitianBlockEquiv_measurePreserving n).comp
    ((MeasurePreserving.id (hermitianLebesgue n)).prod
      ((hcol.symm (columnEntryEquiv n)).prod (MeasurePreserving.id (volume : Measure ℝ))))

/-- The exact factor-one coordinate law for adjoining one Hermitian row and
column, in the Lebesgue references of the Wishart induction. -/
theorem hermitianLebesgue_map_wishartHermitianColumnBlockEquiv (n : ℕ) :
    ((hermitianLebesgue n).prod ((complexColumnLebesgue n).prod (volume : Measure ℝ))).map
      (wishartHermitianColumnBlockEquiv n) = hermitianLebesgue (n+1) :=
  (wishartHermitianColumnBlockEquiv_measurePreserving n).map_eq

end MatrixBMDrift
