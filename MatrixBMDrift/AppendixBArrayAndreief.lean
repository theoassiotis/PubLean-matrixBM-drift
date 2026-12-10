module

public import MatrixBMDrift.AppendixBArrayLinks
public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import DetStructures.EynardMehta.Bordered

/-! Continuous ordered Andréief with an actual last virtual row. This is the
analytic unequal-width contraction missing from the finite counting version.
Its hypotheses are scalar L¹ products, not a determinant integral identity. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Classical
namespace MatrixBMDrift.AppendixB

open DetStructures.EynardMehta

private theorem virtual_andreief_expansion {n : ℕ}
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ)
    (v : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    (Matrix.of (fun i j=>f i (x j))).det *
      (borderRow (Matrix.of (fun i j=>g j (x i))) v).det =
    ∑ j : Fin (n+1), ((-1 : ℝ)^(n+j.val)*v j) *
      ((Matrix.of (fun i j=>f i (x j))).det *
        (Matrix.of (fun a b : Fin n=>g (j.succAbove a) (x b))).det) := by
  rw [det_borderRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hm : ((Matrix.of (fun i j=>g j (x i))).submatrix id j.succAbove).transpose =
      Matrix.of (fun a b : Fin n=>g (j.succAbove a) (x b)) := rfl
  rw [←hm,Matrix.det_transpose]
  ring

/-- Scalar pairwise L¹ bounds imply ordered integrability of the actual
unequal-width bordered determinant product. -/
theorem integrableOn_ordered_virtual_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u=>f i u*g j u) μ) :
    IntegrableOn (fun x : Fin n → ℝ => (Matrix.of (fun i j=>f i (x j))).det *
      (borderRow (Matrix.of (fun i j=>g j (x i))) v).det)
      (InterlacingDiffusions.strictChamber n) (Measure.pi (fun _ : Fin n=>μ)) := by
  simp_rw [virtual_andreief_expansion]
  apply integrable_finsetSum
  intro j _
  exact (InterlacingDiffusions.integrableOn_ordered_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))).const_mul _

/-- Continuous bordered Andréief on the ordered chamber. The virtual last row
is retained unchanged and the chamber factorial cancels exactly. -/
theorem integral_ordered_virtual_andreief {n : ℕ} (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ]
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u=>f i u*g j u) μ) :
    (∫ x : Fin n → ℝ in InterlacingDiffusions.strictChamber n,
      (Matrix.of (fun i j=>f i (x j))).det *
        (borderRow (Matrix.of (fun i j=>g j (x i))) v).det
      ∂Measure.pi (fun _ : Fin n=>μ)) =
      (borderRow (Matrix.of (fun i j=>∫ u,f i u*g j u ∂μ)) v).det := by
  simp_rw [virtual_andreief_expansion]
  rw [integral_finsetSum _ (fun j _=>(InterlacingDiffusions.integrableOn_ordered_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))).const_mul _),det_borderRow]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,InterlacingDiffusions.integral_ordered_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))]
  rfl


/-- Full-product bordered Andréief integrability for arbitrary sigma-finite
scalar measures, including the Lebesgue-plus-Dirac measures used for marks. -/
theorem integrable_virtual_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u=>f i u*g j u) μ) :
    Integrable (fun x : Fin n → ℝ => (Matrix.of (fun i j=>f i (x j))).det *
      (borderRow (Matrix.of (fun i j=>g j (x i))) v).det)
      (Measure.pi (fun _ : Fin n=>μ)) := by
  simp_rw [virtual_andreief_expansion]
  apply integrable_finsetSum
  intro j _
  exact (InterlacingDiffusions.integrable_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))).const_mul _

/-- Arbitrary-measure continuous bordered Andréief. Exactly one factorial
occurs on the full labelled product; the virtual row contributes no additional
normalization. Scalar atoms, and therefore genuine observation marks, are allowed. -/
theorem integral_virtual_andreief {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin n → ℝ → ℝ) (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ)
    (hfg : ∀ i j, Integrable (fun u=>f i u*g j u) μ) :
    (∫ x : Fin n → ℝ, (Matrix.of (fun i j=>f i (x j))).det *
      (borderRow (Matrix.of (fun i j=>g j (x i))) v).det
      ∂Measure.pi (fun _ : Fin n=>μ)) =
      (n.factorial : ℝ)*(borderRow (Matrix.of (fun i j=>∫ u,f i u*g j u ∂μ)) v).det := by
  simp_rw [virtual_andreief_expansion]
  rw [integral_finsetSum _ (fun j _=>(InterlacingDiffusions.integrable_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))).const_mul _),
    det_borderRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,InterlacingDiffusions.integral_andreief μ f
    (fun i=>g (j.succAbove i)) (fun i k=>hfg i (j.succAbove k))]
  change _ = (n.factorial : ℝ)*(((-1:ℝ)^(n+j.val)*v j)*
    (Matrix.of (fun i l : Fin n=>∫ u,f i u*g (j.succAbove l) u ∂μ)).det)
  ring

/-- The unequal Appendix-B matrix is literally a bordered transition with
its exact real kernel and the actual virtual value one. -/
theorem arrayWeightedUnequalMatrix_eq_borderRow {n : ℕ} (w : ℝ→ℝ)
    (y : Row n) (z : Row (n+1)) :
    arrayWeightedUnequalMatrix w y z =
      borderRow (Matrix.of (fun i j=>w (y i)*(if y i<z j then -1 else 0))) (fun _=>1) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [arrayWeightedUnequalMatrix,arrayUnequalMatrix]
  | cast i => simp [arrayWeightedUnequalMatrix,arrayUnequalMatrix]


/-- Exact reference-measure identity between a positive ordered row and a
positive scalar product restricted to the ordinary ordered chamber. -/
theorem positiveChamber_measure_eq_ordered_positive_product (n : ℕ) :
    (volume : Measure (Row n)).restrict (positiveChamber n) =
      (Measure.pi (fun _ : Fin n=>(volume : Measure ℝ).restrict (Set.Ioi 0))).restrict
        (InterlacingDiffusions.strictChamber n) := by
  rw [←Measure.restrict_pi_pi,←volume_pi,
    Measure.restrict_restrict (InterlacingDiffusions.measurableSet_strictChamber n)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff,Set.mem_univ_pi,Set.mem_Ioi,InterlacingDiffusions.strictChamber,
    positiveChamber,orderedIn,Set.mem_ofPred_eq]
  exact and_comm

/-- The continuous contraction with the exact unequal Appendix-B transition,
including its negative real threshold kernel, actual positive row reference,
and literal last virtual row one. -/
theorem integral_positive_arrayWeightedUnequal {n : ℕ}
    (f : Fin n → ℝ→ℝ) (w : ℝ→ℝ) (z : Row (n+1))
    (hfg : ∀ i j, Integrable (fun u=>f i u*(w u*(if u<z j then -1 else 0)))
      ((volume : Measure ℝ).restrict (Set.Ioi 0))) :
    (∫ x in positiveChamber n, (Matrix.of (fun i j=>f i (x j))).det *
      (arrayWeightedUnequalMatrix w x z).det) =
      (borderRow (Matrix.of (fun i j=>∫ u in Set.Ioi (0:ℝ),
        f i u*(w u*(if u<z j then -1 else 0)))) (fun _=>1)).det := by
  have h := integral_ordered_virtual_andreief ((volume : Measure ℝ).restrict (Set.Ioi 0)) f
    (fun j u=>w u*(if u<z j then -1 else 0)) (fun _=>1) hfg
  change (∫ x : Row n, _ ∂(Measure.pi
    (fun _ : Fin n=>(volume : Measure ℝ).restrict (Set.Ioi 0))).restrict
      (InterlacingDiffusions.strictChamber n)) = _ at h
  rw [←positiveChamber_measure_eq_ordered_positive_product n] at h
  simpa only [arrayWeightedUnequalMatrix_eq_borderRow] using h

end MatrixBMDrift.AppendixB
