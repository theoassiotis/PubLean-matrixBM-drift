module

public import MatrixBMDrift.AppendixBTimeSlicesDensity
public import MatrixBMDrift.ConditionedSpectral

/-!
# Measured fixed-size determinant generating identities

Appendix B, arXiv:2107.05028v2, p.38. These are actual Lebesgue integral
identities. The scalar pair-integrability requirements are explicit; no
Eynard--Mehta correlation identity is assumed. Observation increments are
strictly positive in the stochastic density consumer.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- A product of scalar row observables over the actual labelled observation rows. -/
def rowObservableProduct {n : ℕ} (g : ℕ → ℝ → ℝ) : (m : ℕ) → SliceState n m → ℝ
  | 0, _ => 1
  | m + 1, z => rowObservableProduct g m z.1 * ∏ j : Fin n, g m (z.2 j)

/-- The recursive observable is the literal product over all time-particle slots. -/
theorem rowObservableProduct_eq_prod {n : ℕ} (g : ℕ → ℝ → ℝ)
    (m : ℕ) (z : SliceState n m) :
    rowObservableProduct g m z =
      ∏ a : Fin m, ∏ j : Fin n, g a.val (rowAt m z a j) := by
  induction m with
  | zero => simp [rowObservableProduct]
  | succ m ih =>
    obtain ⟨z, y⟩ := z
    change rowObservableProduct g m z * _ = _
    rw [ih z, Fin.prod_univ_castSucc]
    simp only [rowAt, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

/-- Terminal determinant with column-functions indexed by the fixed particle count. -/
def terminalDeterminant {n : ℕ} (φ : Fin n → ℝ → ℝ) (y : Row n) : ℝ :=
  (Matrix.of fun i j : Fin n => φ i (y j)).det

/-- The literal determinant-chain integrand including its multiplicative row observables. -/
def determinantChainIntegrand {n : ℕ} (p : Time → ℝ → ℝ → ℝ)
    (x : Row n) (dt : ℕ → Time) (g : ℕ → ℝ → ℝ)
    (φ : Fin n → ℝ → ℝ) (m : ℕ) (z : SliceState n m) : ℝ :=
  scalarDeterminantProduct p x dt m z * rowObservableProduct g m z *
    terminalDeterminant φ (lastRow x m z)

/-- Scalar weighted propagation of the terminal columns, with Lebesgue measure on the interval. -/
def weightedColumnStep {n : ℕ} (I : Set ℝ) (p : Time → ℝ → ℝ → ℝ)
    (dt : ℕ → Time) (g : ℕ → ℝ → ℝ) (a : ℕ) (φ : Fin n → ℝ → ℝ) :
    Fin n → ℝ → ℝ :=
  fun j u => ∫ v in I, p (dt a) u v * (g a v * φ j v)

/-- Successive backward scalar convolutions, retaining the source's actual elapsed times. -/
def backwardColumns {n : ℕ} (I : Set ℝ) (p : Time → ℝ → ℝ → ℝ)
    (dt : ℕ → Time) (g : ℕ → ℝ → ℝ) : (m : ℕ) →
      (Fin n → ℝ → ℝ) → Fin n → ℝ → ℝ
  | 0, φ => φ
  | m + 1, φ => backwardColumns I p dt g m (weightedColumnStep I p dt g m φ)

/-- The precise scalar integrability required by successive measurable Andréief.
This condition contains no determinant evaluation or correlation assertion. -/
def BackwardScalarIntegrable {n : ℕ} (I : Set ℝ) (p : Time → ℝ → ℝ → ℝ)
    (dt : ℕ → Time) (g : ℕ → ℝ → ℝ) : (m : ℕ) → (Fin n → ℝ → ℝ) → Prop
  | 0, _ => True
  | m + 1, φ =>
      (∀ u ∈ I, ∀ j, Integrable (fun v => p (dt m) u v * (g m v * φ j v))
        (volume.restrict I)) ∧
      BackwardScalarIntegrable I p dt g m (weightedColumnStep I p dt g m φ)

/-- A scalar row multiplier is absorbed into the terminal determinant without any factorial. -/
theorem terminalDeterminant_mul_rowProduct {n : ℕ}
    (φ : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (y : Row n) :
    terminalDeterminant φ y * (∏ j : Fin n, g (y j)) =
      terminalDeterminant (fun i v => g v * φ i v) y := by
  unfold terminalDeterminant
  rw [show (Matrix.of fun i j : Fin n => g (y j) * φ i (y j)) =
      Matrix.of (fun i j : Fin n => g (y j) * (Matrix.of fun i j : Fin n => φ i (y j)) i j) by rfl]
  rw [Matrix.det_mul_row, mul_comm]

/-- Measured weighted Andréief on the literal source chamber, with exact normalization. -/
theorem integral_ordered_weighted_determinants {n : ℕ}
    (I : Set ℝ) (p : ℝ → ℝ → ℝ) (u : Row n)
    (φ : Fin n → ℝ → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i j, Integrable (fun v => p (u i) v * (g v * φ j v)) (volume.restrict I)) :
    (∫ y in orderedIn I n,
      (Matrix.of fun i j : Fin n => p (u i) (y j)).det *
        (∏ j : Fin n, g (y j)) * terminalDeterminant φ y) =
      terminalDeterminant (fun j a => ∫ v in I, p a v * (g v * φ j v)) u := by
  have he := InterlacingDiffusions.integral_ordered_andreief (volume.restrict I)
    (fun i v => p (u i) v) (fun j v => g v * φ j v) hint
  have hm : (Measure.pi (fun _ : Fin n => volume.restrict I)).restrict
      (InterlacingDiffusions.strictChamber n) = (volume : Measure (Row n)).restrict (orderedIn I n) :=
    restrict_pi_orderedIn I n
  rw [hm] at he
  change (∫ y in orderedIn I n, _ * terminalDeterminant (fun j v => g v * φ j v) y) = _ at he
  have hfun (y : Row n) :
      (Matrix.of fun i j : Fin n => p (u i) (y j)).det *
        (∏ j : Fin n, g (y j)) * terminalDeterminant φ y =
      (Matrix.of fun i j : Fin n => p (u i) (y j)).det *
        terminalDeterminant (fun j v => g v * φ j v) y := by
    rw [← terminalDeterminant_mul_rowProduct]
    ring
  simp_rw [hfun]
  rw [he]
  exact Matrix.det_transpose _ |>.symm

/-- Integrating the last labelled row is one genuine scalar convolution step. -/
theorem integral_last_determinantChainIntegrand {n : ℕ}
    (I : Set ℝ) (p : Time → ℝ → ℝ → ℝ) (x : Row n) (dt : ℕ → Time)
    (g : ℕ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (m : ℕ) (z : SliceState n m)
    (hz : ∀ i, lastRow x m z i ∈ I)
    (hint : ∀ u ∈ I, ∀ j, Integrable
      (fun v => p (dt m) u v * (g m v * φ j v)) (volume.restrict I)) :
    (∫ y in orderedIn I n, determinantChainIntegrand p x dt g φ (m+1) (z,y)) =
      determinantChainIntegrand p x dt g (weightedColumnStep I p dt g m φ) m z := by
  have he := integral_ordered_weighted_determinants I (p (dt m)) (lastRow x m z) φ (g m)
    (fun i j => hint _ (hz i) j)
  have hfun (y : Row n) : determinantChainIntegrand p x dt g φ (m+1) (z,y) =
      (scalarDeterminantProduct p x dt m z * rowObservableProduct g m z) *
        ((Matrix.of fun i j : Fin n => p (dt m) (lastRow x m z i) (y j)).det *
          (∏ j : Fin n, g m (y j)) * terminalDeterminant φ y) := by
    simp only [determinantChainIntegrand, scalarDeterminantProduct, rowObservableProduct, lastRow]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, he]
  rfl

/-- Fixed-size multitime continuous generating determinant. The reference measure
is the actual product of ordered chamber Lebesgue measures used by the path FDD.
All interchange requirements are stated as integrability, never as Eynard--Mehta conclusions. -/
theorem integral_determinantChainIntegrand {n : ℕ}
    (I : Set ℝ) (hI : MeasurableSet I) (p : Time → ℝ → ℝ → ℝ)
    (x : Row n) (hx : x ∈ orderedIn I n) (dt : ℕ → Time) (g : ℕ → ℝ → ℝ)
    (m : ℕ) (φ : Fin n → ℝ → ℝ)
    (hint : Integrable (determinantChainIntegrand p x dt g φ m)
      (timeSliceReference (orderedIn I n) m))
    (hscalar : BackwardScalarIntegrable I p dt g m φ) :
    (∫ z, determinantChainIntegrand p x dt g φ m z
      ∂timeSliceReference (orderedIn I n) m) =
        terminalDeterminant (backwardColumns I p dt g m φ) x := by
  induction m generalizing φ with
  | zero => simp [timeSliceReference, determinantChainIntegrand, scalarDeterminantProduct,
      rowObservableProduct, lastRow, backwardColumns]
  | succ m ih =>
    have hC : MeasurableSet (orderedIn I n) := by
      have hcoords : MeasurableSet {y : Row n | ∀ i, y i ∈ I} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => hI.preimage (measurable_pi_apply i)
      have hstrict : MeasurableSet {y : Row n | StrictMono y} := by
        simp only [StrictMono, Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
      exact hcoords.inter hstrict
    have he : ∀ᵐ z ∂timeSliceReference (orderedIn I n) m,
        (∫ y in orderedIn I n, determinantChainIntegrand p x dt g φ (m+1) (z,y)) =
          determinantChainIntegrand p x dt g (weightedColumnStep I p dt g m φ) m z := by
      filter_upwards [timeSliceReference_ae_rowsIn hC x hx m] with z hz
      exact integral_last_determinantChainIntegrand I p x dt g φ m z
        (lastRow_mem_of_rowsIn hz).1 hscalar.1
    have hnew : Integrable
        (determinantChainIntegrand p x dt g (weightedColumnStep I p dt g m φ) m)
        (timeSliceReference (orderedIn I n) m) := hint.integral_prod_left.congr he
    change (∫ z, determinantChainIntegrand p x dt g φ (m+1) z
      ∂(timeSliceReference (orderedIn I n) m).prod (volume.restrict (orderedIn I n))) = _
    rw [integral_prod _ hint, integral_congr_ae he]
    exact ih _ hnew hscalar.2

end MatrixBMDrift.AppendixB
