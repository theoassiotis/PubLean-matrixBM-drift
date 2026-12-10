module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Normalized Haar probability on the actual matrix unitary groups

The topology and Borel structure are inherited from the matrix entries.
Compactness follows from closedness and the unit bound on every entry.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped Matrix

namespace MatrixBMDrift
noncomputable section

instance secondCountableTopology_matrixUnitaryGroup (n : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact (Topology.IsEmbedding.subtypeVal (p := fun U : Matrix (Fin n) (Fin n) ℂ =>
    U ∈ Matrix.unitaryGroup (Fin n) ℂ)).secondCountableTopology

instance compactSpace_matrixUnitaryGroup (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hcompact : IsCompact (Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 1))
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isClosed_unitary (R := Matrix (Fin n) (Fin n) ℂ)
  apply hcompact.of_isClosed_subset hclosed
  intro U hU i hi j hj
  simpa only [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hU i j

/-- Haar measure normalized by the whole compact unitary group. -/
def unitaryHaar (n : ℕ) : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
  haarMeasure ⊤
deriving Measure.IsHaarMeasure

instance unitaryHaar_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (unitaryHaar n) :=
  IsProbabilityMeasure.mk haarMeasure_self

instance unitaryHaar_isMulRightInvariant (n : ℕ) :
    (unitaryHaar n).IsMulRightInvariant where
  map_mul_right_eq_self U := by
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem measurePreserving_unitaryHaar_mul_left (n : ℕ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun V => U * V) (unitaryHaar n) (unitaryHaar n) :=
  measurePreserving_mul_left (unitaryHaar n) U

theorem measurePreserving_unitaryHaar_mul_right (n : ℕ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun V => V * U) (unitaryHaar n) (unitaryHaar n) :=
  measurePreserving_mul_right (unitaryHaar n) U

/-- Independent normalized Haar unitary matrices of two sizes. -/
def unitaryHaarPair (k n : ℕ) :
    Measure (Matrix.unitaryGroup (Fin k) ℂ × Matrix.unitaryGroup (Fin n) ℂ) :=
  (unitaryHaar k).prod (unitaryHaar n)
deriving IsProbabilityMeasure, Measure.IsMulLeftInvariant, Measure.IsMulRightInvariant

theorem measurePreserving_unitaryHaarPair_mul_left (k n : ℕ)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun p => (U * p.1, V * p.2))
      (unitaryHaarPair k n) (unitaryHaarPair k n) :=
  (measurePreserving_unitaryHaar_mul_left k U).prod
    (measurePreserving_unitaryHaar_mul_left n V)

theorem measurePreserving_unitaryHaarPair_mul_right (k n : ℕ)
    (U : Matrix.unitaryGroup (Fin k) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun p => (p.1 * U, p.2 * V))
      (unitaryHaarPair k n) (unitaryHaarPair k n) :=
  (measurePreserving_unitaryHaar_mul_right k U).prod
    (measurePreserving_unitaryHaar_mul_right n V)

/-- Independent left and right translations in both unitary factors. -/
theorem measurePreserving_unitaryHaarPair_translate (k n : ℕ)
    (U₁ U₂ : Matrix.unitaryGroup (Fin k) ℂ)
    (V₁ V₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun p => (U₁ * p.1 * U₂, V₁ * p.2 * V₂))
      (unitaryHaarPair k n) (unitaryHaarPair k n) :=
  (measurePreserving_unitaryHaarPair_mul_right k n U₂ V₂).comp
    (measurePreserving_unitaryHaarPair_mul_left k n U₁ V₁)

/-- Left multiplication does not change an arbitrary Haar integral. -/
theorem integral_unitaryHaar_mul_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → E) :
    (∫ V, f (U * V) ∂unitaryHaar n) = ∫ V, f V ∂unitaryHaar n :=
  integral_mul_left_eq_self f U

/-- Right multiplication does not change an arbitrary Haar integral. -/
theorem integral_unitaryHaar_mul_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : Matrix.unitaryGroup (Fin n) ℂ → E) :
    (∫ V, f (V * U) ∂unitaryHaar n) = ∫ V, f V ∂unitaryHaar n :=
  integral_mul_right_eq_self f U


instance unitaryHaar_isInvInvariant (n : ℕ) :
    (unitaryHaar n).IsInvInvariant where
  inv_eq_self := by
    have : IsProbabilityMeasure (unitaryHaar n).inv :=
      inferInstanceAs (IsProbabilityMeasure ((unitaryHaar n).map Inv.inv))
    have : IsHaarMeasure (unitaryHaar n).inv :=
      isHaarMeasure_of_isCompact_nonempty_interior
        (unitaryHaar n).inv Set.univ isCompact_univ (by simp) (by simp) (by simp)
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem measurePreserving_unitaryHaar_inv (n : ℕ) :
    MeasurePreserving Inv.inv (unitaryHaar n) (unitaryHaar n) :=
  measurePreserving_inv (unitaryHaar n)

theorem measurePreserving_unitaryHaarPair_inv (k n : ℕ) :
    MeasurePreserving (fun p => (p.1⁻¹, p.2⁻¹))
      (unitaryHaarPair k n) (unitaryHaarPair k n) :=
  (measurePreserving_unitaryHaar_inv k).prod (measurePreserving_unitaryHaar_inv n)


end
end MatrixBMDrift
