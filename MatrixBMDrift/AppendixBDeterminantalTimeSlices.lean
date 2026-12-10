module

public import MatrixBMDrift.AppendixBDeterminantalIntegrability

/-!
# Actual strictly chronological fixed-size generating determinants

This is the continuous determinant-generating identity behind the fixed-size,
deterministic strict-start case of Appendix B (arXiv:2107.05028v2, p.38).
All scalar and full-chain integrability is proved. The remaining step to an
Appendix-B determinantal point-process conclusion is identifying every factorial
moment density with determinants of one common extended correlation kernel.
That correlation identification is not asserted by this module.

The schedule consists of strictly positive increments and hence strictly
increasing positive observation times. The deterministic time-zero row is not
included as a random Lebesgue-density slice; repeated observation times are not
asserted as separate labelled levels.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MatrixBMDrift.AppendixB

/-- Positive increments give genuinely distinct chronological observation times. -/
theorem observationTime_strictMono (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) :
    StrictMono (observationTime dt) := by
  apply strictMono_nat_of_lt_succ
  intro m
  exact lt_add_of_pos_right _ (hdt m)

/-- Every labelled observation is at a strictly positive time. -/
theorem observationTime_succ_pos (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (m : ℕ) :
    0 < observationTime dt (m+1) := by
  simpa only [observationTime] using observationTime_strictMono dt hdt (Nat.zero_lt_succ m)

/-- The actual natural-history law has a finite determinant generating formula,
for all bounded measurable scalar row factors and every finite time schedule.
No Eynard--Mehta or scalar-integrability input remains. -/
theorem timeSliceLaw_product_generating_determinant {n : ℕ}
    (P : Measure (EnsemblePath n)) (Q : MarkovSemigroup (Row n))
    (hP : HasMarkovLaw P observe Q) (D : DiffusionFamily) (rate x : Row n)
    (hD : ∀ j, D.IsAdmissibleAt (rate j)) (hr : ∀ j, 0 ≤ rate j)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a) (hx : x ∈ orderedIn D.interval n)
    (hinit : ∀ᵐ w ∂P, observe 0 w = x)
    (hH : ∀ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0)
    (hp : ∀ a, Measurable (Function.uncurry (D.p (dt a))))
    (hq : ∀ a, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt a))))
    (hDensity : ∀ y ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
        (generalConditionedDensity D.eigenfunction D.p rate t y))
    (g : ℕ → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ a v, ‖g a v‖ ≤ C) (m : ℕ) :
    (∫ z, rowObservableProduct g m z ∂P.map (timeSliceObservation dt m)) =
      (Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) /
        determinantH D.eigenfunction rate x) *
      terminalDeterminant (backwardColumns D.interval D.p dt g m
        (fun i => D.eigenfunction (rate i))) x :=
  timeSliceLaw_integral_rowObservableProduct P Q hP D rate x dt hdt hx hinit hH hq hDensity
    g hg C hC hgb m
    (backwardScalarIntegrable_eigenfunctions D rate hD hr dt hdt g hp hg C hC hgb m)

/-- The actual eternally conditioned independent law, from one prescribed strict
interior row, has the same genuine continuous generating determinant. -/
theorem conditioned_timeSliceLaw_product_generating_determinant {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ orderedIn D.interval n)
    (Q : MarkovSemigroup (Row n))
    (hMarkov : HasMarkovLaw
      (ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)) observe Q)
    (hDensity : ∀ y ∈ orderedIn D.interval n, ∀ t : Time, 0 < t →
      HasDensityOn (Q.kernel t y) volume (orderedIn D.interval n)
        (generalConditionedDensity D.eigenfunction D.p rate t y))
    (hH : ∀ y ∈ orderedIn D.interval n, determinantH D.eigenfunction rate y ≠ 0)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (hp : ∀ a, Measurable (Function.uncurry (D.p (dt a))))
    (hq : ∀ a, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt a))))
    (g : ℕ → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ a v, ‖g a v‖ ≤ C) (m : ℕ) :
    (∫ z, rowObservableProduct g m z
      ∂(ProbabilityTheory.cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)).map (timeSliceObservation dt m)) =
      (Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) /
        determinantH D.eigenfunction rate x) *
      terminalDeterminant (backwardColumns D.interval D.p dt g m
        (fun i => D.eigenfunction (rate i))) x := by
  have hinit : ∀ᵐ w ∂ProbabilityTheory.cond
      (independentLaw (fun i => D.paths (rate i)) x) (noCollision D.interval), observe 0 w = x :=
    (independentLaw_ae_start hD hr hx.1).filter_mono cond_absolutelyContinuous.ae_le
  exact timeSliceLaw_product_generating_determinant _ Q hMarkov D rate x
    (fun i => hD.2 _ (hr i)) hr dt hdt hx hinit hH hp hq hDensity g hg C hC hgb m

end MatrixBMDrift.AppendixB
