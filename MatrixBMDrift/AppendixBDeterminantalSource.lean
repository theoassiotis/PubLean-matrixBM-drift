module

public import MatrixBMDrift.AppendixBDeterminantalVersions

/-! Source-hypothesis generating identities for arbitrary finite strictly
positive observation increments. The mixed-time common-kernel factorial
identification is not asserted here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory ProbabilityTheory InfiniteDyson
open scoped BigOperators ENNReal

namespace MatrixBMDrift.AppendixB

/-- The actual conditioned independent path law satisfies the measured
finite determinant generating identity for every finite observation schedule.
Section 3 supplies the Markov law, transition density and positive normalizer. -/
theorem conditioned_timeSliceLaw_product_generating_determinant_of_admissible {n : ℕ}
    (D : DiffusionFamily) (rate x : Row n) (hD : D.IsAdmissible)
    (hAO : D.AsymptoticallyOrdered) (hstrict : StrictMono rate)
    (hr : ∀ i, 0 ≤ rate i) (hx : x ∈ orderedIn D.interval n)
    (dt : ℕ → Time) (hdt : ∀ a, 0 < dt a)
    (hp : ∀ a, Measurable (Function.uncurry (D.p (dt a))))
    (hq : ∀ a, Measurable (Function.uncurry
      (generalConditionedDensity D.eigenfunction D.p rate (dt a))))
    (g : ℕ → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ a v, ‖g a v‖ ≤ C) (m : ℕ) :
    (∫ z, rowObservableProduct g m z
      ∂(cond (independentLaw (fun i => D.paths (rate i)) x)
        (noCollision D.interval)).map (timeSliceObservation dt m)) =
      (Real.exp (-(∑ i : Fin n, rate i) * (observationTime dt m : ℝ)) /
        determinantH D.eigenfunction rate x) *
      terminalDeterminant (backwardColumns D.interval D.p dt g m
        (fun i => D.eigenfunction (rate i))) x := by
  obtain ⟨Q, hQ, hden⟩ := section3 n D rate hD hAO hstrict hr
  exact conditioned_timeSliceLaw_product_generating_determinant D rate x hD hr hx Q
    (hQ x hx).2.2 hden (fun y hy => ne_of_gt (hQ y hy).1) dt hdt hp hq g hg C hC hgb m

end MatrixBMDrift.AppendixB
