module
public import MatrixBMDrift.Section4LocalTimeArrayLimitUpper

/-! # Physical coefficient hypotheses for the actual array curvature bridge -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped Topology NNReal ENNReal
namespace MatrixBMDrift

/-- Original admissibility discharges all coefficient continuity and
nonnegativity inputs of the supplied-array half-curvature limits. -/
theorem DiffusionFamily.IsAdmissible.localTimeArray_coefficients
    {D : DiffusionFamily} (hD : D.IsAdmissible) (hI : D.interval = Ioi 0)
    {n : ℕ} (rate : Row n) (hr : ∀ i, 0 ≤ rate i) :
    ContinuousOn D.a (Ioi 0) ∧
      (∀ k : Level n, ContinuousOn (levelDrift D.a D.b D.eigenfunction rate k) (Ioi 0)) ∧
      ∀ z > 0, 0 ≤ D.a z := by
  refine ⟨hI ▸ hD.1.2.1.continuousOn, ?_, ?_⟩
  · intro k
    unfold levelDrift
    split_ifs with hk hp
    · exact hI ▸ (hD.1.wideDrift_contDiffOn (hD.2 _ (hr ⟨_,hk⟩)) (hr ⟨_,hk⟩)).continuousOn
    · exact hI ▸ (hD.1.dualWideDrift_contDiffOn (hD.2 _ (hr ⟨_,hk⟩)) (hr ⟨_,hk⟩)).continuousOn
    · exact continuousOn_const
  · intro z hz
    exact (hD.1.2.2.2 z (hI ▸ hz)).le

end MatrixBMDrift
