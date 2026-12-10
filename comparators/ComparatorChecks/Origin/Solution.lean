module

public import ComparatorChecks.Origin.Definitions
public import MatrixBMDrift.Section5BesqArrayOriginRightEdge

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic InterlacingDiffusions.Multilevel
open PositiveTimePathLaw

namespace MatrixBMDrift.ComparatorOrigin

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The benchmark's standalone predicate and the audited receiving record
have the same eight fields. Both directions use those fields verbatim. -/
private theorem originSDER_iff {n : ℕ} (δ : ℝ) (μ : ClosedChamber n)
    (Q : Measure C(Time,BesqArrayJointRecord n)) :
    MatrixBMDrift.IsBesqOriginArraySDER δ μ Q ↔ OriginSDER δ μ Q := by
  constructor <;> intro h <;> cases h <;> constructor <;> assumption

/-- Type corresponding to `MatrixBMDrift.exists_besq_array_origin_sder`. -/
theorem besq_origin_reflected_law
    (j : ℕ) (δ : ℝ) (hδ : 2 ≤ δ) (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val) :
    ∃ (P : Measure C(Time,HalfArray (j+1)))
      (A : ∀ a : PositiveTime, BesqGibbsArrayTail (Nat.succ_pos j) δ μ a)
      (R : ∀ a : PositiveTime, BesqGibbsArraySample (j+1) → C(Time,BesqArrayJointRecord (j+1)))
      (Q : Measure C(Time,BesqArrayJointRecord (j+1))),
      IsProbabilityMeasure P ∧ OriginSDER δ μ Q ∧
      Q.map besqArrayPositionRecord=P ∧
      (∀ a : PositiveTime, P.map (fun p => p a.val)=besqZeroEntranceGibbs (Nat.succ_pos j) δ μ a.val) ∧
      (∀ a, Measurable (R a)) ∧
      (∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
        R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω) ∧
      (∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) := by
  simpa only [originSDER_iff] using MatrixBMDrift.exists_besq_array_origin_sder j δ hδ μ hμ

/-- Type corresponding to `MatrixBMDrift.exists_besq_origin_rightEdge_maximum_law`. -/
theorem remark513_besq_origin_edge (j : ℕ) (δ : ℝ) (hδ : 2≤δ)
    (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    {S : Set (Row (j+1))} {K : Kernel S C(Time,Row (j+1))} {H : MarkovSemigroup (Row (j+1))}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K H)
    (hH : HasInteriorDensity H (driftSpectralDensity (δ/2-1) μ.val)) :
    ∃ Q : Measure C(Time,BesqArrayJointRecord (j+1)), OriginSDER δ μ Q ∧
      Q.map (fun p => (⟨fun z : BesqArrayJointRecord (j+1) =>
        section5RightEdge z.1 (topLevel (Nat.succ_pos j)),
        (continuous_apply (topLevel (Nat.succ_pos j))).comp
          (continuous_section5RightEdge.comp continuous_fst)⟩ : C(BesqArrayJointRecord (j+1),ℝ)).comp p) =
        (origin.punctured.map origin.attach).map (fun p =>
          (⟨section5RowMaximum (Nat.succ_pos j),continuous_section5RowMaximum (Nat.succ_pos j)⟩ :
            C(Row (j+1),ℝ)).comp p) := by
  simpa only [originSDER_iff] using
    MatrixBMDrift.exists_besq_origin_rightEdge_maximum_law j δ hδ μ hμ origin hH

end MatrixBMDrift.ComparatorOrigin
