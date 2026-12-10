module

public import MatrixBMDrift.Section5BesqArrayOriginJointSDER
public import MatrixBMDrift.Section5RightEdge

/-! The right-edge maximum identity from Remark 5.13 at the BESQ origin. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open PositiveTimePathLaw
namespace MatrixBMDrift

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

/-- The law of each positive position tail already fixes the position law
of the full continuous array, irrespective of the Brownian basis used to
construct the tails. -/
theorem besq_origin_position_law_unique_of_actual_tails {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n)
    (P P' : Measure C(Time,HalfArray n)) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A B : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (hP : ∀ a : PositiveTime, P.map (restrict a ∘ puncture)=(A a).measure.map (A a).path)
    (hP' : ∀ a : PositiveTime, P'.map (restrict a ∘ puncture)=(B a).measure.map (B a).path) : P=P' := by
  apply (measurableEmbedding_besqOrigin_puncture n).map_injective
  let : IsProbabilityMeasure (P.map puncture) :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P'.map puncture) :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  apply measure_eq_of_restrict_eq besqJointRestartTime
    InterlacingDiffusions.Reflection.initialContactTime_tendsto besqJointRestartTime_pos
  intro k
  let a : PositiveTime := ⟨besqJointRestartTime k,besqJointRestartTime_pos k⟩
  rw [Measure.map_map (measurable_restrict a) measurable_puncture,
    Measure.map_map (measurable_restrict a) measurable_puncture,hP a,hP' a]
  exact wideBesq_supplied_array_continuousPathLaw_eq hn δ hδ μ (A a).reflected (B a).reflected
    ((A a).initial_law.trans (B a).initial_law.symm)
    (A a).measurable_path (B a).measurable_path (A a).path_ae (B a).path_ae

/-- From the actual centered joint restarts, the full top projection of
the origin array has the law of the original conditioned origin process. -/
theorem besq_origin_joint_top_path_law {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {H : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K H)
    (hH : HasInteriorDensity H (driftSpectralDensity (δ/2-1) μ.val))
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (Q : Measure C(Time,BesqArrayJointRecord n)) [IsProbabilityMeasure Q]
    (hTail : ∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) :
    Q.map (fun p => (topRowContinuousMap hn).comp (besqArrayPositionRecord p)) =
      origin.punctured.map origin.attach := by
  obtain ⟨P,B,hP,_,hPTail,_,hTop⟩ := exists_besq_halfArray_origin_actual_tails hn δ hδ μ hμ origin hH
  let M := Q.map besqArrayPositionRecord
  let : IsProbabilityMeasure P := hP
  let : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_besqArrayPositionRecord.aemeasurable).mpr inferInstance
  have hM (a : PositiveTime) : M.map (restrict a ∘ puncture) = (A a).measure.map (A a).path := by
    have hm := (measurable_restrict a).comp (measurable_puncture (E := HalfArray n))
    have he : (restrict a ∘ puncture) ∘ besqArrayPositionRecord =
        besqArrayPositionRecord ∘ (shiftCentered a.val : C(Time,BesqArrayJointRecord n) → _) := by
      funext p
      apply ContinuousMap.ext
      intro t
      rfl
    rw [Measure.map_map hm measurable_besqArrayPositionRecord,he,
      ← Measure.map_map measurable_besqArrayPositionRecord (measurable_shiftCentered a.val),hTail a]
    exact (BesqGibbsArrayJointTail.position_law (⟨A a,R a,hRm a,hR a⟩ : BesqGibbsArrayJointTail hn δ μ a))
  have hEq := besq_origin_position_law_unique_of_actual_tails hn δ hδ μ M P A B hM hPTail
  have hTopM : Measurable fun q : C(Time,HalfArray n) => (topRowContinuousMap hn).comp q :=
    ((topRowContinuousMap hn).continuous_postcomp (X := Time)).measurable
  rw [← hTop,← hEq,Measure.map_map hTopM measurable_besqArrayPositionRecord]
  rfl

/-- Remark 5.13 for the BESQ origin. The final coordinate of the right edge
and the maximum of the conditioned top row agree as whole continuous paths. -/
theorem remark513_besq_origin_rightEdge {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val)
    {S : Set (Row n)} {K : Kernel S C(Time,Row n)} {H : MarkovSemigroup (Row n)}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K H)
    (hH : HasInteriorDensity H (driftSpectralDensity (δ/2-1) μ.val))
    (A : ∀ a : PositiveTime, BesqGibbsArrayTail hn δ μ a)
    (R : ∀ a : PositiveTime, BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n))
    (hRm : ∀ a, Measurable (R a))
    (hR : ∀ a, ∀ᵐ ω ∂(A a).measure, ∀ t,
      R a ω t=besqArrayJointValue (A a).position (A a).driver (A a).lowerPush (A a).upperPush t ω)
    (Q : Measure C(Time,BesqArrayJointRecord n)) (hSDER : IsBesqOriginArraySDER δ μ Q)
    (hTail : ∀ a : PositiveTime, Q.map (shiftCentered a.val)=(A a).measure.map (R a)) :
    Q.map (fun p => (⟨fun z : BesqArrayJointRecord n => section5RightEdge z.1 (topLevel hn),
        (continuous_apply (topLevel hn)).comp (continuous_section5RightEdge.comp continuous_fst)⟩ :
          C(BesqArrayJointRecord n,ℝ)).comp p) =
      (origin.punctured.map origin.attach).map (fun p =>
        (⟨section5RowMaximum hn,continuous_section5RowMaximum hn⟩ : C(Row n,ℝ)).comp p) := by
  let : IsProbabilityMeasure Q := hSDER.probability
  rw [← besq_origin_joint_top_path_law hn δ hδ μ hμ origin hH A R hRm hR Q hTail]
  let maxMap : C(Row n,ℝ) := ⟨section5RowMaximum hn,continuous_section5RowMaximum hn⟩
  have hm := (maxMap.continuous_postcomp (X := Time)).measurable
  have ht := ((topRowContinuousMap hn).continuous_postcomp (X := Time)).measurable.comp
    measurable_besqArrayPositionRecord
  change _ = (Q.map ((topRowContinuousMap hn).comp ∘ besqArrayPositionRecord)).map maxMap.comp
  rw [Measure.map_map hm ht]
  apply Measure.map_congr
  filter_upwards [hSDER.initial,hSDER.geometry] with p hp hg
  apply ContinuousMap.ext
  intro t
  change section5RightEdge (p t).1 (topLevel hn)=section5RowMaximum hn (topRow hn (p t).1)
  by_cases ht : 0 < t
  · exact section5RightEdge_top_eq_maximum hn (hg ⟨t,ht⟩)
  · have hz := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst t
    rw [hp]
    exact (section5RightEdge_top hn 0).trans (section5RowMaximum_eq_last hn (by
      intro i j _
      rfl)).symm

/-- The BESQ origin construction realizes the edge identity on the full
joint reflected law, with the original conditioned process on the other side. -/
theorem exists_besq_origin_rightEdge_maximum_law (j : ℕ) (δ : ℝ) (hδ : 2≤δ)
    (μ : ClosedChamber (j+1)) (hμ : StrictMono μ.val)
    {S : Set (Row (j+1))} {K : Kernel S C(Time,Row (j+1))} {H : MarkovSemigroup (Row (j+1))}
    (origin : BesqOriginalOriginPathLaw (δ/2-1) μ S K H)
    (hH : HasInteriorDensity H (driftSpectralDensity (δ/2-1) μ.val)) :
    ∃ Q : Measure C(Time,BesqArrayJointRecord (j+1)), IsBesqOriginArraySDER δ μ Q ∧
      Q.map (fun p => (⟨fun z : BesqArrayJointRecord (j+1) =>
        section5RightEdge z.1 (topLevel (Nat.succ_pos j)),
        (continuous_apply (topLevel (Nat.succ_pos j))).comp
          (continuous_section5RightEdge.comp continuous_fst)⟩ : C(BesqArrayJointRecord (j+1),ℝ)).comp p) =
        (origin.punctured.map origin.attach).map (fun p =>
          (⟨section5RowMaximum (Nat.succ_pos j),continuous_section5RowMaximum (Nat.succ_pos j)⟩ :
            C(Row (j+1),ℝ)).comp p) := by
  obtain ⟨P,A,R,Q,_,hSDER,_,_,hRm,hR,hTail⟩ := exists_besq_array_origin_sder j δ hδ μ hμ
  exact ⟨Q,hSDER,remark513_besq_origin_rightEdge (Nat.succ_pos j) δ hδ μ hμ origin hH A R hRm hR Q hSDER hTail⟩

end MatrixBMDrift
