module
public import MatrixBMDrift.Section5BesqArrayOriginJointLaw
public import MatrixBMDrift.Section5BesqArrayOriginLaw

/-! Actual positive Gibbs tails with joint continuous positions/pushes/driver
records and exact centered whole-record compatibility. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw PositiveTimePathLaw
namespace MatrixBMDrift

structure BesqGibbsArrayJointTail {n : ℕ} (hn : 0<n) (δ : ℝ) (μ : ClosedChamber n)
    (a : PositiveTime) where
  tail : BesqGibbsArrayTail hn δ μ a
  record : BesqGibbsArraySample n → C(Time,BesqArrayJointRecord n)
  measurable_record : Measurable record
  record_ae : ∀ᵐ ω ∂tail.measure, ∀ t,
    record ω t=besqArrayJointValue tail.position tail.driver tail.lowerPush tail.upperPush t ω

theorem nonempty_besqGibbsArrayJointTail {n : ℕ} (hn : 0<n)
    (δ : ℝ) (hδ : 2≤δ) (μ : ClosedChamber n) (hμ : StrictMono μ.val) (a : PositiveTime) :
    Nonempty (BesqGibbsArrayJointTail hn δ μ a) := by
  obtain ⟨A⟩ := nonempty_besqGibbsArrayTail hn δ hδ μ hμ a
  obtain ⟨R,hRm,hR⟩ := A.reflected.exists_jointRecord
  exact ⟨⟨A,R,hRm,hR⟩⟩

/-- The position projection of the joint record retains the original
continuous position law exactly. -/
def besqArrayPositionRecord {T : Type*} [TopologicalSpace T] {n : ℕ}
    (p : C(T,BesqArrayJointRecord n)) : C(T,HalfArray n) :=
  (⟨Prod.fst,continuous_fst⟩ : C(BesqArrayJointRecord n,HalfArray n)).comp p

@[fun_prop] theorem measurable_besqArrayPositionRecord {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [SecondCountableTopology T] {n : ℕ} :
    Measurable (besqArrayPositionRecord (T := T) (n := n)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t).fst

theorem BesqGibbsArrayJointTail.position_law {n : ℕ} {hn : 0<n} {δ : ℝ} {μ : ClosedChamber n}
    {a : PositiveTime} (A : BesqGibbsArrayJointTail hn δ μ a) :
    (A.tail.measure.map A.record).map besqArrayPositionRecord=A.tail.measure.map A.tail.path := by
  rw [Measure.map_map measurable_besqArrayPositionRecord A.measurable_record]
  apply Measure.map_congr
  filter_upwards [A.record_ae,A.tail.path_ae] with ω hr hp
  apply ContinuousMap.ext
  intro t
  exact (congrArg Prod.fst (hr t)).trans (hp t).symm

/-- Deterministic-time restart of actual equations plus cross-basis joint
uniqueness gives exact centered compatibility of every positive Gibbs tail. -/
theorem BesqGibbsArrayJointTail.centered_shift_law {n : ℕ} {hn : 0<n}
    {δ : ℝ} (hδ : 2≤δ) {μ : ClosedChamber n} (hμ : StrictMono μ.val)
    {a b : PositiveTime} (hab : a.val≤b.val)
    (A : BesqGibbsArrayJointTail hn δ μ a) (B : BesqGibbsArrayJointTail hn δ μ b) :
    (A.tail.measure.map A.record).map (shiftCentered (b.val-a.val))=B.tail.measure.map B.record := by
  let η := wideBesqZeroEntranceMeasure (δ/2-1) μ a.val
  have hν : 0≤δ/2-1 := by linarith
  letI : IsProbabilityMeasure η := isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ a.val a.property
  letI : IsProbabilityMeasure A.tail.measure := A.tail.reflected.1
  obtain ⟨Q,hQ,_,_⟩ := lemma59_besq_zero_entrance δ hδ μ hμ
  have hη : η (positiveChamber n)ᶜ=0 :=
    ((wideBesq_zero_entrance_of_mass hν μ hμ Q hQ
      (isProbabilityMeasure_wideBesqZeroEntranceMeasure hν μ hμ)) a.val a.property).2.1
  obtain ⟨Y,L,U,R,h0,hRef,hRm,hR,hLaw⟩ :=
    A.tail.reflected.besq_deterministicRestart_jointRecord hn δ hδ μ hμ η hη A.tail.initial_law
      (b.val-a.val) A.measurable_record A.record_ae
  rw [hLaw]
  apply wideBesq_supplied_array_jointContinuousLaw_eq hn δ hδ μ hRef B.tail.reflected ?_ hRm B.measurable_record hR B.record_ae
  rw [h0,B.tail.initial_law,
    proposition57_besq_zero hn δ hδ μ hμ A.tail.measure A.tail.position A.tail.driver
      A.tail.lowerPush A.tail.upperPush a.val (b.val-a.val) a.property A.tail.initial_law A.tail.reflected,
    add_tsub_cancel_of_le hab]
  rfl

end MatrixBMDrift
