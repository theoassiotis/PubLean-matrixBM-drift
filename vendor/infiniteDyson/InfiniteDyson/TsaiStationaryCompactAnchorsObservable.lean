module

public import InfiniteDyson.TsaiStationaryGapRows
public import InfiniteDyson.TsaiCommonBlockEvent
public import Mathlib.Topology.Order.IsLUB

/-! A measurable capped compact infimum, defined using a fixed countable
dense time set and identified with the actual infimum on continuous paths. -/
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace InfiniteDyson

def tsaiCompactTimeSet (T : Time) : Set (Icc (0 : Time) T) :=
  Classical.choose (TopologicalSpace.exists_countable_dense (Icc (0 : Time) T))

theorem tsaiCompactTimeSet_countable (T : Time) : (tsaiCompactTimeSet T).Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Icc (0 : Time) T))).1

theorem tsaiCompactTimeSet_dense (T : Time) : Dense (tsaiCompactTimeSet T) :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense (Icc (0 : Time) T))).2

/-- A globally measurable representative for the bounded actual compact minimum. -/
def tsaiCompactGapObservable {Ω : Type*} (Z : Particles Ω) (T : Time) (i : ℤ) (ω : Ω) : ℝ :=
  min 1 (⨅ t : tsaiCompactTimeSet T, Z i t.val.val ω)

theorem measurable_tsaiCompactGapObservable {Ω : Type*} [MeasurableSpace Ω]
    (Z : Particles Ω) (hZ : ∀ i t, Measurable (Z i t)) (T : Time) (i : ℤ) :
    Measurable (tsaiCompactGapObservable Z T i) := by
  letI := (tsaiCompactTimeSet_countable T).to_subtype
  exact measurable_const.min (Measurable.iInf fun t => hZ i t.val.val)

theorem tsaiCompactGapObservable_eq {Ω : Type*} (Z : Particles Ω) (T : Time)
    (i : ℤ) (ω : Ω) (hc : Continuous (fun t => Z i t ω)) :
    tsaiCompactGapObservable Z T i ω = min 1 (gapPrefixInf (fun t => Z i t ω) 0 T) := by
  unfold tsaiCompactGapObservable gapPrefixInf
  congr 1
  have he : (⨅ t : tsaiCompactTimeSet T, Z i t.val.val ω) =
      ⨅ t : Icc (0 : Time) T, Z i t.val ω := by
    simpa only [Function.comp_def] using
      (tsaiCompactTimeSet_dense T).ciInf' (hc.comp continuous_subtype_val)
  rw [he]
  rw [← sInf_range]
  congr 1
  ext y
  simp only [mem_range, mem_image, Subtype.exists, exists_prop]

theorem gapPrefixInf_pos_of_continuous {L : Time → ℝ} (hc : Continuous L)
    (hp : ∀ t, 0 < L t) (T : Time) : 0 < gapPrefixInf L 0 T := by
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_sInf_image_eq
    (nonempty_Icc.mpr (show (0 : Time) ≤ T from zero_le)) hc.continuousOn
  change 0 < sInf (L '' Icc 0 T)
  rw [he]
  exact hp t

theorem tsaiCompactGapObservable_pos {Ω : Type*} (Z : Particles Ω) (T : Time)
    (i : ℤ) (ω : Ω) (hc : Continuous (fun t => Z i t ω))
    (hp : ∀ t, 0 < Z i t ω) : 0 < tsaiCompactGapObservable Z T i ω := by
  rw [tsaiCompactGapObservable_eq Z T i ω hc]
  exact lt_min (by norm_num) (gapPrefixInf_pos_of_continuous hc hp T)

theorem TsaiStationaryGapRow.compactGapObservable
    {Z : Particles TsaiBrownianSample} (hZ : TsaiStationaryGapRow Z) (T : Time) :
    ∀ k : ℤ, ∀ᵐ ω ∂tsaiBrownianProduct, ∀ i,
      tsaiCompactGapObservable Z T i (tsaiBrownianShift k ω) =
        tsaiCompactGapObservable Z T (i+k) ω := by
  intro k
  filter_upwards [hZ k] with ω hω
  intro i
  unfold tsaiCompactGapObservable
  simp_rw [hω]

end InfiniteDyson
