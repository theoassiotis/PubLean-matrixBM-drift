module

public import InfiniteDyson.RestartNaturalEncodingSectors

/-! General natural encodings, with arbitrary particle multiplicities,
for Assiotis–Li, arXiv:2609.26386v1, Definition 6.1 and Proposition 6.4. -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace InfiniteDyson
noncomputable section

private theorem restrict_Ioi_split {μ : Measure ℝ} {b : ℝ} (hb : 0 < b)
    (hcut : μ {b} = 0) :
    μ.restrict (Ioi 0) = μ.restrict (Ioo 0 b) + μ.restrict (Ioi b) := by
  have he : Ioi (0:ℝ) = Ioo 0 b ∪ Ici b := by ext x; simp only [mem_univ, mem_union, mem_singleton_iff, mem_Ioi, mem_Iio]; grind
  have hd : Disjoint (Ioo (0:ℝ) b) (Ici b) := by
    rw [disjoint_left]; intro x hx hy; exact not_lt_of_ge hy hx.2
  rw [he, Measure.restrict_union hd measurableSet_Ici]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ x ∂μ, x ≠ b from by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_eq_eq_singleton] using hcut] with x hx
  simp only [mem_Ici, mem_Ioi]
  apply propext
  constructor
  · intro h; exact lt_of_le_of_ne h (Ne.symm hx)
  · exact le_of_lt

private theorem measure_split_zero (μ : Measure ℝ) :
    μ = μ {0} • Measure.dirac 0 + μ.restrict (Ioi 0) + μ.restrict (Iio 0) := by
  have he : (univ : Set ℝ) = ({0} ∪ Ioi 0) ∪ Iio 0 := by ext x; simp only [mem_univ, mem_union, mem_singleton_iff, mem_Ioi, mem_Iio]; grind
  have hd : Disjoint ({0} ∪ Ioi (0:ℝ)) (Iio 0) := by
    rw [disjoint_left]; intro x hx hy; simp only [mem_union, mem_singleton_iff, mem_Ioi] at hx
    change x < 0 at hy
    rcases hx with rfl | hx <;> linarith
  have hd' : Disjoint ({0}:Set ℝ) (Ioi 0) := by simp
  calc
    μ = μ.restrict univ := (Measure.restrict_univ).symm
    _ = _ := by rw [he, Measure.restrict_union hd measurableSet_Iio,
      Measure.restrict_union hd' measurableSet_Ioi, Measure.restrict_singleton]

private theorem map_neg_map_neg (μ : Measure ℝ) :
    (μ.map (fun x => -x)).map (fun x => -x) = μ := by
  rw [Measure.map_map measurable_neg measurable_neg]
  change μ.map (fun x => - -x) = μ
  simp only [neg_neg]
  change μ.map id = μ
  exact Measure.map_id

private theorem map_neg_restrict_positive (μ : Measure ℝ) (b : ℝ) :
    ((μ.map (fun x => -x)).restrict (Ioi b)).map (fun x => -x) = μ.restrict (Iio (-b)) := by
  rw [Measure.restrict_map measurable_neg measurableSet_Ioi, map_neg_map_neg]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioi, mem_Iio]
  constructor <;> intro h <;> linarith

private theorem map_neg_restrict_inner (μ : Measure ℝ) (b : ℝ) :
    ((μ.map (fun x => -x)).restrict (Ioo 0 b)).map (fun x => -x) = μ.restrict (Ioo (-b) 0) := by
  rw [Measure.restrict_map measurable_neg measurableSet_Ioo, map_neg_map_neg]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem positive_sector_square_le (ξ : Configuration) {b : ℝ} (hb : 0 < b) :
    (∫⁻ x, ENNReal.ofReal (x⁻¹ ^ 2) ∂(ξ.mass.restrict (Ioi b))) ≤ squareTail ξ b := by
  unfold squareTail
  simp only [inv_pow]
  apply lintegral_mono_set
  intro x hx
  change b < |x|
  rw [abs_of_pos (hb.trans hx)]
  exact hx

private theorem squareTail_map_neg (ξ : Configuration) (b : ℝ) :
    squareTail (ξ.mapHomeomorph (Homeomorph.neg ℝ)) b = squareTail ξ b := by
  simp only [squareTail_eq_lintegral_weight, Configuration.mapHomeomorph_mass]
  change (∫⁻ x, squareTailWeight b x ∂ξ.mass.map (fun x => -x)) = _
  rw [lintegral_map (show Measurable (squareTailWeight b) from
    ((measurable_id.pow_const 2).inv.ennreal_ofReal).indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)) measurable_neg]
  apply lintegral_congr
  intro x
  by_cases hx : b < |x| <;> simp [squareTailWeight, hx, abs_neg]

/-- Every admissible cutoff and finite square tail admit the exact root
encoding. No simplicity, infinitude, or symmetry premise is needed. -/
theorem Configuration.exists_rootEncoding_of_cutoff_squareTail {ξ : Configuration} {b : ℝ}
    (hcut : ξ.Cutoff b) (hs : squareTail ξ b < ⊤) :
    ∃ v : ExtendedInitial b, v.rootMeasure = ξ.mass ∧ v.gamma2 = 0 := by
  classical
  let η := ξ.mapHomeomorph (Homeomorph.neg ℝ)
  have hη : η.mass = ξ.mass.map (fun x => -x) := rfl
  have hsη : squareTail η b < ⊤ := by rw [squareTail_map_neg]; exact hs
  obtain ⟨pt, hpt⟩ := Configuration.exists_reciprocalTail_of_inside hcut.1
    (ξ.restrict_inside measurableSet_Ioi) ((positive_sector_square_le ξ hcut.1).trans_lt hs)
  obtain ⟨nt, hnt⟩ := Configuration.exists_reciprocalTail_of_inside hcut.1
    (η.restrict_inside measurableSet_Ioi) ((positive_sector_square_le η hcut.1).trans_lt hsη)
  obtain ⟨pi, hpi0, hpi⟩ := Configuration.exists_innerRoots_of_inside hcut.1
    (ξ.restrict_inside measurableSet_Ioo)
  obtain ⟨ni, hni0, hni⟩ := Configuration.exists_innerRoots_of_inside hcut.1
    (η.restrict_inside measurableSet_Ioo)
  let pos : InnerRoots b := {pi with zeroCount := ξ.count {0}}
  let v : ExtendedInitial b := ⟨pt, nt, pos, ni, hni0, 0,
    (∑' j, pt.value j ^ 2) + (∑' j, nt.value j ^ 2), le_rfl⟩
  refine ⟨v, ?_, sub_self _⟩
  have hnegInner : (∑ j ∈ ni.indices, Measure.dirac (-ni.value j)) = ξ.mass.restrict (Ioo (-b) 0) := by
    have hh := congrArg (fun μ : Measure ℝ => μ.map (fun x => -x)) hni
    have hm : (∑ j ∈ ni.indices, Measure.dirac (ni.value j)).map (fun x => -x) =
        ∑ j ∈ ni.indices, Measure.dirac (-ni.value j) := by
      ext A hA
      simp only [Measure.map_apply measurable_neg hA, Measure.finsetSum_apply,
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (measurable_neg hA)]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hx : -ni.value j ∈ A <;> simp [hx]
    rw [hm] at hh
    exact hh.trans (map_neg_restrict_inner ξ.mass b)
  have hnegTail : nt.countingMeasure (-1) = ξ.mass.restrict (Iio (-b)) := by
    have hh := congrArg (fun μ : Measure ℝ => μ.map (fun x => -x)) hnt
    have hm : (nt.countingMeasure 1).map (fun x => -x) = nt.countingMeasure (-1) := by
      rw [ReciprocalTail.countingMeasure, Measure.map_sum measurable_neg.aemeasurable]
      congr 1
      funext j
      split_ifs <;> simp [Measure.map_dirac' measurable_neg]
    rw [hm] at hh
    exact hh.trans (map_neg_restrict_positive ξ.mass b)
  have hηcut : η.mass {b} = 0 := by
    rw [hη, Measure.map_apply measurable_neg (measurableSet_singleton b)]
    convert hcut.2.2 using 1
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have hnegativeSplit : ξ.mass.restrict (Iio 0) =
      ξ.mass.restrict (Ioo (-b) 0) + ξ.mass.restrict (Iio (-b)) := by
    have hh := congrArg (fun μ : Measure ℝ => μ.map (fun x => -x))
      (restrict_Ioi_split hcut.1 hηcut)
    rw [Measure.map_add _ _ measurable_neg, hη, map_neg_restrict_positive,
      map_neg_restrict_inner, map_neg_restrict_positive, neg_zero] at hh
    exact hh
  have hz : (ξ.count {0} : ℝ≥0∞) = ξ.mass {0} :=
    (ξ.measure_eq_count (measurableSet_singleton 0) Bornology.isBounded_singleton).symm
  have he : ((↑(pos.zeroCount + ni.zeroCount) : ℝ≥0∞) • Measure.dirac 0 +
    (∑ j ∈ pos.indices, Measure.dirac (pos.value j)) +
    (∑ j ∈ ni.indices, Measure.dirac (-ni.value j)) +
    pt.countingMeasure 1 + nt.countingMeasure (-1)) = ξ.mass := by
    have hpos : (∑ j ∈ pos.indices, Measure.dirac (pos.value j)) = ξ.mass.restrict (Ioo 0 b) := hpi
    rw [hni0, Nat.add_zero, show pos.zeroCount = ξ.count {0} from rfl, hz,
      hpos, hnegInner, hpt, hnegTail]
    change ξ.mass {0} • Measure.dirac 0 + ξ.mass.restrict (Ioo 0 b) +
      ξ.mass.restrict (Ioo (-b) 0) + ξ.mass.restrict (Ioi b) + ξ.mass.restrict (Iio (-b)) = _
    calc
      _ = ξ.mass {0} • Measure.dirac 0 + ξ.mass.restrict (Ioi 0) + ξ.mass.restrict (Iio 0) := by
        rw [restrict_Ioi_split hcut.1 hcut.2.1, hnegativeSplit]
        abel
      _ = ξ.mass := (measure_split_zero ξ.mass).symm
  simpa only [v, ExtendedInitial.rootMeasure, ReciprocalTail.countingMeasure, one_mul,
    neg_one_mul] using he

/-- A genuine principal-value limit supplies the natural parameter at the
same specified cutoff, retaining arbitrary multiplicities. -/
theorem Configuration.exists_naturalData_of_cutoff_squareTail_tendsto
    {ξ : Configuration} {b p : ℝ} (hcut : ξ.Cutoff b)
    (hs : squareTail ξ b < ⊤)
    (hp : Tendsto (reciprocalPartial ξ b) atTop (𝓝 p)) :
    ∃ v : ExtendedInitial b, NaturalData ξ v := by
  obtain ⟨v, hv, _⟩ := ξ.exists_rootEncoding_of_cutoff_squareTail hcut hs
  exact ⟨v.withScalars p 0 le_rfl, hcut, hs, ⟨hv, rfl, v.gamma2_withScalars p 0 _⟩, hp⟩

end
end InfiniteDyson
