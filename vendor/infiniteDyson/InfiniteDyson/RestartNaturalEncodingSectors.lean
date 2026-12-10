module

public import InfiniteDyson.RestartNaturalEncodingRanks
public import InfiniteDyson.FactorialCompactTests
public import Mathlib.Order.Prod.Lex.Basic

/-! Ordered positive sectors for natural restart parameters, with every
multiplicity retained. Assiotis–Li, arXiv:2609.26386v1, Definition 6.1. -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace InfiniteDyson
noncomputable section

namespace Configuration

theorem labelledAtom_mem_of_inside (ξ : Configuration) {A : Set ℝ}
    (hi : ξ ∈ Inside A) (a : ξ.LabelledAtoms) : a.val.1 ∈ A := by
  by_contra h
  have hz : ξ.mass {a.val.1} = 0 := measure_mono_null (singleton_subset_iff.mpr h) hi
  have hp := a.property
  rw [hz] at hp
  exact not_lt_of_ge bot_le hp

structure RankedLabel (ξ : Configuration) where
  atom : ξ.LabelledAtoms

def rankedLabelEquiv (ξ : Configuration) : RankedLabel ξ ≃ ξ.LabelledAtoms where
  toFun a := a.atom
  invFun a := ⟨a⟩
  left_inv a := rfl
  right_inv a := rfl

theorem mass_eq_sum_rankedLabels (ξ : Configuration) :
    ξ.mass = Measure.sum (fun a : RankedLabel ξ => Measure.dirac a.atom.val.1) := by
  exact ξ.mass_eq_sum_labelledAtoms.trans (Measure.sum_comp_equiv (rankedLabelEquiv ξ) _).symm

/-- Lexicographic particle ordering, with labels breaking ties at repeated roots. -/
def labelledLinearOrder (ξ : Configuration) (key : ℝ → ℝ) (hkey : Function.Injective key) :
    LinearOrder (RankedLabel ξ) :=
  LinearOrder.lift' (fun a => toLex (key a.atom.val.1, a.atom.val.2)) (by
    intro a b h
    have hh : (key a.atom.val.1, a.atom.val.2) = (key b.atom.val.1, b.atom.val.2) := congrArg ofLex h
    have hfirst : a.atom.val.1 = b.atom.val.1 := hkey (congrArg Prod.fst hh)
    have hh2 := congrArg (fun p : ℝ × ℕ => p.2) hh
    have hsecond : a.atom.val.2 = b.atom.val.2 := hh2
    exact (rankedLabelEquiv ξ).injective (Subtype.ext (Prod.ext hfirst hsecond)))

private theorem finite_lower_labels (ξ : Configuration) {l : ℝ}
    (hi : ξ ∈ Inside (Ioi l)) :
    letI := ξ.labelledLinearOrder id Function.injective_id
    ∀ a : RankedLabel ξ, (Iio a).Finite := by
  letI := ξ.labelledLinearOrder id Function.injective_id
  intro a
  apply (ξ.finite_labelledAtoms_in (A := Icc l a.atom.val.1) measurableSet_Icc
    (Metric.isBounded_Icc _ _)).preimage
    (fun a _ b _ h => (rankedLabelEquiv ξ).injective h) |>.subset
  intro c hc
  refine ⟨(ξ.labelledAtom_mem_of_inside hi c.atom).le, ?_⟩
  have hh : toLex (c.atom.val.1, c.atom.val.2) < toLex (a.atom.val.1, a.atom.val.2) := hc
  exact Prod.Lex.monotone_fst _ _ hh.le

/-- Every positive exterior sector with finite reciprocal-square integral
has a sorted reciprocal-tail representation. -/
theorem exists_reciprocalTail_of_inside {ξ : Configuration} {b : ℝ} (hb : 0 < b)
    (hi : ξ ∈ Inside (Ioi b))
    (hs : (∫⁻ x, ENNReal.ofReal (x⁻¹ ^ 2) ∂ξ.mass) < ⊤) :
    ∃ a : ReciprocalTail b, a.countingMeasure 1 = ξ.mass := by
  classical
  letI := ξ.labelledLinearOrder id Function.injective_id
  let hfin : ∀ a : RankedLabel ξ, (Iio a).Finite := finite_lower_labels ξ hi
  let f : RankedLabel ξ → ℝ := fun a => a.atom.val.1⁻¹
  have hroot (a : RankedLabel ξ) : b < a.atom.val.1 := ξ.labelledAtom_mem_of_inside hi a.atom
  have hf (a : RankedLabel ξ) : 0 < f a := inv_pos.mpr (hb.trans (hroot a))
  have hanti : Antitone f := by
    intro a c hac
    have hh : toLex (a.atom.val.1, a.atom.val.2) ≤ toLex (c.atom.val.1, c.atom.val.2) := hac
    exact (inv_le_inv₀ (hb.trans (hroot c)) (hb.trans (hroot a))).mpr
      (Prod.Lex.monotone_fst _ _ hh)
  let v := LocallyFiniteRank.value hfin f
  have hv0 : ∀ n, 0 ≤ v n := LocallyFiniteRank.value_nonneg hfin (fun a => (hf a).le)
  have hsum : (∑' n, ENNReal.ofReal (v n ^ 2)) < ⊤ := by
    rw [LocallyFiniteRank.tsum_value hfin f (fun x => ENNReal.ofReal (x ^ 2)) (by simp)]
    have hm := hs
    rw [ξ.mass_eq_sum_rankedLabels, lintegral_sum_measure] at hm
    simpa only [lintegral_dirac] using hm
  have hSummable : Summable (fun n => v n ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hsum.ne
  have hbound : v 0 < b⁻¹ := by
    dsimp only [v, LocallyFiniteRank.value]
    split_ifs with h
    · exact (inv_lt_inv₀ (hb.trans (hroot h.choose)) hb).mpr (hroot h.choose)
    · exact inv_pos.mpr hb
  let a : ReciprocalTail b := ⟨v, hv0, LocallyFiniteRank.antitone_value hfin
    (fun a => (hf a).le) hanti, hbound, hSummable⟩
  refine ⟨a, ?_⟩
  apply Eq.trans _ ξ.mass_eq_sum_rankedLabels.symm
  ext A hA
  rw [ReciprocalTail.countingMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  have hterm (n : ℕ) : (if 0 < a.value n then Measure.dirac (1 * (a.value n)⁻¹) else 0) A =
      if 0 < v n then Measure.dirac (v n)⁻¹ A else 0 := by
    change (if 0 < v n then Measure.dirac (1 * (v n)⁻¹) else 0) A = _
    split_ifs <;> simp
  simp_rw [hterm]
  have hF : (fun x : ℝ => if 0 < x then Measure.dirac x⁻¹ A else 0) 0 = 0 := by simp
  change (∑' n, (fun x : ℝ => if 0 < x then Measure.dirac x⁻¹ A else 0) (v n)) = _
  rw [LocallyFiniteRank.tsum_value hfin f (fun x : ℝ => if 0 < x then Measure.dirac x⁻¹ A else 0) hF]
  apply tsum_congr
  intro c
  simp [hf c, f]

/-- Every positive bounded sector has a finite descending inner-root array. -/
theorem exists_innerRoots_of_inside {ξ : Configuration} {b : ℝ} (hb : 0 < b)
    (hi : ξ ∈ Inside (Ioo 0 b)) :
    ∃ a : InnerRoots b, a.zeroCount = 0 ∧
      (∑ j ∈ a.indices, Measure.dirac (a.value j)) = ξ.mass := by
  classical
  letI := ξ.labelledLinearOrder (fun x => -x) neg_injective
  have hroot (a : RankedLabel ξ) : a.atom.val.1 ∈ Ioo 0 b := ξ.labelledAtom_mem_of_inside hi a.atom
  have hall : (univ : Set (RankedLabel ξ)).Finite := by
    convert ξ.finite_labelledAtoms_in (A := Ioo 0 b) measurableSet_Ioo
      ((Metric.isBounded_Icc 0 b).subset Ioo_subset_Icc_self) |>.preimage
        (fun a _ b _ h => (rankedLabelEquiv ξ).injective h) using 1
    ext a
    simp only [mem_univ, true_iff]
    exact hroot a
  let hfin : ∀ a : RankedLabel ξ, (Iio a).Finite := fun a => hall.subset (subset_univ _)
  let f : RankedLabel ξ → ℝ := fun a => a.atom.val.1
  have hf (a : RankedLabel ξ) : 0 < f a := (hroot a).1
  have hanti : Antitone f := by
    intro a c hac
    have hh : toLex (-a.atom.val.1, a.atom.val.2) ≤ toLex (-c.atom.val.1, c.atom.val.2) := hac
    have hle := Prod.Lex.monotone_fst _ _ hh
    exact neg_le_neg_iff.mp hle
  let v := LocallyFiniteRank.value hfin f
  have hv0 : ∀ n, 0 ≤ v n := LocallyFiniteRank.value_nonneg hfin (fun a => (hf a).le)
  have hfinite : {n | 0 < v n}.Finite := by
    apply (hall.image (LocallyFiniteRank.rank hfin)).subset
    intro n hn
    have hex : ∃ a, LocallyFiniteRank.rank hfin a = n := by
      by_contra hh
      change 0 < v n at hn
      simp only [v, LocallyFiniteRank.value, dite_eq_right hh, lt_self_iff_false] at hn
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, mem_univ _, ha⟩
  have hbound : v 0 < b := by
    dsimp only [v, LocallyFiniteRank.value]
    split_ifs with h
    · exact (hroot h.choose).2
    · exact hb
  let a : InnerRoots b := ⟨v, hv0, LocallyFiniteRank.antitone_value hfin
    (fun a => (hf a).le) hanti, hbound, hfinite, 0⟩
  refine ⟨a, rfl, ?_⟩
  apply Eq.trans _ ξ.mass_eq_sum_rankedLabels.symm
  ext A hA
  rw [Measure.finsetSum_apply, Measure.sum_apply _ hA]
  have hF : (fun x : ℝ => if 0 < x then Measure.dirac x A else 0) 0 = 0 := by simp
  have he := LocallyFiniteRank.tsum_value hfin f (fun x : ℝ => if 0 < x then Measure.dirac x A else 0) hF
  have ht : (∑' n, if 0 < v n then Measure.dirac (v n) A else 0) =
      ∑ n ∈ a.indices, Measure.dirac (v n) A := by
    rw [tsum_eq_sum (s := a.indices)]
    · apply Finset.sum_congr rfl
      intro n hn
      exact if_pos (a.finitelyMany.mem_toFinset.mp hn)
    · intro n hn
      exact if_neg (fun hh => hn (a.finitelyMany.mem_toFinset.mpr hh))
  change (∑ n ∈ a.indices, Measure.dirac (v n) A) = _
  rw [← ht, he]
  exact tsum_congr fun c => if_pos (hf c)

end Configuration
end
end InfiniteDyson
