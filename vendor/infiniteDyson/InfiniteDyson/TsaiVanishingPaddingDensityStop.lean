module

public import InfiniteDyson.TsaiVanishingPaddingDensityTail

/-! Finite first-contact reduction for the bounded block truncations
used in Tsai, arXiv:1405.6692v3, Proposition 6.2, (6.12)–(6.13). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

/-- If a finite family of continuous block masses reaches its thresholds,
there is a first contact with equality for one block and every other
block still at or above its own threshold. -/
theorem finite_first_level_contact {ι : Type*} (J : Finset ι)
    (f : ι → Time → ℝ) (q : ι → ℝ) (s T : Time)
    (hc : ∀ i ∈ J, Continuous (f i))
    (hstart : ∀ i ∈ J, q i < f i s)
    (hfail : ∃ i ∈ J, ∃ t ∈ Icc s T, f i t ≤ q i) :
    ∃ u ∈ Ioc s T, (∀ i ∈ J, q i ≤ f i u) ∧ ∃ i ∈ J, f i u = q i := by
  let A : Set Time := Icc s T ∩ ⋃ i ∈ J, {t | f i t = q i}
  have hA : IsCompact A := isCompact_Icc.inter_right
    (isClosed_biUnion_finset (fun i hi => isClosed_eq (hc i hi) continuous_const))
  have hmem (t : Time) : t ∈ A ↔ t ∈ Icc s T ∧ ∃ i ∈ J, f i t = q i := by
    simp [A]
  have hhit {i : ι} (hi : i ∈ J) {t : Time} (ht : t ∈ Icc s T) (h : f i t ≤ q i) :
      ∃ u ∈ A, u ≤ t := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht.1 (hc i hi).continuousOn
      (show q i ∈ Icc (f i t) (f i s) from ⟨h, (hstart i hi).le⟩)
    exact ⟨u, (hmem u).mpr ⟨⟨hu.1, hu.2.trans ht.2⟩, ⟨i, hi, he⟩⟩, hu.2⟩
  obtain ⟨i, hi, t, ht, hq⟩ := hfail
  obtain ⟨u, hu, huMin⟩ := hA.exists_isLeast (by
    obtain ⟨v, hv, _⟩ := hhit hi ht hq
    exact ⟨v, hv⟩)
  obtain ⟨huST, j, hj, heq⟩ := (hmem u).mp hu
  have hsu : s < u := by
    refine lt_of_le_of_ne huST.1 ?_
    intro h
    rw [← h] at heq
    exact (hstart j hj).ne' heq
  refine ⟨u, ⟨hsu, huST.2⟩, ?_, j, hj, heq⟩
  intro b hb
  by_contra! hbad
  obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc' huST.1 (hc b hb).continuousOn
    (show q b ∈ Icc (f b u) (f b s) from ⟨hbad.le, (hstart b hb).le⟩)
  have hvA : v ∈ A := (hmem v).mpr ⟨⟨hv.1, hv.2.trans huST.2⟩, ⟨b, hb, hveq⟩⟩
  have hvu : v = u := le_antisymm hv.2 (huMin hvA)
  rw [hvu] at hveq
  exact hbad.ne hveq

end InfiniteDyson
