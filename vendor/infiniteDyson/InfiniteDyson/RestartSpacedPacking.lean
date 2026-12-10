module

public import InfiniteDyson.RestartSpacedMeasure

/-! Uniform packing of the shifted centers in Lemma 6.21. The exterior
interaction is split at a fixed radius, giving a coercive estimate sufficient
for the exact source counting conclusion. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Classical Topology

namespace InfiniteDyson

/-- The sign convention `h_a=-H_a` in Lemma 6.21. The self term is zero. -/
def spacedReciprocalDrift (X : Finset ℝ) (a : ℝ) : ℝ :=
  ∑ c ∈ X, (a - c)⁻¹

/-- Definition 6.19's shifted center. -/
def spacedShiftedCenter (X : Finset ℝ) (t a : ℝ) : ℝ :=
  a + t * spacedReciprocalDrift X a

private def driftMajorant (d L R a c : ℝ) : ℝ :=
  if c = a then 0 else if |c - a| ≤ R then d⁻¹ else L * (c - a)⁻¹ ^ 2

private theorem driftMajorant_nonneg {d L R a c : ℝ} (hd : 0 < d) (hL : 0 ≤ L) :
    0 ≤ driftMajorant d L R a c := by
  unfold driftMajorant
  split_ifs <;> positivity

private theorem inverse_difference_lower {d s L R : ℝ} (hd : 0 < d) (hs : d ≤ s)
    (hL : 0 ≤ L) :
    -(if s ≤ R then d⁻¹ else L * s⁻¹ ^ 2) ≤ (s + L)⁻¹ - s⁻¹ := by
  have hs0 : 0 < s := hd.trans_le hs
  split_ifs with hsR
  · have hi := (inv_le_inv₀ hs0 hd).mpr hs
    have hp : 0 ≤ (s + L)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  · have he : (s + L)⁻¹ - s⁻¹ = -(L / (s * (s + L))) := by
      field_simp
      ring
    rw [he]
    have hden : s ^ 2 ≤ s * (s + L) := by nlinarith
    have hh : L / (s * (s + L)) ≤ L / s ^ 2 :=
      div_le_div_of_nonneg_left hL (sq_pos_of_pos hs0) hden
    simpa only [div_eq_mul_inv, inv_pow, neg_le_neg_iff] using hh

private theorem FinsetSpaced.sum_driftMajorant_le {X : Finset ℝ} {d a L R : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) (hL : 0 ≤ L) (hR : 0 < R) :
    (∑ c ∈ X, driftMajorant d L R a c) ≤ 2 * R / d ^ 2 + 8 * L / (d * R) := by
  have he : (∑ c ∈ X, driftMajorant d L R a c) =
      (((X.erase a).filter (fun c => |c - a| ≤ R)).card : ℝ) * d⁻¹ +
        L * ∑ c ∈ (X.erase a).filter (fun c => ¬ |c - a| ≤ R), (c - a)⁻¹ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ ha]
    simp only [driftMajorant]
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.filter_true_of_mem (fun c hc => Finset.ne_of_mem_erase hc)]
    simp only [ite_true, mul_zero, zero_add, add_zero]
  have hh := mul_le_mul_of_nonneg_right (hX.radial_card_le hd ha hR.le) (inv_nonneg.mpr hd.le)
  have ht : (∑ c ∈ (X.erase a).filter (fun c => ¬ |c - a| ≤ R), (c - a)⁻¹ ^ 2) ≤
      8 / (d * R) := by
    apply le_trans ?_ (hX.sum_inverseSquare_tail_le hd ha hR)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, (lt_of_not_ge hc.2).le⟩
    · intro c _ _; positivity
  rw [he]
  calc
    _ ≤ (2 * R / d) * d⁻¹ + L * (8 / (d * R)) :=
      add_le_add hh (mul_le_mul_of_nonneg_left ht hL)
    _ = _ := by ring

/-- Fixed-radius control of the negative exterior terms in Lemma 6.21. -/
theorem FinsetSpaced.reciprocalDrift_difference_lower {X : Finset ℝ} {d a b R : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ha : a ∈ X) (hb : b ∈ X)
    (hab : a < b) (hR : 0 < R) :
    -(4 * R / d ^ 2 + 16 * (b - a) / (d * R)) ≤
      spacedReciprocalDrift X b - spacedReciprocalDrift X a := by
  let L := b - a
  have hL : 0 ≤ L := sub_nonneg.mpr hab.le
  have hterm (c : ℝ) (hc : c ∈ X) :
      -(driftMajorant d L R a c + driftMajorant d L R b c) ≤
        (b - c)⁻¹ - (a - c)⁻¹ := by
    have hMa := driftMajorant_nonneg (a := a) (c := c) (R := R) hd hL
    have hMb := driftMajorant_nonneg (a := b) (c := c) (R := R) hd hL
    by_cases hca : c < a
    · have hsep : d ≤ a - c := by
        simpa only [abs_of_pos (sub_pos.mpr hca)] using hX a ha c hc hca.ne'
      have he := inverse_difference_lower (R := R) hd hsep hL
      have harg : a - c + L = b - c := by dsimp [L]; ring
      rw [harg] at he
      have hm : driftMajorant d L R a c =
          if a - c ≤ R then d⁻¹ else L * (a - c)⁻¹ ^ 2 := by
        unfold driftMajorant
        rw [ite_eq_right hca.ne, abs_of_neg (sub_neg.mpr hca), show -(c - a) = a - c by ring]
        split_ifs
        · rfl
        · rw [show c - a = -(a - c) by ring, inv_neg, neg_sq]
      rw [← hm] at he
      linarith
    · by_cases hbc : b < c
      · have hsep : d ≤ c - b := by
          simpa only [abs_of_pos (sub_pos.mpr hbc)] using hX c hc b hb hbc.ne'
        have he := inverse_difference_lower (R := R) hd hsep hL
        have harg : c - b + L = c - a := by dsimp [L]; ring
        rw [harg] at he
        have hm : driftMajorant d L R b c =
            if c - b ≤ R then d⁻¹ else L * (c - b)⁻¹ ^ 2 := by
          simp [driftMajorant, hbc.ne', abs_of_pos (sub_pos.mpr hbc)]
        rw [← hm] at he
        have hdiff : (b - c)⁻¹ - (a - c)⁻¹ = (c - a)⁻¹ - (c - b)⁻¹ := by
          have h1 : (b - c)⁻¹ = -(c - b)⁻¹ := by
            rw [← inv_neg]; congr 1; ring
          have h2 : (a - c)⁻¹ = -(c - a)⁻¹ := by
            rw [← inv_neg]; congr 1; ring
          rw [h1, h2]
          ring
        rw [hdiff]
        linarith
      · have hp : 0 ≤ (b - c)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (le_of_not_gt hbc))
        have hn : (a - c)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr (le_of_not_gt hca))
        linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hs
  simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hs
  have hA := hX.sum_driftMajorant_le hd ha hL hR
  have hB := hX.sum_driftMajorant_le hd hb hL hR
  change _ ≤ spacedReciprocalDrift X b - spacedReciprocalDrift X a at hs
  dsimp [L] at hs
  ring_nf at hA hB ⊢
  linarith

/-- A uniform coercive estimate for the shifted centers. Unlike the sharp
logarithmic intermediate in the source, its constants use fixed-radius splitting. -/
theorem FinsetSpaced.shiftedCenter_difference_lower {X : Finset ℝ} {d a b t : ℝ}
    (hX : FinsetSpaced X d) (hd : 0 < d) (ht : 0 < t)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a < b) :
    (b - a) / 2 - 128 * t ^ 2 / d ^ 3 ≤
      spacedShiftedCenter X t b - spacedShiftedCenter X t a := by
  let R := 32 * t / d
  have hR : 0 < R := by dsimp [R]; positivity
  have he := mul_le_mul_of_nonneg_left
    (hX.reciprocalDrift_difference_lower hd ha hb hab hR) ht.le
  have hconst : t * (-(4 * R / d ^ 2 + 16 * (b - a) / (d * R))) =
      -(128 * t ^ 2 / d ^ 3) - (b - a) / 2 := by
    dsimp [R]
    field_simp
    ring
  rw [hconst] at he
  unfold spacedShiftedCenter
  linarith

/-- Lemma 6.21: the number of shifted centers in a unit interval is bounded
uniformly over every finite configuration with minimum spacing `d`. -/
theorem exists_spacedShiftedCenter_unit_card_bound {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : Finset ℝ, FinsetSpaced X d → ∀ u : ℝ,
      ((X.filter (fun a => spacedShiftedCenter X t a ∈ Ico u (u + 1))).card : ℝ) ≤ B := by
  let C := 128 * t ^ 2 / d ^ 3
  let D := 2 * (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨1 + D / d, by positivity, ?_⟩
  intro X hX u
  let Y := X.filter (fun a => spacedShiftedCenter X t a ∈ Ico u (u + 1))
  by_cases hY : Y.Nonempty
  · let a := Y.min' hY
    have ha : a ∈ Y := Finset.min'_mem _ _
    have hXsub : Y ⊆ X := Finset.filter_subset _ _
    have hnodes : ∀ b ∈ Y, a ≤ b ∧ b ≤ a + D := by
      intro b hb
      have hab : a ≤ b := Finset.min'_le _ _ hb
      refine ⟨hab, ?_⟩
      by_cases he : a = b
      · rw [← he]; linarith
      · have hdif := hX.shiftedCenter_difference_lower hd ht (hXsub ha) (hXsub hb)
          (lt_of_le_of_ne hab he)
        have hsa := (Finset.mem_filter.mp ha).2
        have hsb := (Finset.mem_filter.mp hb).2
        dsimp [C, D] at *
        linarith [hsa.1, hsb.2]
    have hpack := finset_card_le_one_add_length_div_spacing Y hd hnodes
      (fun x hx y hy hxy => hX x (hXsub hx) y (hXsub hy) hxy) (by linarith : a ≤ a + D)
    simpa only [add_sub_cancel_left] using hpack
  · have he : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    change (Y.card : ℝ) ≤ _
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

end InfiniteDyson
