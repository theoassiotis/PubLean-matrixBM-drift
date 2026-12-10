module

public import InfiniteDyson.TsaiVanishingPaddingDensityTail
public import InfiniteDyson.TsaiDensityPropagationReflection

/-! The one-sided block seeds and their attachment to distant positive
tail anchors in Tsai, arXiv:1405.6692v3, (6.20)–(6.23). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Finite mass is additive across an interior endpoint. -/
theorem intervalGapMass_append (l : ℤ → ℝ) {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    intervalGapMass l i j + intervalGapMass l j k = intervalGapMass l i k := by
  rw [intervalGapMass_eq_primitive_sub l hij, intervalGapMass_eq_primitive_sub l hjk,
    intervalGapMass_eq_primitive_sub l (hij.trans hjk)]
  ring

/-- Nonnegative mass increases as an interval is enlarged. -/
private theorem intervalGapMass_mono_endpoints {l : ℤ → ℝ} (hl : ∀ i, 0 ≤ l i)
    {i j i' j' : ℤ} (hi : i' ≤ i) (hj : j ≤ j') :
    intervalGapMass l i j ≤ intervalGapMass l i' j' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi hj) (fun i _ _ => hl i)

/-- A finite consecutive run of dense blocks supplies one-sided seeds
through the last right boundary. Extending by a constant outside the
run lets us reuse the global anchor selection lemma. -/
theorem exists_tsai_truncated_right_anchor
    {θ ρ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hρ : 0 < ρ)
    {l : ℤ → ℝ} (hl : ∀ i, 0 ≤ l i) {p q : ℤ}
    (hdense : ∀ b ∈ Finset.Ico p q, (ρ/2)*(tsaiGapBlock θ k b).card ≤
      intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)))
    {b : ℤ} (hb : b ∈ Finset.Ico p q) :
    ∃ s ∈ Finset.Ico (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)),
      ∀ r > s, r ≤ tsaiBlockBoundary θ k q →
        (ρ/(4*(1+(2 : ℝ)^(θ+2))))*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r := by
  let m := tsaiBlockBoundary θ k
  let a := fun i => if i ∈ Set.Ico (m p) (m q) then l i else ρ/2
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have ha (i : ℤ) : 0 ≤ a i := by
    dsimp [a]
    split_ifs
    · exact hl i
    · positivity
  have heq (u v : ℤ) (hu : m p ≤ u) (hv : v ≤ m q) :
      intervalGapMass a u v = intervalGapMass l u v := by
    apply Finset.sum_congr rfl
    intro i hi
    have hii := Finset.mem_Ico.mp hi
    exact ite_eq_left ⟨hu.trans hii.1, hii.2.trans_le hv⟩
  have hmass (j : ℤ) : (ρ/2)*(tsaiGapBlock θ k j).card ≤ intervalGapMass a (m j) (m (j+1)) := by
    by_cases hj : j ∈ Finset.Ico p q
    · obtain ⟨hjp, hjq⟩ := Finset.mem_Ico.mp hj
      rw [heq _ _ (hm.monotone hjp) (hm.monotone (by omega))]
      exact hdense j hj
    · have hh : intervalGapMass a (m j) (m (j+1)) = ∑ _i ∈ tsaiGapBlock θ k j, ρ/2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hii := Finset.mem_Ico.mp hi
        apply ite_eq_right
        intro he
        have hpj : p ≤ j := by
          by_contra! hlt
          exact he.1.not_gt (hii.2.trans_le (hm.monotone (by omega)))
        have hjq : j < q := by
          by_contra! hge
          exact he.2.not_ge ((hm.monotone hge).trans hii.1)
        exact hj (Finset.mem_Ico.mpr ⟨hpj, hjq⟩)
      rw [hh, Finset.sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨s, hs, hseed⟩ := (exists_tsai_intervalInf_anchors hθ hk hρ a ha hmass b).1
  refine ⟨s, hs, fun r hr hrq => (hseed r hr).trans_eq ?_⟩
  exact heq _ _ ((hm.monotone (Finset.mem_Ico.mp hb).1).trans (Finset.mem_Ico.mp hs).1) hrq

/-- Adjacent size comparison for the actual integer endpoints, with
casting from the naturally stored block cardinalities. -/
theorem tsaiBlockBoundary_adjacent_width_le {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) (b : ℤ) :
    ((tsaiBlockBoundary θ k (b+2)-tsaiBlockBoundary θ k (b+1) : ℤ) : ℝ) ≤
      (2 : ℝ)^(θ+2) * ((tsaiBlockBoundary θ k (b+1)-tsaiBlockBoundary θ k b : ℤ) : ℝ) := by
  rw [show b+2 = (b+1)+1 by omega]
  simpa only [tsaiGapBlock_card_real hθ hk] using (tsaiGapBlock_card_adjacent hθ hk b).1

/-- Choose the right exterior endpoint for a monitored block. Close to
the truncation edge use the actual positive tail anchor. Away from that
edge use a dense seed in the next block, retain its stronger prefix
slope through the tail anchor, and splice on the positive tail slope. -/
theorem exists_tsai_spliced_right_anchor
    {θ ρ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hρ : 0 < ρ)
    {l : ℤ → ℝ} (hl : ∀ i, 0 ≤ l i) {p q : ℤ}
    (hdense : ∀ b ∈ Finset.Ico p q, (ρ/2)*(tsaiGapBlock θ k b).card ≤
      intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)))
    {R : ℤ} (hR : R ∈ Icc (tsaiBlockBoundary θ k q) (tsaiBlockBoundary θ k (q+1)))
    {c : ℝ} (_hc : 0 < c)
    (htail : ∀ r > R, c*((r-R : ℤ) : ℝ) ≤ intervalGapMass l R r)
    {b : ℤ} (hb : b ∈ Finset.Ico p q) :
    let m := tsaiBlockBoundary θ k
    let a := ρ/(4*(1+(2 : ℝ)^(θ+2)))/(1+(2 : ℝ)^(θ+2))
    ∃ s ∈ Icc (m (b+1)) (m (b+3)),
      (∀ r > s, min a c*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r) ∧
      (b+2 < q → s ≤ m (b+2) ∧ ∀ r > s, r ≤ R → a*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r) := by
  let m := tsaiBlockBoundary θ k
  let S : ℝ := (2 : ℝ)^(θ+2)
  let a₀ := ρ/(4*(1+S))
  let a := a₀/(1+S)
  change ∃ s ∈ Icc (m (b+1)) (m (b+3)),
    (∀ r > s, min a c*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r) ∧
    (b+2 < q → s ≤ m (b+2) ∧ ∀ r > s, r ≤ R →
      a*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r)
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hbp, hbq⟩ := Finset.mem_Ico.mp hb
  by_cases hb' : b+2 < q
  · obtain ⟨s, hs, hseed⟩ := exists_tsai_truncated_right_anchor hθ hk hρ hl hdense
      (b := b+1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hslo := (Finset.mem_Ico.mp hs).1
    have hshi := (Finset.mem_Ico.mp hs).2
    rw [show b+1+1 = b+2 by omega] at hshi
    have hsnext : s < m q := hshi.trans_le (hm.monotone (by omega))
    have hwidth := tsaiBlockBoundary_adjacent_width_le hθ hk (q-1)
    have hq₁ : q-1+1 = q := by omega
    have hq₂ : q-1+2 = q+1 := by omega
    rw [hq₁, hq₂] at hwidth
    have hlast : ((m q - m (q-1) : ℤ) : ℝ) ≤ ((m q - s : ℤ) : ℝ) := by
      exact_mod_cast (sub_le_sub_left (hshi.le.trans (hm.monotone (show b+2 ≤ q-1 by omega))) _)
    have hleft : ((R-m q : ℤ) : ℝ) ≤ S*((m q-s : ℤ) : ℝ) := by
      have hR' : ((R-m q : ℤ) : ℝ) ≤ ((m (q+1)-m q : ℤ) : ℝ) := by
        exact_mod_cast sub_le_sub_right hR.2 (m q)
      exact hR'.trans (hwidth.trans (mul_le_mul_of_nonneg_left hlast hS))
    have habase : a*(1+S) = a₀ := div_mul_cancel₀ _ (by positivity)
    have ha_le : a ≤ a₀ := by
      dsimp only [a]
      exact div_le_self ha₀.le (by linarith)
    have hbulk (r : ℤ) (hr : s < r) (hrR : r ≤ R) :
        a*((r-s : ℤ) : ℝ) ≤ intervalGapMass l s r := by
      by_cases hrq : r ≤ m q
      · exact (mul_le_mul_of_nonneg_right ha_le (by exact_mod_cast (sub_nonneg.mpr hr.le))).trans
          (hseed r hr hrq)
      · have hw : ((r-s : ℤ) : ℝ) ≤ (1+S)*((m q-s : ℤ) : ℝ) := by
          have hh : ((r-s : ℤ) : ℝ) ≤ ((R-s : ℤ) : ℝ) := by exact_mod_cast sub_le_sub_right hrR s
          push_cast at hh hleft ⊢
          linarith
        calc
          _ ≤ a*((1+S)*((m q-s : ℤ) : ℝ)) := mul_le_mul_of_nonneg_left hw ha.le
          _ = a₀*((m q-s : ℤ) : ℝ) := by rw [← mul_assoc, habase]
          _ ≤ intervalGapMass l s (m q) := hseed (m q) hsnext le_rfl
          _ ≤ intervalGapMass l s r := intervalGapMass_mono_endpoints hl le_rfl (le_of_not_ge hrq)
    have hsR : s < R := hsnext.trans_le hR.1
    refine ⟨s, ⟨hslo, hshi.le.trans (hm.monotone (by omega))⟩, ?_, fun _ => ⟨hshi.le, hbulk⟩⟩
    intro r hr
    by_cases hrR : r ≤ R
    · exact (mul_le_mul_of_nonneg_right inf_le_left (by exact_mod_cast (sub_nonneg.mpr hr.le))).trans
        (hbulk r hr hrR)
    · have hw : ((r-s : ℤ) : ℝ) = ((R-s : ℤ) : ℝ)+((r-R : ℤ) : ℝ) := by push_cast; ring
      rw [hw, mul_add, ← intervalGapMass_append l hsR.le (le_of_not_ge hrR)]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right inf_le_left (by exact_mod_cast (sub_nonneg.mpr hsR.le))).trans
          (hbulk R hsR le_rfl))
        ((mul_le_mul_of_nonneg_right inf_le_right (by exact_mod_cast (sub_nonneg.mpr (le_of_not_ge hrR)))).trans
          (htail r (lt_of_not_ge hrR)))
  · refine ⟨R, ⟨(hm.monotone (by omega)).trans hR.1, hR.2.trans (hm.monotone (by omega))⟩, ?_, ?_⟩
    · intro r hr
      exact (mul_le_mul_of_nonneg_right inf_le_right (by exact_mod_cast (sub_nonneg.mpr hr.le))).trans
        (htail r hr)
    · exact fun h => False.elim (hb' h)

/-- Reflection exchanges finite interval masses and reverses endpoints. -/
theorem intervalGapMass_gapReflection (l : ℤ → ℝ) (i j : ℤ) :
    intervalGapMass (gapReflection l) i j = intervalGapMass l (-j) (-i) :=
  sum_Ico_gap_reflection l i j

/-- The left spliced anchor is the reflection of the right one. -/
theorem exists_tsai_spliced_left_anchor
    {θ ρ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hρ : 0 < ρ)
    {l : ℤ → ℝ} (hl : ∀ i, 0 ≤ l i) {p q : ℤ}
    (hdense : ∀ b ∈ Finset.Ico p q, (ρ/2)*(tsaiGapBlock θ k b).card ≤
      intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)))
    {L : ℤ} (hL : L ∈ Icc (tsaiBlockBoundary θ k (p-1)) (tsaiBlockBoundary θ k p))
    {c : ℝ} (hc : 0 < c)
    (htail : ∀ r < L, c*((L-r : ℤ) : ℝ) ≤ intervalGapMass l r L)
    {b : ℤ} (hb : b ∈ Finset.Ico p q) :
    let m := tsaiBlockBoundary θ k
    let a := ρ/(4*(1+(2 : ℝ)^(θ+2)))/(1+(2 : ℝ)^(θ+2))
    ∃ s ∈ Icc (m (b-2)) (m b),
      (∀ r < s, min a c*((s-r : ℤ) : ℝ) ≤ intervalGapMass l r s) ∧
      (p+1 < b → m (b-1) ≤ s ∧ ∀ r < s, L ≤ r → a*((s-r : ℤ) : ℝ) ≤ intervalGapMass l r s) := by
  let m := tsaiBlockBoundary θ k
  let a := ρ/(4*(1+(2 : ℝ)^(θ+2)))/(1+(2 : ℝ)^(θ+2))
  have hmneg (i : ℤ) : m (-i) = -m i := tsaiBlockBoundary_neg hθ k i
  have hdense' : ∀ b ∈ Finset.Ico (-q) (-p), (ρ/2)*(tsaiGapBlock θ k b).card ≤
      intervalGapMass (gapReflection l) (m b) (m (b+1)) := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have h := hdense (-j-1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [intervalGapMass_gapReflection, tsaiGapBlock_card_reflection hθ k j]
    rw [show -j-1 = -(j+1) by omega, show -(j+1)+1 = -j by omega,
      tsaiBlockBoundary_neg hθ, tsaiBlockBoundary_neg hθ] at h
    simpa only [show -(j+1) = -j-1 by omega] using h
  have hR : -L ∈ Icc (m (-p)) (m (-p+1)) := by
    rw [show -p+1 = -(p-1) by omega, hmneg, hmneg]
    exact ⟨neg_le_neg hL.2, neg_le_neg hL.1⟩
  have htail' : ∀ r > -L, c*((r - -L : ℤ) : ℝ) ≤ intervalGapMass (gapReflection l) (-L) r := by
    intro r hr
    rw [intervalGapMass_gapReflection, neg_neg, show r - -L = L - -r by omega]
    exact htail (-r) (by omega)
  have hb' : -b-1 ∈ Finset.Ico (-q) (-p) := by
    simpa only [Finset.mem_Ico] using (show -q ≤ -b-1 ∧ -b-1 < -p by
      have hh := Finset.mem_Ico.mp hb; omega)
  obtain ⟨s, hs, hglobal, hbulk⟩ := exists_tsai_spliced_right_anchor hθ hk hρ
    (fun i => hl (-i-1)) hdense' hR hc htail' hb'
  change s ∈ Icc (m (-b-1+1)) (m (-b-1+3)) at hs
  rw [show -b-1+1 = -b by omega, show -b-1+3 = -(b-2) by omega, hmneg, hmneg] at hs
  refine ⟨-s, ⟨by simpa using neg_le_neg hs.2, by simpa using neg_le_neg hs.1⟩, ?_, ?_⟩
  · intro r hr
    have h := hglobal (-r) (by omega)
    change min a c*((-r-s : ℤ) : ℝ) ≤ intervalGapMass (gapReflection l) s (-r) at h
    rw [intervalGapMass_gapReflection, show -r-s = -s-r by omega] at h
    rw [neg_neg] at h
    exact h
  · intro hp
    obtain ⟨hwidth, hstrong⟩ := hbulk (by omega : -b-1+2 < -p)
    change s ≤ m (-b-1+2) at hwidth
    rw [show -b-1+2 = -(b-1) by omega, hmneg] at hwidth
    refine ⟨by simpa using neg_le_neg hwidth, ?_⟩
    intro r hr hLr
    have h := hstrong (-r) (by omega) (by omega)
    change a*((-r-s : ℤ) : ℝ) ≤ intervalGapMass (gapReflection l) s (-r) at h
    rw [intervalGapMass_gapReflection, show -r-s = -s-r by omega] at h
    rw [neg_neg] at h
    exact h

end
end InfiniteDyson
