module

public import InfiniteDyson.TsaiCommonBlockEvent

/-! A suffix-minimum argument produces many admissible boundary labels for the
short-range part of Tsai arXiv:1405.6692v3, Lemma 4.1. The endpoint
selection extends Lemma 4.4 by retaining a quantitative amount of gap mass. -/

@[expose] public section
open Filter Finset
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

private def gapSuffixMinimum (F : ℤ → ℝ) (i c : ℤ) : ℝ :=
  (Finset.Icc (min i c) c).inf' ⟨c, mem_Icc.mpr ⟨min_le_right _ _, le_rfl⟩⟩ F

private theorem gapSuffixMinimum_eq_inf {F : ℤ → ℝ} {i c : ℤ} (hi : i ≤ c) :
    gapSuffixMinimum F i c = (Finset.Icc i c).inf' ⟨i, mem_Icc.mpr ⟨le_rfl, hi⟩⟩ F := by
  simp [gapSuffixMinimum, min_eq_left hi]

private theorem gapSuffixMinimum_le {F : ℤ → ℝ} {i j c : ℤ} (hij : i ≤ j) (hjc : j ≤ c) :
    gapSuffixMinimum F i c ≤ F j := by
  rw [gapSuffixMinimum_eq_inf (hij.trans hjc)]
  exact inf'_le F (mem_Icc.mpr ⟨hij, hjc⟩)

private theorem gapSuffixMinimum_step (F : ℤ → ℝ) {i c : ℤ} (hi : i < c) :
    gapSuffixMinimum F i c = min (F i) (gapSuffixMinimum F (i + 1) c) := by
  rw [gapSuffixMinimum_eq_inf hi.le, gapSuffixMinimum_eq_inf (by omega : i + 1 ≤ c)]
  have he : Finset.Icc i c = insert i (Finset.Icc (i + 1) c) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  calc
    _ = (insert i (Finset.Icc (i + 1) c)).inf' (Finset.insert_nonempty _ _) F := by
      apply inf'_congr _ he
      exact fun _ _ => rfl
    _ = _ := inf'_insert _ _

/-- A uniform surplus of adjusted mass from `a` at all labels in `[b,c]`
forces a set of right anchors inside `[a,b)` carrying at least that much gap
mass. Each anchor controls every prefix out to `c`. -/
theorem exists_right_gap_anchors_with_mass {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (l : ℤ → ℝ) {γ d : ℝ} (hγ : 0 ≤ γ)
    (hMass : ∀ j ∈ Finset.Icc b c,
      d ≤ intervalGapMass l a j - γ * ((j - a : ℤ) : ℝ)) :
    ∃ G : Finset ℤ, G ⊆ Finset.Ico a b ∧
      (∀ i ∈ G, ∀ j ∈ Finset.Icc i c,
        γ * ((j - i : ℤ) : ℝ) ≤ intervalGapMass l i j) ∧ d ≤ ∑ i ∈ G, l i := by
  classical
  let F : ℤ → ℝ := fun j => gapPrimitive l j - gapPrimitive l a - γ * ((j - a : ℤ) : ℝ)
  let H : ℤ → ℝ := fun i => gapSuffixMinimum F i c
  let G := (Finset.Ico a b).filter (fun i => H i < H (i+1))
  have hHa : H a ≤ 0 := by
    have h := gapSuffixMinimum_le (F := F) (le_refl a) (hab.trans hbc)
    simpa [H, F] using h
  have hHb : d ≤ H b := by
    change d ≤ gapSuffixMinimum F b c
    rw [gapSuffixMinimum_eq_inf hbc]
    apply le_inf'
    intro j hj
    have haj := hab.trans (mem_Icc.mp hj).1
    simpa only [F, ← intervalGapMass_eq_primitive_sub l haj] using hMass j hj
  have hStep (i : ℤ) (hi : i ∈ Finset.Ico a b) : H i = min (F i) (H (i+1)) :=
    gapSuffixMinimum_step F ((mem_Ico.mp hi).2.trans_le hbc)
  have hHi (i : ℤ) (hi : i ∈ G) : H i = F i := by
    obtain ⟨hi', hlt⟩ := mem_filter.mp hi
    have he := hStep i hi'
    have hle : F i ≤ H (i+1) := by
      by_contra! h
      rw [min_eq_right h.le] at he
      exact hlt.ne he
    exact he.trans (min_eq_left hle)
  refine ⟨G, filter_subset _ _, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hij, hjc⟩ := mem_Icc.mp hj
    have he : F i ≤ F j := (hHi i hi).symm.le.trans (gapSuffixMinimum_le hij hjc)
    rw [intervalGapMass_eq_primitive_sub l hij]
    dsimp only [F] at he
    push_cast at he ⊢
    linarith
  · have hStepBound (i : ℤ) (hi : i ∈ Finset.Ico a b) :
        realGaps H i ≤ if H i < H (i+1) then l i else 0 := by
      split_ifs with hlt
      · have hiG : i ∈ G := mem_filter.mpr ⟨hi, hlt⟩
        have hnext := gapSuffixMinimum_le (F := F) (le_refl (i+1))
          (show i + 1 ≤ c by have := (mem_Ico.mp hi).2; omega)
        have hGap : gapPrimitive l (i+1) - gapPrimitive l i = l i :=
          congrFun (realGaps_gapPrimitive l) i
        unfold realGaps
        rw [hHi i hiG]
        dsimp only [F] at hnext ⊢
        change H (i+1) ≤ _ at hnext
        push_cast at hnext ⊢
        linarith
      · exact sub_nonpos.mpr (le_of_not_gt hlt)
    have hsum := Finset.sum_le_sum hStepBound
    rw [sum_realGaps_Ico _ hab, ← sum_filter] at hsum
    exact (show d ≤ H b - H a by linarith).trans hsum

/-- A bounded capped row with a linear surplus yields linearly many
anchors, and the same anchors work for every coordinatewise larger row. -/
theorem exists_right_gap_anchors_with_card {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (l z : ℤ → ℝ) {γ d R : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ i, l i ≤ z i) (hR : ∀ i, l i ≤ R)
    (hMass : ∀ j ∈ Finset.Icc b c,
      d ≤ intervalGapMass l a j - γ * ((j - a : ℤ) : ℝ)) :
    ∃ G : Finset ℤ, G ⊆ Finset.Ico a b ∧
      (∀ i ∈ G, ∀ j ∈ Finset.Icc i c,
        γ * ((j - i : ℤ) : ℝ) ≤ intervalGapMass z i j) ∧ d ≤ R * (G.card : ℝ) := by
  obtain ⟨G, hG, hg, hmass⟩ := exists_right_gap_anchors_with_mass hab hbc l hγ hMass
  refine ⟨G, hG, fun i hi j hj => (hg i hi j hj).trans (sum_le_sum fun k _ => hl k), hmass.trans ?_⟩
  calc
    _ ≤ ∑ _i ∈ G, R := sum_le_sum fun i _ => hR i
    _ = R * (G.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]


private theorem sub_min_le_rpow_div {u R p : ℝ} (hu : 0 ≤ u) (hR : 0 < R) (hp : 1 < p) :
    u - min u R ≤ u ^ p / R ^ (p - 1) := by
  rcases le_total u R with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h]
    have hr : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
    apply (le_div_iff₀ hr).mpr
    calc
      _ ≤ u * R ^ (p - 1) := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ u * u ^ (p - 1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le h (by linarith)) hu
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add (hR.trans_le h)]
        congr 1
        ring

/-- The right annulus contains linearly many endpoints with simultaneous
lower bounds for every short outward spacing. The compact-time `p` moment
allows clipping before the suffix-minimum construction. -/
theorem exists_eventually_tsaiOrdered_annulus_anchors
    {L : Time → ℤ → ℝ} {κ ρ p : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hp : 1 < p)
    (hReg : RegularGapPath κ ρ p (fun t => gapPrimitive (L t)))
    {s T : Time} (hsT : s ≤ T)
    (hDisp : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.Ico (n : ℤ) (3 * n),
        (L T i - gapPrefixInf (fun v => L v i) s T)) ≤ (ρ / 8) * (n : ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∃ G : Finset ℤ,
      G ⊆ Finset.Ico (n : ℤ) (2 * n) ∧ (ρ / 4) * (n : ℝ) ≤ R * (G.card : ℝ) ∧
      ∀ i ∈ G, ∀ j ∈ Finset.Icc i (3 * (n : ℤ)), ∀ v ∈ Set.Icc s T,
        (ρ / 4) * ((j - i : ℤ) : ℝ) ≤ intervalGapMass (L v) i j := by
  let ell : ℤ → ℝ := fun i => gapPrefixInf (fun v => L v i) s T
  have hPos (v : Time) (i : ℤ) : 0 < L v i := by simpa using hReg.1 v i
  have hCont (i : ℤ) : Continuous (fun v => L v i) := by simpa using hReg.2.1 i
  have hell₀ (i : ℤ) : 0 ≤ ell i := gapPrefixInf_nonneg hsT (fun v => (hPos v i).le)
  have hell (i : ℤ) {v : Time} (hv : v ∈ Set.Icc s T) : ell i ≤ L v i :=
    gapPrefixInf_le (hCont i) hv
  obtain ⟨D, hD, hD'⟩ := (hReg.regularGaps_at T).particle_deviation
  obtain ⟨A, M₀, hA⟩ := hReg.2.2 T
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hRlim : Tendsto (fun R : ℝ => M / R ^ (p - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  obtain ⟨R, hR, hRsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hRlim.eventually_le_const (show 0 < ρ / 24 by positivity))).exists
  let z : ℤ → ℝ := fun i => min (ell i) R
  refine ⟨R, hR, ?_⟩
  have hSmallLim := (((tendsto_rpow_neg_atTop hκ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * D * (3 : ℝ) ^ (1 - κ)))
  simp only [mul_zero] at hSmallLim
  filter_upwards [hDisp, eventually_gt_atTop (0 : ℕ),
    hSmallLim.eventually_le_const (show 0 < ρ / 4 by positivity)] with n hnDisp hn hnSmall
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hz (i : ℤ) : z i ≤ ell i := min_le_left _ _
  have hzR (i : ℤ) : z i ≤ R := min_le_right _ _
  have hMassEnd (j : ℤ) (hj : j ∈ Finset.Icc (2 * (n : ℤ)) (3 * n)) :
      (3 * ρ / 4) * ((j - (n : ℤ) : ℤ) : ℝ) ≤ intervalGapMass (L T) (n : ℤ) j := by
    obtain ⟨hj2, hj3⟩ := Finset.mem_Icc.mp hj
    have hjn : (n : ℤ) ≤ j := by omega
    have hjpos : 0 < j := hnZ.trans_le hjn
    have hdev (k : ℤ) (hk₀ : 0 < k) (hk : k ≤ 3 * (n : ℤ)) :
        |gapPrimitive (L T) k - ρ * (k : ℝ)| ≤ D * ((3 : ℝ) * n) ^ (1 - κ) := by
      have h := hD' k hk₀.ne'
      rw [gapPrimitive_zero, sub_zero, abs_of_pos (Int.cast_pos.mpr hk₀)] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by linarith)) hD)
    have hdelta : 2 * D * ((3 : ℝ) * n) ^ (1 - κ) ≤ (ρ / 4) * (n : ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) hnR.le]
      have he : (n : ℝ) ^ (1 - κ) = n * (n : ℝ) ^ (-κ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR]
        congr 1
      rw [he]
      calc
        _ = (2 * D * (3 : ℝ) ^ (1 - κ) * (n : ℝ) ^ (-κ)) * n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnSmall hnR.le
    have hupper := (abs_le.mp (hdev (n : ℤ) hnZ (by omega))).2
    have hlower := (abs_le.mp (hdev j hjpos hj3)).1
    have hlen : (n : ℝ) ≤ ((j - (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show (n : ℤ) ≤ j - n by omega)
    have hlen' := mul_le_mul_of_nonneg_left hlen (show 0 ≤ ρ / 4 by positivity)
    rw [intervalGapMass_eq_primitive_sub _ hjn]
    push_cast at hlen' ⊢
    simp only [Int.cast_natCast] at hupper
    nlinarith only [hupper, hlower, hdelta, hlen']
  have hBlockEq : gapBlock (3 * (n : ℤ)) = Finset.Ico 0 (3 * (n : ℤ)) := by
    unfold gapBlock
    have hn3 : (0 : ℤ) ≤ 3 * n := by omega
    rw [min_eq_left hn3, max_eq_right hn3]
  have hCard : ((gapBlock (3 * (n : ℤ))).card : ℝ) = 3 * (n : ℝ) := by
    rw [gapBlock_card]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hMoment : (∑ i ∈ Finset.Ico 0 (3 * (n : ℤ)), (L T i) ^ p) ≤ M * (3 * (n : ℝ)) := by
    have hi : (3 * (n : ℤ)) ≠ 0 := by omega
    have h := (hA T le_rfl _ hi).2
    simp only [realGaps_gapPrimitive, gapAverage] at h
    rw [hCard, hBlockEq] at h
    exact ((div_le_iff₀ (by positivity : 0 < 3 * (n : ℝ))).mp h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hLoss (j : ℤ) (hj : j ∈ Finset.Icc (2 * (n : ℤ)) (3 * n)) :
      intervalGapMass (L T) (n : ℤ) j - intervalGapMass z (n : ℤ) j ≤ (ρ / 4) * (n : ℝ) := by
    have hAnn (i : ℤ) : 0 ≤ L T i - ell i := sub_nonneg.mpr (hell i ⟨hsT, le_rfl⟩)
    have hDisp' : (∑ i ∈ Finset.Ico (n : ℤ) j, (L T i - ell i)) ≤ (ρ / 8) * (n : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Finset.mem_Icc.mp hj).2)
        (fun i _ _ => hAnn i)).trans hnDisp
    have hClip (i : ℤ) : ell i - z i ≤ (L T i) ^ p / R ^ (p - 1) :=
      (sub_min_le_rpow_div (hell₀ i) hR hp).trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (hell₀ i) (hell i ⟨hsT, le_rfl⟩)
          (by linarith)) (by positivity))
    have hClipSum : (∑ i ∈ Finset.Ico (n : ℤ) j, (ell i - z i)) ≤ (ρ / 8) * (n : ℝ) := by
      calc
        _ ≤ ∑ i ∈ Finset.Ico (n : ℤ) j, (L T i) ^ p / R ^ (p - 1) := sum_le_sum fun i _ => hClip i
        _ ≤ ∑ i ∈ Finset.Ico 0 (3 * (n : ℤ)), (L T i) ^ p / R ^ (p - 1) :=
          sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (Finset.mem_Icc.mp hj).2)
            (fun i _ _ => div_nonneg (Real.rpow_nonneg (hPos T i).le _) (Real.rpow_nonneg hR.le _))
        _ ≤ (M * (3 * (n : ℝ))) / R ^ (p - 1) := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hMoment (by positivity)
        _ = (M / R ^ (p - 1)) * (3 * (n : ℝ)) := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right hRsmall (show 0 ≤ 3 * (n : ℝ) by positivity)
          nlinarith
    change (∑ i ∈ Finset.Ico (n : ℤ) j, L T i) - (∑ i ∈ Finset.Ico (n : ℤ) j, z i) ≤ _
    rw [Finset.sum_sub_distrib] at hDisp' hClipSum
    linarith
  have hSurplus (j : ℤ) (hj : j ∈ Finset.Icc (2 * (n : ℤ)) (3 * n)) :
      (ρ / 4) * (n : ℝ) ≤ intervalGapMass z (n : ℤ) j - (ρ / 4) * ((j - (n : ℤ) : ℤ) : ℝ) := by
    have hlen : (n : ℝ) ≤ ((j - (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (show (n : ℤ) ≤ j - n by have := (Finset.mem_Icc.mp hj).1; omega)
    have hlen' := mul_le_mul_of_nonneg_left hlen (show 0 ≤ ρ / 2 by positivity)
    linarith [hLoss j hj, hMassEnd j hj]
  obtain ⟨G, hG, hGood, hGcard⟩ := exists_right_gap_anchors_with_card (show (n : ℤ) ≤ 2 * n by omega)
    (show (2 : ℤ) * n ≤ 3 * n by omega) z ell (show 0 ≤ ρ / 4 by positivity) hz hzR hSurplus
  refine ⟨G, hG, hGcard, fun i hi j hj v hv => (hGood i hi j hj).trans ?_⟩
  apply sum_le_sum
  intro k _
  exact hell k hv

end
end InfiniteDyson
