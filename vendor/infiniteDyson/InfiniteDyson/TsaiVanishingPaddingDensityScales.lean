module

public import InfiniteDyson.TsaiVanishingPaddingDensitySizes
public import InfiniteDyson.TsaiVanishingPaddingDensityLimit

/-! Coarsen the partitions in Tsai arXiv:1405.6692v3, (6.27). Exact
multiples give nested blocks. At arbitrary larger scales at most two
small boundary blocks are lost. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Physical endpoints agree exactly at an integral refinement ratio. -/
theorem tsaiBlockBoundary_mul_scale (θ : ℝ) (k ℓ : ℕ) (hℓ : 0 < ℓ) (i : ℤ) :
    tsaiBlockBoundary θ (k*ℓ) i = tsaiBlockBoundary θ k ((ℓ : ℤ)*i) := by
  have hℓ0 : 0 < (ℓ : ℤ) := by exact_mod_cast hℓ
  unfold tsaiBlockBoundary
  have he : (0 ≤ (ℓ : ℤ)*i) ↔ 0 ≤ i := by
    exact mul_nonneg_iff_of_pos_left hℓ0
  by_cases hi : 0 ≤ i
  · simp only [ite_eq_left hi, ite_eq_left (he.mpr hi)]
    push_cast
    ring_nf
  · simp only [ite_eq_right hi, ite_eq_right (mt he.mp hi)]
    push_cast
    ring_nf

/-- All complete fine blocks exactly fill each nested coarse interval. -/
theorem tsaiGapBlock_lower_of_mul_scale
    {θ δ : ℝ} {k ℓ : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hℓ : 0 < ℓ)
    {q : ℤ → ℝ}
    (h : ∀ b : ℤ, δ*(tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, q i) (b : ℤ) :
    δ*(tsaiGapBlock θ (k*ℓ) b).card ≤ ∑ i ∈ tsaiGapBlock θ (k*ℓ) b, q i := by
  let m := tsaiBlockBoundary θ k
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hb : (ℓ : ℤ)*b ≤ (ℓ : ℤ)*(b+1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hh := complete_blocks_mass_lower hm (C := δ) h hb
  have he : ((tsaiGapBlock θ (k*ℓ) b).card : ℝ) =
      (m ((ℓ : ℤ)*(b+1)) : ℝ)-m ((ℓ : ℤ)*b) := by
    have hcard := Int.card_Ico_of_le _ _ (hm.monotone hb)
    unfold tsaiGapBlock
    rw [tsaiBlockBoundary_mul_scale _ _ _ hℓ, tsaiBlockBoundary_mul_scale _ _ _ hℓ]
    exact_mod_cast hcard
  rw [he]
  unfold tsaiGapBlock
  rw [tsaiBlockBoundary_mul_scale _ _ _ hℓ, tsaiBlockBoundary_mul_scale _ _ _ hℓ]
  exact hh

/-- Reflection gives a (closed) containing block for any integer
label, including negative labels at block boundaries. -/
theorem exists_tsai_containing_block {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) (r : ℤ) :
    ∃ b : ℤ, r ∈ Icc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) := by
  let m := tsaiBlockBoundary θ k
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ k
  have hmneg (i : ℤ) : m (-i) = -m i := tsaiBlockBoundary_neg hθ k i
  by_cases hr : 0 ≤ r
  · obtain ⟨b, _, hL, hR⟩ := exists_integerGapBlock_index hm (show m 0 ≤ r by rwa [hm0])
    exact ⟨b, hL, hR.le⟩
  · obtain ⟨b, _, hL, hR⟩ := exists_integerGapBlock_index hm
      (show m 0 ≤ -r by rw [hm0]; omega)
    refine ⟨-(b+1), ?_⟩
    change r ∈ Icc (m (-(b+1))) (m (-(b+1)+1))
    rw [show -(b+1)+1 = -b by omega, hmneg, hmneg]
    exact ⟨by omega, by omega⟩

/-- A label in a signed block has absolute value between the two
endpoints of the associated positive block. -/
private theorem tsaiGapBlock_abs_bounds {θ : ℝ} {k : ℕ}
    (hθ : 1 < θ) (hk : 2 ≤ k) {b r : ℤ}
    (hr : r ∈ Icc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1))) :
    let j := (tsaiGapBlockIndex b : ℤ)
    (tsaiBlockBoundary θ k j : ℝ) ≤ |(r : ℝ)| ∧
      |(r : ℝ)| ≤ (tsaiBlockBoundary θ k (j+1) : ℝ) := by
  let m := tsaiBlockBoundary θ k
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ k
  have hmneg (i : ℤ) : m (-i) = -m i := tsaiBlockBoundary_neg hθ k i
  have hs (j s : ℤ) (hj : 0 ≤ j) (hs : s ∈ Icc (m j) (m (j+1))) :
      (m j : ℝ) ≤ |(s : ℝ)| ∧ |(s : ℝ)| ≤ (m (j+1) : ℝ) := by
    have hs0 : 0 ≤ s := (show 0 ≤ m j by rw [← hm0]; exact hm.monotone hj).trans hs.1
    rw [abs_of_nonneg (by exact_mod_cast hs0)]
    exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  by_cases hb : 0 ≤ b
  · simpa only [tsaiGapBlockIndex, ite_eq_left hb, Int.toNat_of_nonneg hb] using hs b r hb hr
  · have he : 0 ≤ -b-1 := by omega
    have hr' : -r ∈ Icc (m (-b-1)) (m (-b-1+1)) := by
      rw [show -b-1 = -(b+1) by omega, show -(b+1)+1 = -b by omega, hmneg, hmneg]
      exact ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
    simpa only [tsaiGapBlockIndex, ite_eq_right hb, Int.toNat_of_nonneg he, Int.cast_neg, abs_neg] using
      hs (-b-1) (-r) he hr'

/-- A boundary buffer from a scale (k) costs at most a fixed constant
times (k/n) of the length of the containing target block at scale (n). -/
def tsaiScaleRatioConstant (θ : ℝ) : ℝ := (3/2)*θ*3^(θ-1)*2^θ

theorem tsaiGapBlock_touching_scale_ratio_le
    {θ : ℝ} {k n : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n)
    {b j r : ℤ}
    (hcoarse : r ∈ Icc (tsaiBlockBoundary θ n b) (tsaiBlockBoundary θ n (b+1)))
    (hfine : r ∈ Icc (tsaiBlockBoundary θ k j) (tsaiBlockBoundary θ k (j+1))) :
    ((tsaiGapBlock θ k j).card : ℝ) ≤
      (tsaiScaleRatioConstant θ * ((k : ℝ)/(n : ℝ))) * (tsaiGapBlock θ n b).card := by
  let B : ℝ := (tsaiGapBlockIndex b : ℝ)+1
  let J : ℝ := tsaiGapBlockIndex j
  let K : ℝ := k
  let N : ℝ := n
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (show 0 < k by omega)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) (tsaiGapBlockIndex b)]
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hKN : K ≤ N := by dsimp [K, N]; exact_mod_cast hkn
  have hcoarse' := (tsaiGapBlock_abs_bounds hθ hn hcoarse).2
  rw [tsaiBlockBoundary, ite_eq_left (by positivity)] at hcoarse'
  have hfine' := (tsaiGapBlock_abs_bounds hθ hk hfine).1
  rw [tsaiBlockBoundary, ite_eq_left (by positivity)] at hfine'
  push_cast at hcoarse' hfine'
  change |(r : ℝ)| ≤ (⌊(N*B)^θ⌋ : ℝ) at hcoarse'
  change (⌊(K*J)^θ⌋ : ℝ) ≤ |(r : ℝ)| at hfine'
  have hNB : 1 ≤ N*B := one_le_mul_of_one_le_of_one_le hN1 hB
  have hNBθ : 1 ≤ (N*B)^θ := Real.one_le_rpow hNB (by linarith)
  have hpow : (K*J)^θ ≤ 2*(N*B)^θ := by
    have hL := Int.lt_floor_add_one ((K*J)^θ)
    have hU := Int.floor_le ((N*B)^θ)
    linarith
  have he := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ K*J) _) hpow
    (by positivity : 0 ≤ θ⁻¹)
  have hB0 : 0 ≤ B := by linarith
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    Real.rpow_rpow_inv (by positivity : 0 ≤ K*J) (by linarith),
    Real.rpow_rpow_inv (by positivity : 0 ≤ N*B) (by linarith)] at he
  have htwo : (2 : ℝ)^θ⁻¹ ≤ 2 := by
    calc
      _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (inv_le_one_of_one_le₀ hθ.le)
      _ = _ := Real.rpow_one _
  have hlarge := he.trans (mul_le_mul_of_nonneg_right htwo (by positivity : 0 ≤ N*B))
  have hKB : K ≤ N*B := hKN.trans (le_mul_of_one_le_right hN.le hB)
  have hJbound : J+1 ≤ (3*(N/K))*B := by
    have h := (le_div_iff₀ hK).mpr (show (J+1)*K ≤ 3*(N*B) by nlinarith only [hlarge,hKB])
    rwa [show (3*(N*B))/K = (3*(N/K))*B by ring] at h
  have hα : 0 ≤ θ-1 := by linarith
  have hpowJS := Real.rpow_le_rpow (by positivity : 0 ≤ J+1) hJbound hα
  have hupper := (tsaiGapBlock_card_polynomial hθ hk j).2
  have hlower := (tsaiGapBlock_card_polynomial hθ hn b).1
  change ((tsaiGapBlock θ k j).card : ℝ) ≤ (3/2)*K^θ*θ*(J+1)^(θ-1) at hupper
  change N^θ*B^(θ-1) ≤ (2 : ℝ)^θ*(tsaiGapBlock θ n b).card at hlower
  have hKPow : K^θ = K * K^(θ-1) := by
    calc
      _ = K^((1 : ℝ)+(θ-1)) := by congr 1; ring
      _ = K^((1 : ℝ))*K^(θ-1) := Real.rpow_add hK _ _
      _ = _ := by rw [Real.rpow_one]
  have hNPow : N^θ = N * N^(θ-1) := by
    calc
      _ = N^((1 : ℝ)+(θ-1)) := by congr 1; ring
      _ = N^((1 : ℝ))*N^(θ-1) := Real.rpow_add hN _ _
      _ = _ := by rw [Real.rpow_one]
  have heq : (3/2)*K^θ*θ*((3*(N/K))*B)^(θ-1) =
      ((3/2)*θ*3^(θ-1)*(K/N))*(N^θ*B^(θ-1)) := by
    rw [Real.mul_rpow (by positivity) hB0, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
      Real.div_rpow hN.le hK.le, hKPow, hNPow]
    field_simp [hK.ne', hN.ne', (Real.rpow_pos_of_pos hK (θ-1)).ne']
  have hθ0 : 0 ≤ θ := by linarith
  calc
    _ ≤ (3/2)*K^θ*θ*(J+1)^(θ-1) := hupper
    _ ≤ (3/2)*K^θ*θ*((3*(N/K))*B)^(θ-1) := mul_le_mul_of_nonneg_left hpowJS (by positivity)
    _ = ((3/2)*θ*3^(θ-1)*(K/N))*(N^θ*B^(θ-1)) := heq
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlower (by positivity)).trans_eq (by
      unfold tsaiScaleRatioConstant
      change ((3/2)*θ*3^(θ-1)*(K/N))*((2 : ℝ)^θ*(tsaiGapBlock θ n b).card) =
        (((3/2)*θ*3^(θ-1)*2^θ)*(K/N))*(tsaiGapBlock θ n b).card
      ring)

/-- At any larger scale the complete fine blocks lose no more than the
two endpoint blocks, even when the larger scale is not a multiple. -/
theorem tsaiGapBlock_lower_of_scale_ge
    {θ δ : ℝ} {k n : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hkn : k ≤ n)
    {q : ℤ → ℝ} (hq : ∀ i, 0 ≤ q i) (hδ : 0 ≤ δ)
    (h : ∀ b : ℤ, δ*(tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, q i)
    (b : ℤ) :
    (δ*(1-2*tsaiScaleRatioConstant θ*((k : ℝ)/(n : ℝ))))*(tsaiGapBlock θ n b).card ≤
      ∑ i ∈ tsaiGapBlock θ n b, q i := by
  let m := tsaiBlockBoundary θ k
  let m' := tsaiBlockBoundary θ n
  let A := m' b
  let B := m' (b+1)
  let C := tsaiScaleRatioConstant θ*((k : ℝ)/(n : ℝ))
  let N := ((tsaiGapBlock θ n b).card : ℝ)
  have hn : 2 ≤ n := hk.trans hkn
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hm' : StrictMono m' := tsaiBlockBoundary_strictMono hθ hn
  have hAB : A ≤ B := hm'.monotone (by omega)
  have hN : N = (B : ℝ)-A := by
    rw [show N = ((tsaiGapBlock θ n b).card : ℝ) from rfl, tsaiGapBlock_card_real hθ hn,
      Int.cast_sub]
  obtain ⟨p, hp⟩ := exists_tsai_containing_block hθ hk A
  obtain ⟨s, hs⟩ := exists_tsai_containing_block hθ hk B
  have hAp : A ∈ Icc (m' b) (m' (b+1)) := ⟨le_rfl, hAB⟩
  have hBs : B ∈ Icc (m' b) (m' (b+1)) := ⟨hAB, le_rfl⟩
  have hpCost := tsaiGapBlock_touching_scale_ratio_le hθ hk hn hkn hAp hp
  have hsCost := tsaiGapBlock_touching_scale_ratio_le hθ hk hn hkn hBs hs
  rw [tsaiGapBlock_card_real hθ hk, Int.cast_sub] at hpCost hsCost
  have hpLoss : ((m (p+1) : ℝ)-A) ≤ C*N := by
    have hAp' : (m p : ℝ) ≤ A := by exact_mod_cast hp.1
    change ((m (p+1) : ℝ)-m p) ≤ C*N at hpCost
    linarith
  have hsLoss : ((B : ℝ)-m s) ≤ C*N := by
    have hBs' : (B : ℝ) ≤ m (s+1) := by exact_mod_cast hs.2
    change ((m (s+1) : ℝ)-m s) ≤ C*N at hsCost
    linarith
  have hInterior : (1-2*C)*N ≤ (m s : ℝ)-m (p+1) := by
    linarith only [hN, hpLoss, hsLoss]
  rw [show 2*tsaiScaleRatioConstant θ*((k : ℝ)/(n : ℝ)) = 2*C by dsimp [C]; ring]
  change (δ*(1-2*C))*N ≤ ∑ i ∈ Finset.Ico A B, q i
  by_cases hps : p+1 ≤ s
  · have hmass := complete_blocks_mass_lower hm (C := δ) h hps
    have hfin := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hp.2 hs.1)
      (f := q) (fun i _ _ => hq i)
    calc
      _ = δ*((1-2*C)*N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hInterior hδ).trans (hmass.trans hfin)
  · have hzero : ((m s : ℝ)-m (p+1)) ≤ 0 := by
      apply sub_nonpos.mpr
      exact_mod_cast hm.monotone (by omega : s ≤ p+1)
    have hsmall := mul_nonpos_of_nonneg_of_nonpos hδ (hInterior.trans hzero)
    rw [← mul_assoc] at hsmall
    exact hsmall.trans (Finset.sum_nonneg (fun i _ => hq i))

/-- A strict margin at any fixed fine scale persists with any smaller
density at all sufficiently large scales. -/
theorem exists_tsaiGapBlock_large_scale_lower
    {θ δ δ' : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hδ' : 0 ≤ δ') (hδ : δ' < δ) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n ≥ N, ∀ {q : ℤ → ℝ}, (∀ i, 0 ≤ q i) →
      (∀ b : ℤ, δ*(tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, q i) →
      ∀ b : ℤ, δ'*(tsaiGapBlock θ n b).card ≤ ∑ i ∈ tsaiGapBlock θ n b, q i := by
  let C := 2*δ*tsaiScaleRatioConstant θ*(k : ℝ)
  have hδ0 : 0 ≤ δ := hδ'.trans hδ.le
  have hC : 0 ≤ C := by dsimp [C, tsaiScaleRatioConstant]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (C/(δ-δ'))
  refine ⟨max k M, le_max_left _ _, ?_⟩
  intro n hn q hq h b
  have hkn := (le_max_left k M).trans hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right k M).trans hn
  have hLoss : C/(n : ℝ) ≤ δ-δ' := (div_le_iff₀ hn0).mpr
    (by linarith [(div_lt_iff₀ (sub_pos.mpr hδ)).mp (hM.trans_le hnm)])
  have hδle : δ' ≤ δ*(1-2*tsaiScaleRatioConstant θ*((k : ℝ)/(n : ℝ))) := by
    have he : δ*(1-2*tsaiScaleRatioConstant θ*((k : ℝ)/(n : ℝ))) = δ-C/(n : ℝ) := by
      dsimp [C]
      ring
    rw [he]
    linarith
  exact (mul_le_mul_of_nonneg_right hδle (Nat.cast_nonneg (α := ℝ) _)).trans
    (tsaiGapBlock_lower_of_scale_ge hθ hk hkn hq hδ0 h b)

end
end InfiniteDyson
