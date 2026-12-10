module

public import InfiniteDyson.TsaiVanishingPaddingDensityStep
public import InfiniteDyson.TsaiVanishingPaddingDensityScales

/-! The loss at a grid endpoint becomes arbitrarily small by grouping
fine blocks, as in Tsai arXiv:1405.6692v3, Proposition 6.3, (6.27). -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- After one short window, the total loss of a coarse block divided
by its size can be made arbitrarily small by a common refining ratio. -/
theorem exists_tsai_coarse_endpoint_loss
    {β θ ρ C Γ Cb ε : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (hΓsmall : Γ ≤ ρ/2) (hCb : 0 ≤ Cb)
    (hε : 0 < ε) (T : Time) :
    ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ ∀ ℓ ≥ ℓ₀, ∀ {k : ℕ}, 2 ≤ k →
      ∀ {Y : Time → ℤ → ℝ} {B : ℤ → Time → ℝ} {q : ℤ → ℝ} {u₀ u₁ : Time},
      u₀ ≤ u₁ → u₁ ≤ T →
      TsaiPaddingWindowControl Y B q β θ k u₀ u₁ C Γ Cb →
      (∀ b : ℤ, ρ*(tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, Y u₁ i) →
      ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ (k*ℓ) b, Y u₀ i) -
        (∑ i ∈ tsaiGapBlock θ (k*ℓ) b, Y u₁ i) ≤ ε*(tsaiGapBlock θ (k*ℓ) b).card := by
  let R := (2 : ℝ)^(θ+2)
  let a := ρ/(4*(1+R))
  let K := tsaiScaleRatioConstant θ
  let C₀ := C*(1+2*K)
  let εI := ε / (3*(1+β*(T : ℝ)))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 0 ≤ K := by dsimp [K, tsaiScaleRatioConstant]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hεI : 0 < εI := by dsimp [εI]; positivity
  obtain ⟨Nlog, _, hlog⟩ := exists_summedGapLower_log_threshold hC₀ ha hεI
  obtain ⟨NB, _, hBrown⟩ := exists_tsai_brownian_size_threshold
    (show 0 ≤ 4*Cb*Real.sqrt K by positivity) (show 0 < ε/3 by positivity)
  obtain ⟨scale, hscale, hcards⟩ := exists_tsaiGapBlock_uniform_card_threshold hθ (max Nlog NB)
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2*Γ*K/(ε/3))
  refine ⟨max scale L₀, by omega, ?_⟩
  intro ℓ hℓ k hk Y B q u₀ u₁ hu huT h hlow b
  have hℓpos : 0 < ℓ := by omega
  have hℓone : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ from hℓpos)
  have hℓpos' : (0 : ℝ) < ℓ := zero_lt_one.trans_le hℓone
  have hkℓ : k ≤ k*ℓ := by exact Nat.le_mul_of_pos_right _ hℓpos
  have hcoarse : scale ≤ k*ℓ :=
    (le_max_left _ _).trans (hℓ.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hkℓlarge : 2 ≤ k*ℓ := hk.trans hkℓ
  have hΓK : 2*Γ*K*((ℓ : ℝ)⁻¹) ≤ ε/3 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hℓpos').mpr
    have hLℓ : (L₀ : ℝ) ≤ ℓ := by exact_mod_cast (le_max_right scale L₀).trans hℓ
    have hB := (div_lt_iff₀ (show 0 < ε/3 by positivity)).mp (hL₀.trans_le hLℓ)
    linarith
  let m := tsaiBlockBoundary θ k
  let m' := tsaiBlockBoundary θ (k*ℓ)
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hm' : StrictMono m' := tsaiBlockBoundary_strictMono hθ hkℓlarge
  let L := (ℓ : ℤ)*b
  let U := (ℓ : ℤ)*(b+1)
  have hL : m' b = m L := tsaiBlockBoundary_mul_scale _ _ _ hℓpos _
  have hU : m' (b+1) = m U := tsaiBlockBoundary_mul_scale _ _ _ hℓpos _
  have hLU : m L < m U := by rw [← hL, ← hU]; exact hm' (by omega)
  have hLU' : L < U := hm.lt_iff_lt.mp hLU
  let n := (tsaiGapBlock θ (k*ℓ) b).card
  let nL := (tsaiGapBlock θ k (L-1)).card
  let nR := (tsaiGapBlock θ k U).card
  have hLtouch : m L ∈ Icc (m (L-1)) (m (L-1+1)) := by
    rw [show L-1+1 = L by omega]
    exact ⟨hm.monotone (by omega), le_rfl⟩
  have hRtouch : m U ∈ Icc (m U) (m (U+1)) := ⟨le_rfl, hm.monotone (by omega)⟩
  have hLc : m L ∈ Icc (m' b) (m' (b+1)) := ⟨hL.le, hLU.le.trans hU.ge⟩
  have hUc : m U ∈ Icc (m' b) (m' (b+1)) := ⟨hL.trans_le hLU.le, hU.ge⟩
  have hnL : (nL : ℝ) ≤ (K*(ℓ : ℝ)⁻¹)*(n : ℝ) := by
    have hh := tsaiGapBlock_touching_scale_ratio_le hθ hk hkℓlarge hkℓ hLc hLtouch
    rw [Nat.cast_mul] at hh
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [show (k : ℝ)/((k : ℝ)*(ℓ : ℝ)) = (ℓ : ℝ)⁻¹ by field_simp] at hh
    exact hh
  have hnR : (nR : ℝ) ≤ (K*(ℓ : ℝ)⁻¹)*(n : ℝ) := by
    have hh := tsaiGapBlock_touching_scale_ratio_le hθ hk hkℓlarge hkℓ hUc hRtouch
    rw [Nat.cast_mul] at hh
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [show (k : ℝ)/((k : ℝ)*(ℓ : ℝ)) = (ℓ : ℝ)⁻¹ by field_simp] at hh
    exact hh
  have hnL' : (nL : ℝ) ≤ K*(n : ℝ) := hnL.trans (by
    have h := inv_le_one_of_one_le₀ hℓone
    have h' := mul_le_mul_of_nonneg_left h hK
    rw [mul_one] at h'
    exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
  have hnR' : (nR : ℝ) ≤ K*(n : ℝ) := hnR.trans (by
    have h := inv_le_one_of_one_le₀ hℓone
    have h' := mul_le_mul_of_nonneg_left h hK
    rw [mul_one] at h'
    exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
  let ell := fun i => gapPrefixInf (fun t => Y t i) u₀ u₁
  have hell (i : ℤ) : 0 ≤ ell i := gapPrefixInf_nonneg hu (fun t => (h.pos t i).le)
  have hback (i : ℤ) : Y u₁ i - ell i ≤ q i := by
    apply sub_le_comm.mp
    apply le_csInf ⟨Y u₀ i, mem_image_of_mem (fun t => Y t i)
      (show u₀ ∈ Icc u₀ u₁ from ⟨le_rfl, hu⟩)⟩
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_comm.mp (h.increment i v hv u₁ ⟨hv.2, le_rfl⟩)
  have hdense (j : ℤ) : (ρ/2)*(tsaiGapBlock θ k j).card ≤ intervalGapMass ell (m j) (m (j+1)) := by
    have hs := Finset.sum_le_sum (s := tsaiGapBlock θ k j) (fun i _ => hback i)
    rw [Finset.sum_sub_distrib] at hs
    have hΓj := (h.cap_block j).trans (mul_le_mul_of_nonneg_right hΓsmall (Nat.cast_nonneg _))
    change _ ≤ ∑ i ∈ tsaiGapBlock θ k j, ell i
    linarith only [hs, hΓj, hlow j]
  obtain ⟨r, hr, hrD⟩ := (exists_tsai_intervalInf_anchors hθ hk hρ ell hell hdense (L-1)).2
  obtain ⟨s, hs, hsD⟩ := (exists_tsai_intervalInf_anchors hθ hk hρ ell hell hdense U).1
  rw [show L-1+1 = L by omega] at hr
  have hr0 := (Finset.mem_Ioc.mp hr).1
  have hr1 := (Finset.mem_Ioc.mp hr).2
  have hs0 := (Finset.mem_Ico.mp hs).1
  have hs1 := (Finset.mem_Ico.mp hs).2
  have hrs := hr1.trans_lt (hLU.trans_le hs0)
  have htarget : tsaiGapBlock θ (k*ℓ) b = Finset.Ico (m L) (m U) := by
    change Finset.Ico (m' b) (m' (b+1)) = _
    rw [hL, hU]
  have hJ : tsaiGapBlock θ (k*ℓ) b ⊆ Finset.Ico r s := by
    rw [htarget]
    exact Finset.Ico_subset_Ico hr1 hs0
  have hBuf : Finset.Ico r s \ tsaiGapBlock θ (k*ℓ) b ⊆
      tsaiGapBlock θ k (L-1) ∪ tsaiGapBlock θ k U := by
    intro i hi
    obtain ⟨hri, his⟩ := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1
    have hnot := (Finset.mem_sdiff.mp hi).2
    rw [htarget, Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hli | hui
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_Ico.mpr
      exact ⟨hr0.le.trans hri, by simpa only [show L-1+1 = L by omega] using hli⟩
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr ⟨hui, his.trans hs1⟩))
  have hdis : Disjoint (tsaiGapBlock θ k (L-1)) (tsaiGapBlock θ k U) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨_, hh⟩ := Finset.mem_Ico.mp hi
    rw [show L-1+1 = L by omega] at hh
    exact hh.not_ge (hLU.le.trans (Finset.mem_Ico.mp hi').1)
  have hBufMass := Finset.sum_le_sum_of_subset_of_nonneg hBuf (fun i _ _ => h.cap_nonneg i)
  rw [Finset.sum_union hdis] at hBufMass
  have hQ : (∑ i ∈ Finset.Ico r s \ tsaiGapBlock θ (k*ℓ) b, q i) ≤ (ε/3)*(n : ℝ) := by
    have h₁ := (h.cap_block (L-1)).trans (mul_le_mul_of_nonneg_left hnL hΓ)
    have h₂ := (h.cap_block U).trans (mul_le_mul_of_nonneg_left hnR hΓ)
    have htotal := mul_le_mul_of_nonneg_right hΓK (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hBufMass, h₁, h₂, htotal]
  have hnEq : (n : ℝ) = (m U : ℝ)-m L := by
    have he : n = (Finset.Ico (m L) (m U)).card := congrArg Finset.card htarget
    rw [he]
    exact_mod_cast Int.card_Ico_of_le _ _ hLU.le
  have hnLEq : (nL : ℝ) = (m L : ℝ)-m (L-1) := by
    dsimp [nL, tsaiGapBlock]
    rw [show L-1+1 = L by omega]
    exact_mod_cast Int.card_Ico_of_le _ _ (hr0.le.trans hr1)
  have hnREq : (nR : ℝ) = (m (U+1) : ℝ)-m U := by
    dsimp [nR, tsaiGapBlock]
    exact_mod_cast Int.card_Ico_of_le _ _ (hm.monotone (by omega : U ≤ U+1))
  have hSpan (v : Time) (hv : v ∈ Icc u₀ u₁) : intervalGapMass (Y v) r s ≤ C₀*(n : ℝ) := by
    have hW : ((m (U+1) : ℝ)-m (L-1)) ≤ (1+2*K)*(n : ℝ) := by
      rw [hnLEq] at hnL'
      rw [hnREq] at hnR'
      linarith only [hnEq, hnL', hnR']
    calc
      _ ≤ intervalGapMass (Y v) (m (L-1)) (m (U+1)) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico hr0.le hs1.le) (fun i _ _ => (h.pos v i).le)
      _ ≤ C*((m (U+1) : ℝ)-m (L-1)) := complete_blocks_mass_upper hm
        (h.mass_upper v hv) (by omega)
      _ ≤ C₀*(n : ℝ) := (mul_le_mul_of_nonneg_left hW hC).trans_eq (by dsimp [C₀]; ring)
  have hforce (v : Time) (hv : v ∈ Icc u₀ u₁) :
      -2*(εI*(n : ℝ)) ≤ tsaiSummedAbsoluteDrift Y r s v := by
    let x := gapPrimitive (Y v)
    have hx : StrictMono x := strictMono_int_of_lt_succ (fun i => sub_pos.mp
      (by change 0 < realGaps x i; rw [realGaps_gapPrimitive]; exact h.pos _ _))
    have hZ := sub_pos.mpr (hx hrs)
    have hspan := hSpan v hv
    rw [intervalGapMass_eq_primitive_sub _ hrs.le] at hspan
    have hcmp {i j : ℤ} (hij : i ≤ j) : intervalGapMass ell i j ≤ x j-x i := by
      rw [← intervalGapMass_eq_primitive_sub (Y v) hij]
      exact Finset.sum_le_sum (fun a _ => gapPrefixInf_le (h.continuous a) hv)
    apply (sum_absoluteAdjacentGapDrift_bounds hx hrs (fun i _ => h.summable v i) ?_).1
    intro k₀ hK₀
    have hrK : -(k₀ : ℤ) ≤ r := (Finset.mem_Icc.mp (hK₀ (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩))).1
    have hsK : s ≤ (k₀ : ℤ) := (Finset.mem_Icc.mp (hK₀ (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩))).2
    have hbound := summedGapLower_le_log hrK hrs hsK (hx.strictMonoOn _) ha
      (fun i hi => (hrD i (Finset.mem_Ico.mp hi).2).trans (hcmp (Finset.mem_Ico.mp hi).2.le))
      (fun i hi => (hsD i (Finset.mem_Ioc.mp hi).1).trans (hcmp (Finset.mem_Ioc.mp hi).1.le))
    exact hbound.trans (hlog n ((le_max_left _ _).trans (hcards (k*ℓ) hcoarse b))
      (x s-x r) hZ.le hspan)
  have hrB : r ∈ Finset.Icc (m (L-1)) (m (L-1+1)) := Finset.mem_Icc.mpr
    ⟨hr0.le, by simpa only [show L-1+1 = L by omega] using hr1⟩
  have hsB : s ∈ Finset.Icc (m U) (m (U+1)) := Finset.mem_Icc.mpr ⟨hs0, hs1.le⟩
  have hnoise (v : Time) (hv : v ≤ u₁) :
      |(B s v - B s u₀) - (B r v - B r u₀)| ≤ (ε/3)*(n : ℝ) := by
    have hLq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnL') hCb
    have hRq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnR') hCb
    rw [Real.sqrt_mul hK] at hLq hRq
    have hsum := (abs_sub (B s v-B s u₀) (B r v-B r u₀)).trans
      (add_le_add (abs_sub (B s v) (B s u₀)) (abs_sub (B r v) (B r u₀)))
    have hbrown := hBrown n ((le_max_right _ _).trans (hcards (k*ℓ) hcoarse b))
    linarith only [hsum, hLq, hRq, hbrown, h.brownian _ _ hrB v hv,
      h.brownian _ _ hrB u₀ hu, h.brownian _ _ hsB v hv, h.brownian _ _ hsB u₀ hu]
  have he := h.evolution r s hrs.le u₀ u₁
  have hd := buffered_summedGap_evolution_lower (u₁ := u₁) ⟨hu, le_rfl⟩ hβ
    (mul_nonneg hεI.le (Nat.cast_nonneg _)) (tsaiGapBlock θ (k*ℓ) b) hJ he.1 hforce he.2
    (hnoise u₁ le_rfl) q (fun i _ => h.increment i u₀ ⟨le_rfl, hu⟩ u₁ ⟨hu, le_rfl⟩)
  have htime : β*((u₁ : ℝ)-u₀)*εI ≤ ε/3 := by
    have hb : β*((u₁ : ℝ)-u₀) ≤ 1+β*(T : ℝ) := by
      have hcoe : (u₁ : ℝ) ≤ T := huT
      have hb := mul_le_mul_of_nonneg_left (show (u₁ : ℝ)-u₀ ≤ T by linarith [u₀.coe_nonneg]) hβ
      linarith
    have hh := mul_le_mul_of_nonneg_right hb hεI.le
    have heq : (1+β*(T : ℝ))*εI = ε/3 := by dsimp [εI]; field_simp
    rwa [heq] at hh
  have htn := mul_le_mul_of_nonneg_right htime (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hd, hQ, htn]

end
end InfiniteDyson
