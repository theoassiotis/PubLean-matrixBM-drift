module

public import InfiniteDyson.TsaiVanishingPaddingDensityWindow

/-! Tsai's first-contact argument on a single time window. The monitored
block interval is finite. The distant anchors may have a density depending
on the padding, but all block sizes and errors in the conclusion are
independent of it. See arXiv:1405.6692v3, Proposition 6.2. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Arbitrarily distant one-sided anchors for the coordinatewise compact
infimum of a padded system, the input in Tsai (6.11). -/
def TsaiCompactTailAnchors (Y : Time → ℤ → ℝ) (T : Time) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a b : ℤ, ∃ L ≤ a, ∃ R ≥ b,
    let l := fun i => gapPrefixInf (fun t => Y t i) 0 T
    (∀ i < L, c*((L-i : ℤ) : ℝ) ≤ intervalGapMass l i L) ∧
    (∀ i > R, c*((i-R : ℤ) : ℝ) ≤ intervalGapMass l R i)

/-- A dominated continuous path and a longer horizon can supply the
anchors for the receiving solution without transporting its filtration. -/
theorem TsaiCompactTailAnchors.mono {Y Z : Time → ℤ → ℝ} {S T : Time}
    (h : TsaiCompactTailAnchors Y T) (hST : S ≤ T)
    (hY : ∀ i, Continuous (fun t => Y t i))
    (hdom : ∀ t ≤ S, ∀ i, Y t i ≤ Z t i) : TsaiCompactTailAnchors Z S := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  intro a b
  obtain ⟨L, hL, R, hR, hl, hr⟩ := h a b
  have hs (i : ℤ) : gapPrefixInf (fun t => Y t i) 0 T ≤ gapPrefixInf (fun t => Z t i) 0 S := by
    apply le_csInf ⟨Z 0 i, mem_image_of_mem (fun t => Z t i)
      (show (0 : Time) ∈ Icc 0 S from ⟨le_rfl, zero_le⟩)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (gapPrefixInf_le (hY i) ⟨ht.1, ht.2.trans hST⟩).trans (hdom t ht.2 i)
  exact ⟨L, hL, R, hR,
    fun i hi => (hl i hi).trans (Finset.sum_le_sum (fun j _ => hs j)),
    fun i hi => (hr i hi).trans (Finset.sum_le_sum (fun j _ => hs j))⟩

/-- The summed absolutely convergent adjacent drift of a finite interval. -/
def tsaiSummedAbsoluteDrift (Y : Time → ℤ → ℝ) (r s : ℤ) (t : Time) : ℝ :=
  ∑ i ∈ Finset.Ico r s, absoluteAdjacentGapDrift (gapPrimitive (Y t)) i

/-- The deterministic data for a short block window, all supplied by the
absolute gap equation and the common free Bessel and Brownian estimates. -/
structure TsaiPaddingWindowControl (Y : Time → ℤ → ℝ) (B : ℤ → Time → ℝ)
    (q : ℤ → ℝ) (β θ : ℝ) (k : ℕ) (u₀ u₁ : Time) (C Γ Cb : ℝ) : Prop where
  pos : ∀ t i, 0 < Y t i
  continuous : ∀ i, Continuous (fun t => Y t i)
  summable : ∀ t i, Summable (gapCompressionTerm (gapPrimitive (Y t)) i)
  evolution : ∀ r s : ℤ, r ≤ s → ∀ u v : Time,
    IntervalIntegrable (fun w : ℝ => tsaiSummedAbsoluteDrift Y r s w.toNNReal) volume (u : ℝ) (v : ℝ) ∧
    intervalGapMass (Y v) r s - intervalGapMass (Y u) r s =
      (B s v-B s u) - (B r v-B r u) +
        β/2 * ∫ w in (u : ℝ)..(v : ℝ), tsaiSummedAbsoluteDrift Y r s w.toNNReal
  increment : ∀ i, ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc u u₁, Y v i - Y u i ≤ q i
  cap_nonneg : ∀ i, 0 ≤ q i
  cap_block : ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ k b, q i) ≤ Γ*(tsaiGapBlock θ k b).card
  mass_upper : ∀ t ∈ Icc u₀ u₁, ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ k b, Y t i) ≤ C*(tsaiGapBlock θ k b).card
  brownian : ∀ b i : ℤ, i ∈ Finset.Icc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b+1)) →
    ∀ t ≤ u₁, |B i t| ≤ Cb*Real.sqrt ((tsaiGapBlock θ k b).card : ℝ)

/-- A large block makes the endpoint Brownian term negligible per gap. -/
theorem exists_tsai_brownian_size_threshold {F ε : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, F*Real.sqrt (n : ℝ) ≤ ε*n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((F/ε)^2)
  refine ⟨N, ?_, ?_⟩
  · have hpos : 0 < (N : ℝ) := (sq_nonneg _).trans_lt hN
    exact_mod_cast hpos
  intro n hn
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hs : F/ε ≤ Real.sqrt (n : ℝ) := by
    have hh := Real.sqrt_le_sqrt (hN.le.trans hnr)
    rwa [Real.sqrt_sq (div_nonneg hF hε.le)] at hh
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hs)
    (Real.sqrt_nonneg (n : ℝ))
  rw [mul_comm (Real.sqrt (n : ℝ)) ε, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hh
  exact hh

private theorem TsaiPaddingWindowControl.mass_lower_of_exterior
    {Y : Time → ℤ → ℝ} {B : ℤ → Time → ℝ} {q : ℤ → ℝ} {β θ : ℝ} {k : ℕ} {u₀ u₁ : Time}
    {C Γ Cb : ℝ} (h : TsaiPaddingWindowControl Y B q β θ k u₀ u₁ C Γ Cb)
    (hβ : 0 ≤ β) (hθ : 1 < θ) (hk : 2 ≤ k) (hΓ : 0 ≤ Γ) (hCb : 0 ≤ Cb)
    {b r s : ℤ} {u : Time} (hu : u ∈ Icc u₀ u₁)
    (hr : r ∈ Icc (tsaiBlockBoundary θ k (b-2)) (tsaiBlockBoundary θ k b))
    (hs : s ∈ Icc (tsaiBlockBoundary θ k (b+1)) (tsaiBlockBoundary θ k (b+3)))
    {ε εB : ℝ} (hε : 0 ≤ ε)
    (hnoise : (4*Cb*(2 : ℝ)^(θ+2))*Real.sqrt ((tsaiGapBlock θ k b).card : ℝ) ≤
      εB*(tsaiGapBlock θ k b).card)
    (hforce : ∀ t ∈ Icc u₀ u, -2*(ε*(tsaiGapBlock θ k b).card) ≤ tsaiSummedAbsoluteDrift Y r s t) :
    (∑ i ∈ tsaiGapBlock θ k b, Y u₀ i) - (∑ i ∈ tsaiGapBlock θ k b, Y u i) ≤
      (β*((u₁ : ℝ)-u₀)*ε+εB+4*Γ*((2 : ℝ)^(θ+2))^2)*(tsaiGapBlock θ k b).card := by
  have hJ : tsaiGapBlock θ k b ⊆ Finset.Ico r s := Finset.Ico_subset_Ico hr.2 hs.1
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have hrs : r ≤ s := hr.2.trans ((hm (show b < b+1 by omega)).le.trans hs.1)
  have heq := h.evolution r s hrs u₀ u
  have hnoise' := (tsaiBlock_buffer_noise_le hθ hk hr hs hCb (hu.1.trans hu.2) hu.2 h.brownian).trans hnoise
  have hmass := buffered_summedGap_evolution_lower ⟨hu.1, le_rfl⟩ hβ
    (mul_nonneg hε (Nat.cast_nonneg _)) (tsaiGapBlock θ k b) hJ heq.1 hforce heq.2 hnoise' q
    (fun i _ => h.increment i u₀ ⟨le_rfl, hu.1.trans hu.2⟩ u hu)
  have hbuf := tsaiBlock_buffer_sum_le hθ hk h.cap_nonneg hΓ h.cap_block hr hs
  have htime := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show (u : ℝ) ≤ u₁ from hu.2) (u₀ : ℝ)) hβ)
    (mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (tsaiGapBlock θ k b).card))
  linarith only [hmass, hbuf, htime]

/-- A fixed minimum block size guarantees strict persistence above the
chosen threshold on a whole compact window. The width depends on the
common upper block mass and on the chosen error budget, with no
quantitative dependence on the density of the individual padded system. -/
theorem exists_tsai_padding_window_card_threshold
    {β θ ρ C Γ Cb ε εB : ℝ} (hβ : 0 ≤ β) (hθ : 1 < θ) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (hΓsmall : Γ ≤ ρ/2) (hCb : 0 ≤ Cb)
    (hε : 0 < ε) (hεB : 0 < εB) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {k : ℕ}, 2 ≤ k → (∀ b : ℤ, n₀ ≤ (tsaiGapBlock θ k b).card) →
      ∀ {Y : Time → ℤ → ℝ} {B : ℤ → Time → ℝ} {q : ℤ → ℝ} {u₀ u₁ : Time}
        {d : ℝ},
        TsaiPaddingWindowControl Y B q β θ k u₀ u₁ C Γ Cb →
        TsaiCompactTailAnchors Y u₁ →
        β*((u₁ : ℝ)-u₀)*ε+εB+4*Γ*((2 : ℝ)^(θ+2))^2 < d-ρ →
        (∀ b : ℤ, d*(tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, Y u₀ i) →
        ∀ t ∈ Icc u₀ u₁, ∀ b : ℤ, ρ*(tsaiGapBlock θ k b).card < ∑ i ∈ tsaiGapBlock θ k b, Y t i := by
  let R₀ := (2 : ℝ)^(θ+2)
  let a := ρ/(4*(1+R₀))/(1+R₀)
  let C₀ := 5*C*R₀^2
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨Nlog, hNlog, hlog⟩ := exists_summedGapLower_log_threshold hC₀ ha (by positivity : 0 < ε/2)
  obtain ⟨NB, _, hBrown⟩ := exists_tsai_brownian_size_threshold
    (show 0 ≤ 4*Cb*R₀ by positivity) hεB
  refine ⟨max Nlog NB, hNlog.trans_le (le_max_left _ _), ?_⟩
  intro k hk hcard Y B q u₀ u₁ d h hTail hbudget hstart t ht b
  by_contra! hbad
  let m := tsaiBlockBoundary θ k
  have hm : StrictMono m := tsaiBlockBoundary_strictMono hθ hk
  have hm0 : m 0 = 0 := tsaiBlockBoundary_zero hθ k
  have hmneg (i : ℤ) : m (-i) = -m i := tsaiBlockBoundary_neg hθ k i
  obtain ⟨c, hc, htail⟩ := hTail
  let c₀ := min a c
  have hc₀ : 0 < c₀ := lt_min ha hc
  obtain ⟨Nfar, _, hlogFar⟩ := exists_summedGapLower_log_threshold hC₀ hc₀ hε
  obtain ⟨Bfar, hBfar⟩ := exists_tsaiGapBlock_card_le_at_large_label hθ hk Nfar
  obtain ⟨μ, hμ⟩ := exists_nat_gt ((C₀/c₀^2)/(ε/2))
  have hμposReal : 0 < (μ : ℝ) := (div_nonneg (by positivity) (by positivity)).trans_lt hμ
  have hμpos : 0 < μ := by exact_mod_cast hμposReal
  have htailBudget : (C₀/c₀^2)*(μ : ℝ)⁻¹ ≤ ε/2 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hμposReal).mpr
      (by linarith [(div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hμ])
  let M : ℤ := max (Bfar : ℤ) (b.natAbs : ℤ) + 5
  have hM : 0 < M := by dsimp [M]; omega
  obtain ⟨L, hL, R, hR, hLeftTail, hRightTail⟩ := htail (m (-M)-(μ : ℤ)) (m M+(μ : ℤ))
  have hL0 : m 0 ≤ -L := by
    have hh := hm (show -M < 0 by omega)
    rw [hm0] at hh ⊢
    omega
  have hR0 : m 0 ≤ R := by
    have hh := hm hM
    omega
  obtain ⟨p₀, _, hpLo, hpHi⟩ := exists_integerGapBlock_index hm hL0
  obtain ⟨pR, _, hqLo, hqHi⟩ := exists_integerGapBlock_index hm hR0
  let p := -p₀
  let qR := pR
  have hLp : L ∈ Icc (m (p-1)) (m p) := by
    change L ∈ Icc (m (-p₀-1)) (m (-p₀))
    rw [show -p₀-1 = -(p₀+1) by omega, hmneg, hmneg]
    exact ⟨by omega, by omega⟩
  have hp : p ≤ -M := by
    have hh : m M ≤ -L := by rw [hmneg] at hL; omega
    have hp' : M ≤ p₀ := by
      by_contra! hlt
      exact hpHi.not_ge (hh.trans' (hm.monotone (show p₀+1 ≤ M by omega)))
    dsimp [p]
    omega
  have hq : M ≤ qR := by
    by_contra! hlt
    have hh := hm.monotone (show pR+1 ≤ M by omega)
    exact hqHi.not_ge (hh.trans (by omega))
  have hb : b ∈ Finset.Ico p qR := by
    have hr : b ≤ (b.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    have hl : -(b.natAbs : ℤ) ≤ b := by rw [Int.natCast_natAbs]; exact neg_abs_le _
    apply Finset.mem_Ico.mpr
    dsimp [M] at hp hq
    omega
  let n (j : ℤ) : ℕ := (tsaiGapBlock θ k j).card
  have hn (j : ℤ) : 0 < (n j : ℝ) := by
    have hnj : 0 < n j := hNlog.trans_le ((le_max_left _ _).trans (hcard j))
    exact_mod_cast hnj
  have hbudget0 : 0 ≤ β*((u₁ : ℝ)-u₀)*ε+εB+4*Γ*R₀^2 := by
    have hw : 0 ≤ (u₁ : ℝ)-u₀ := sub_nonneg.mpr (show (u₀ : ℝ) ≤ u₁ from ht.1.trans ht.2)
    positivity
  have hinit (j : ℤ) (_ : j ∈ Finset.Ico p qR) :
      ρ*(n j : ℝ) < ∑ i ∈ tsaiGapBlock θ k j, Y u₀ i :=
    (mul_lt_mul_of_pos_right (by linarith) (hn j)).trans_le (hstart j)
  obtain ⟨u, hu, hcontact, j, hj, hfailed⟩ := finite_first_level_contact
    (Finset.Ico p qR) (fun j u => ∑ i ∈ tsaiGapBlock θ k j, Y u i)
    (fun j => ρ*(n j : ℝ)) u₀ u₁
    (fun j _ => continuous_finsetSum _ (fun i _ => h.continuous i)) hinit ⟨b, hb, t, ht, hbad⟩
  have huu : u ∈ Icc u₀ u₁ := ⟨hu.1.le, hu.2⟩
  let l := fun i => gapPrefixInf (fun v => Y v i) u₀ u
  let l₀ := fun i => gapPrefixInf (fun v => Y v i) 0 u₁
  have hl (i : ℤ) : 0 ≤ l i := gapPrefixInf_nonneg hu.1.le (fun v => (h.pos v i).le)
  have hcompare (i : ℤ) : l₀ i ≤ l i := by
    apply le_csInf ⟨Y u₀ i, mem_image_of_mem (fun v => Y v i)
      (show u₀ ∈ Icc u₀ u from ⟨le_rfl, hu.1.le⟩)⟩
    rintro _ ⟨v, hv, rfl⟩
    exact gapPrefixInf_le (h.continuous i) ⟨zero_le, hv.2.trans hu.2⟩
  have hback (i : ℤ) : Y u i-l i ≤ q i := by
    apply sub_le_comm.mp
    apply le_csInf ⟨Y u₀ i, mem_image_of_mem (fun v => Y v i)
      (show u₀ ∈ Icc u₀ u from ⟨le_rfl, hu.1.le⟩)⟩
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_comm.mp (h.increment i v ⟨hv.1, hv.2.trans hu.2⟩ u ⟨hv.2, hu.2⟩)
  have hdense (b' : ℤ) (hb' : b' ∈ Finset.Ico p qR) :
      (ρ/2)*(tsaiGapBlock θ k b').card ≤ intervalGapMass l (m b') (m (b'+1)) := by
    have hsum := Finset.sum_le_sum (s := tsaiGapBlock θ k b') (fun i _ => hback i)
    rw [Finset.sum_sub_distrib] at hsum
    have hcap := (h.cap_block b').trans (mul_le_mul_of_nonneg_right hΓsmall (Nat.cast_nonneg _))
    have hh := hcontact b' hb'
    change _ ≤ ∑ i ∈ tsaiGapBlock θ k b', l i
    linarith only [hsum, hcap, hh]
  have hLT : ∀ i < L, c*((L-i : ℤ) : ℝ) ≤ intervalGapMass l i L := fun i hi =>
    (hLeftTail i hi).trans (Finset.sum_le_sum (fun j _ => hcompare j))
  have hRT : ∀ i > R, c*((i-R : ℤ) : ℝ) ≤ intervalGapMass l R i := fun i hi =>
    (hRightTail i hi).trans (Finset.sum_le_sum (fun j _ => hcompare j))
  obtain ⟨r, hr, hrGlobal, hrBulk⟩ := exists_tsai_spliced_left_anchor hθ hk hρ hl hdense hLp hc hLT hj
  obtain ⟨s, hs, hsGlobal, hsBulk⟩ := exists_tsai_spliced_right_anchor hθ hk hρ hl hdense
    (show R ∈ Icc (m qR) (m (qR+1)) from ⟨hqLo, hqHi.le⟩) hc hRT hj
  have hrs : r < s := hr.2.trans_lt ((hm (show j < j+1 by omega)).trans_le hs.1)
  have hforce (v : Time) (hv : v ∈ Icc u₀ u) :
      -2*(ε*(n j : ℝ)) ≤ tsaiSummedAbsoluteDrift Y r s v := by
    let x := gapPrimitive (Y v)
    have hv' : v ∈ Icc u₀ u₁ := ⟨hv.1, hv.2.trans hu.2⟩
    have hx : StrictMono x := strictMono_int_of_lt_succ (fun i => sub_pos.mp
      (by change 0 < realGaps x i; rw [realGaps_gapPrimitive]; exact h.pos _ _))
    have hZ := sub_pos.mpr (hx hrs)
    have hspan := tsaiBlock_buffered_span_le hθ hk (fun i => (h.pos v i).le) hC (h.mass_upper v hv') hr hs
    rw [intervalGapMass_eq_primitive_sub _ hrs.le] at hspan
    change x s-x r ≤ C₀*(n j : ℝ) at hspan
    have hlower {i i' : ℤ} (hii' : i ≤ i') : intervalGapMass l i i' ≤ x i'-x i := by
      rw [← intervalGapMass_eq_primitive_sub (Y v) hii']
      exact Finset.sum_le_sum (fun i _ => gapPrefixInf_le (h.continuous i) hv)
    have hGL (i : ℤ) (hi : i < r) : c₀*((r-i : ℤ) : ℝ) ≤ x r-x i :=
      (hrGlobal i hi).trans (hlower hi.le)
    have hGR (i : ℤ) (hi : i > s) : c₀*((i-s : ℤ) : ℝ) ≤ x i-x s :=
      (hsGlobal i hi).trans (hlower hi.le)
    have hExt (K : ℕ) (hK : Finset.Icc r s ⊆ labelBlock K) :
        summedGapLower (labelBlock K) x r s ≤ ε*(n j : ℝ) := by
      have hrK : -(K : ℤ) ≤ r := (Finset.mem_Icc.mp (hK (Finset.mem_Icc.mpr ⟨le_rfl, hrs.le⟩))).1
      have hsK : s ≤ (K : ℤ) := (Finset.mem_Icc.mp (hK (Finset.mem_Icc.mpr ⟨hrs.le, le_rfl⟩))).2
      by_cases hFar : Nfar ≤ n j
      · have hh := summedGapLower_le_log hrK hrs hsK (hx.strictMonoOn _) hc₀
          (fun i hi => hGL i (Finset.mem_Ico.mp hi).2) (fun i hi => hGR i (Finset.mem_Ioc.mp hi).1)
        exact hh.trans (hlogFar (n j) hFar (x s-x r) hZ.le hspan)
      · have hNear : j.natAbs < Bfar := lt_of_not_ge (fun H => hFar (hBfar j H))
        have hjhi : j ≤ (j.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
        have hjlo : -(j.natAbs : ℤ) ≤ j := by rw [Int.natCast_natAbs]; exact neg_abs_le _
        have hNear' : (j.natAbs : ℤ) < Bfar := by exact_mod_cast hNear
        obtain ⟨hr0, hrDense⟩ := hrBulk (by dsimp [M] at hp; omega)
        obtain ⟨hs0, hsDense⟩ := hsBulk (by dsimp [M] at hq; omega)
        have hrDense' (i : ℤ) (hi : i < r) (hμ' : r-i ≤ (μ : ℤ)) : a*((r-i : ℤ) : ℝ) ≤ x r-x i := by
          have hmr := (hm.monotone (show -M ≤ j-1 by dsimp [M]; omega)).trans hr0
          exact (hrDense i hi (by omega)).trans (hlower hi.le)
        have hsDense' (i : ℤ) (hi : i > s) (hμ' : i-s ≤ (μ : ℤ)) : a*((i-s : ℤ) : ℝ) ≤ x i-x s := by
          have hms := hs0.trans (hm.monotone (show j+2 ≤ M by dsimp [M]; omega))
          exact (hsDense i hi (by omega)).trans (hlower hi.le)
        have hh := summedGapLower_le_dense_prefix hrK hrs hsK hx ha hc₀ μ hμpos hGL hGR hrDense' hsDense'
        have hf := hlog (n j) ((le_max_left _ _).trans (hcard j)) (x s-x r) hZ.le hspan
        have hTail := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hspan (sq_nonneg c₀))
          (inv_nonneg.mpr hμposReal.le)
        have hTailEq : (C₀*(n j : ℝ)/c₀^2)*(μ : ℝ)⁻¹ =
            ((C₀/c₀^2)*(μ : ℝ)⁻¹)*(n j : ℝ) := by ring
        rw [hTailEq] at hTail
        have hg := hTail.trans (mul_le_mul_of_nonneg_right htailBudget (hn j).le)
        exact hh.trans (by linarith only [hf, hg])
    exact (sum_absoluteAdjacentGapDrift_bounds hx hrs (fun i _ => h.summable v i) hExt).1
  have hL := h.mass_lower_of_exterior hβ hθ hk hΓ hCb huu hr hs hε.le
    (hBrown (n j) ((le_max_right _ _).trans (hcard j))) hforce
  have hst := hstart j
  have huEq : (∑ i ∈ tsaiGapBlock θ k j, Y u i) = ρ*(n j : ℝ) := hfailed
  have hdiff := mul_lt_mul_of_pos_right hbudget (hn j)
  change _ ≤ (β*((u₁ : ℝ)-u₀)*ε+εB+4*Γ*R₀^2)*(n j : ℝ) at hL
  change _ < (d-ρ)*(n j : ℝ) at hdiff
  linarith only [hL, hst, huEq, hdiff]

end
end InfiniteDyson
