module

public import InfiniteDyson.TsaiVanishingPaddingDensityControls
public import InfiniteDyson.TsaiVanishingPaddingDensityCoarseStep

/-! Tsai's uniform compact-time lower block density for vanishing
padding (arXiv:1405.6692v3, Proposition 6.3). The long anchors for each
padded system are explicit inputs, supplied by the dominated constant
reference construction. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One horizon of Proposition 6.3. The resulting scale is common to
all padded systems and all times through that horizon. -/
theorem ae_tsai_uniform_padding_block_lower_horizon
    {F : Filtration Time m} {B : Particles Ω} {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hB : BrownianFamily P F B) (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (Y : ℕ → Particles Ω)
    (hY : ∀ a, ∃ d : ℝ, LowerDensityGapSolution P F B (Y a) β d
      (paddedGapPositions x (dyadicGapPadding a)))
    (T : Time) (hT : 0 < T)
    (hTail : ∀ᵐ ω ∂P, ∀ a, TsaiCompactTailAnchors (fun t i => Y a i t ω) T) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, 2 ≤ K ∧ ∀ a k, K ≤ k → ∀ b : ℤ, ∀ t ≤ T,
      (ρ/2)*(tsaiGapBlock (1/κ) k b).card ≤ ∑ i ∈ tsaiGapBlock (1/κ) k b, Y a i t ω := by
  let θ := 1/κ
  let R := (2 : ℝ)^(θ+2)
  let C := 9*ρ/8+1+tsaiWholeMassCap β T
  let Cb := 2*Real.sqrt (T : ℝ)
  let Γ := ρ/(256*R^2)
  let ρw := 3*ρ/4
  let εI := ρ/(128*(1+β*(T : ℝ)))
  let εB := ρ/128
  have hβ0 : 0 ≤ β := by linarith
  have hθ : 1 < θ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by linarith)
  have hC : 0 ≤ C := by dsimp [C, tsaiWholeMassCap]; positivity [brownianPrefixMeanConstant_nonneg]
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hΓw : Γ ≤ ρw/2 := by
    have hR2 : 1 ≤ R^2 := by nlinarith only [hR, sq_nonneg (R-1)]
    dsimp only [Γ, ρw]
    apply (div_le_iff₀ (show 0 < 256*R^2 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hR2 hρ.le, hρ.le]
  have hρw : 0 < ρw := by dsimp [ρw]; positivity
  have hεI : 0 < εI := by dsimp [εI]; positivity
  have hεB : 0 < εB := by dsimp [εB]; positivity
  obtain ⟨n, hn, Q, hcontrols⟩ :=
    exists_tsai_common_padding_window_controls hB hβ hκ hκ1 hρ hΓ hx T hT Y hY
  obtain ⟨Nmin, _, hStep⟩ :=
    exists_tsai_padding_window_card_threshold hβ0 hθ hρw hC hΓ.le hΓw hCb hεI hεB
  obtain ⟨Ksize, _, hsize⟩ := exists_tsaiGapBlock_uniform_card_threshold hθ Nmin
  let loss := ρ/(16*(n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hloss : 0 < loss := by dsimp [loss]; positivity
  obtain ⟨ℓ, hℓ, hCoarse⟩ := exists_tsai_coarse_endpoint_loss hβ0 hθ hρw hC hΓ.le hΓw hCb hloss T
  filter_upwards [hcontrols, hTail] with ω hcontrol htail
  obtain ⟨K, hK, hControl⟩ := hcontrol
  let K₀ := max K Ksize
  let kAt (j : Fin (n+1)) := K₀*ℓ^j.val
  let dAt (j : Fin (n+1)) := 7*ρ/8-(j.val : ℝ)*loss
  have hK₀ : 2 ≤ K₀ := hK.trans (le_max_left _ _)
  have hkK (j : Fin (n+1)) : K₀ ≤ kAt j :=
    Nat.le_mul_of_pos_right _ (pow_pos hℓ _)
  have hkCtl (j : Fin (n+1)) : K ≤ kAt j := (le_max_left _ _).trans (hkK j)
  have hkSize (j : Fin (n+1)) : Ksize ≤ kAt j := (le_max_right _ _).trans (hkK j)
  have hkLarge (j : Fin (n+1)) : 2 ≤ kAt j := hK₀.trans (hkK j)
  have hGridT (j : Fin (n+1)) : tsaiTimeGrid T n j ≤ T := tsaiTimeGrid_le T hn j
  have hGridMono (j : Fin n) :
      tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ :=
    (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
  have hΓExact : 4*Γ*R^2 = ρ/64 := by dsimp [Γ]; field_simp; ring
  have hlossExact : (n : ℝ)*loss = ρ/16 := by dsimp [loss]; field_simp
  have hbudget (j : Fin n) :
      β*((tsaiTimeGrid T n j.succ : ℝ)-tsaiTimeGrid T n j.castSucc)*εI+
          εB+4*Γ*R^2 < dAt j.castSucc-ρw := by
    have hwidth : (tsaiTimeGrid T n j.succ : ℝ)-tsaiTimeGrid T n j.castSucc ≤ T := by
      linarith [(tsaiTimeGrid T n j.castSucc).coe_nonneg, (show (tsaiTimeGrid T n j.succ : ℝ) ≤ T from hGridT j.succ)]
    have htime := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hβ0) hεI.le
    have htime' : β*(T : ℝ)*εI ≤ ρ/128 := by
      have heq : (1+β*(T : ℝ))*εI = ρ/128 := by dsimp [εI]; field_simp
      linarith only [heq, hεI.le]
    have hcap := mul_le_mul_of_nonneg_right (show (j.castSucc.val : ℝ) ≤ n from by
      exact_mod_cast j.isLt.le) hloss.le
    dsimp only [εB, dAt, ρw]
    rw [hΓExact]
    linarith only [htime, htime', hcap, hlossExact, hρ]
  have hPersist (j : Fin n)
      (hs : ∀ a b, dAt j.castSucc*(tsaiGapBlock θ (kAt j.castSucc) b).card ≤
        ∑ i ∈ tsaiGapBlock θ (kAt j.castSucc) b, Y a i (tsaiTimeGrid T n j.castSucc) ω) :
      ∀ a t, t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ) → ∀ b : ℤ,
        ρw*(tsaiGapBlock θ (kAt j.castSucc) b).card <
          ∑ i ∈ tsaiGapBlock θ (kAt j.castSucc) b, Y a i t ω := by
    intro a t ht b
    let k := kAt j.castSucc
    have hc := (hControl k (hkCtl j.castSucc)).1 j a
    exact hStep (hkLarge j.castSucc) (hsize k (hkSize j.castSucc)) hc
      ((htail a).mono (hGridT j.succ) hc.continuous (fun _ _ _ => le_rfl))
      (hbudget j) (hs a) t ht b
  have hStart : ∀ j : Fin (n+1), ∀ a b,
      dAt j*(tsaiGapBlock θ (kAt j) b).card ≤ ∑ i ∈ tsaiGapBlock θ (kAt j) b, Y a i (tsaiTimeGrid T n j) ω := by
    intro j
    induction j using Fin.induction with
    | zero =>
      simpa only [dAt, kAt, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one,
        tsaiTimeGrid_zero] using (hControl K₀ (le_max_left _ _)).2
    | succ j ih =>
      intro a b
      let k := kAt j.castSucc
      have hc := (hControl k (hkCtl j.castSucc)).1 j a
      have hp := hPersist j ih a _ ⟨hGridMono j, le_rfl⟩
      have hl := hCoarse ℓ le_rfl (hkLarge j.castSucc) (hGridMono j) (hGridT j.succ)
        hc (fun b => (hp b).le) b
      have hInitial := tsaiGapBlock_lower_of_mul_scale hθ (hkLarge j.castSucc) hℓ (ih a) b
      have hkEq : kAt j.succ = k*ℓ := by simp only [kAt, k, Fin.val_succ, Fin.val_castSucc,
        pow_succ, Nat.mul_assoc]
      have hdEq : dAt j.succ = dAt j.castSucc-loss := by
        simp only [dAt, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [hkEq, hdEq]
      linarith only [hl, hInitial]
  let kf := K₀*ℓ^n
  have hkf : 2 ≤ kf := hK₀.trans (Nat.le_mul_of_pos_right _ (pow_pos hℓ _))
  have hfinal (a : ℕ) (t : Time) (ht : t ≤ T) (b : ℤ) :
      ρw*(tsaiGapBlock θ kf b).card ≤ ∑ i ∈ tsaiGapBlock θ kf b, Y a i t ω := by
    obtain ⟨j, hj⟩ := exists_tsai_time_grid_interval T hn ht
    have hp (b : ℤ) := (hPersist j (hStart j.castSucc) a t hj b).le
    have hh := tsaiGapBlock_lower_of_mul_scale hθ (hkLarge j.castSucc)
      (pow_pos hℓ (n-j.val)) hp b
    have he : kAt j.castSucc*ℓ^(n-j.val) = kf := by
      dsimp only [kf, kAt, Fin.val_castSucc]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le j.isLt.le]
    rwa [he] at hh
  obtain ⟨Klarge, hKlarge, hLarge⟩ :=
    exists_tsaiGapBlock_large_scale_lower hθ hkf (show 0 ≤ ρ/2 by positivity) (show ρ/2 < ρw by dsimp [ρw]; linarith)
  refine ⟨Klarge, hkf.trans hKlarge, ?_⟩
  intro a k hk b t ht
  let j₀ : Fin n := ⟨0, hn⟩
  have hpos (i : ℤ) : 0 ≤ Y a i t ω :=
    (((hControl K₀ (le_max_left _ _)).1 j₀ a).pos t i).le
  exact hLarge k hk hpos (hfinal a t ht) b

/-- Proposition 6.3 on a common probability-one event, including every
compact horizon, every padded system and every sufficiently large scale. -/
theorem ae_tsai_uniform_padding_block_lower
    {F : Filtration Time m} {B : Particles Ω} {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hB : BrownianFamily P F B) (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (Y : ℕ → Particles Ω)
    (hY : ∀ a, ∃ d : ℝ, LowerDensityGapSolution P F B (Y a) β d
      (paddedGapPositions x (dyadicGapPadding a)))
    (hTail : ∀ᵐ ω ∂P, ∀ a T, TsaiCompactTailAnchors (fun t i => Y a i t ω) T) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ K : ℕ, 2 ≤ K ∧ ∀ a k, K ≤ k → ∀ b : ℤ, ∀ t ≤ T,
      (ρ/2)*(tsaiGapBlock (1/κ) k b).card ≤ ∑ i ∈ tsaiGapBlock (1/κ) k b, Y a i t ω := by
  have hT (n : ℕ) : 0 < ((n+1 : ℕ) : Time) := by positivity
  have hh (n : ℕ) := ae_tsai_uniform_padding_block_lower_horizon hB hβ hκ hκ1 hρ hx Y hY
    ((n+1 : ℕ) : Time) (hT n) (hTail.mono (fun _ h a => h a _))
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  intro T
  let n := ⌈(T : ℝ)⌉₊
  have hn : T ≤ ((n+1 : ℕ) : Time) := by
    have h := Nat.le_ceil (T : ℝ)
    apply NNReal.coe_le_coe.mp
    push_cast
    dsimp [n]
    linarith
  obtain ⟨K, hK, hbound⟩ := hω n
  exact ⟨K, hK, fun a k hk b t ht => hbound a k hk b t (ht.trans hn)⟩

/-- Both exact density conclusions for the pointwise dyadic gap limit.
The common long-anchor event is the only extra input beyond the greatest
padded solutions and their given common Brownian family. -/
theorem ae_tsai_dyadicPadding_limit_densities
    {F : Filtration Time m} {B : Particles Ω} {β κ ρ p : ℝ} {x : ℤ → ℝ}
    (hB : BrownianFamily P F B) (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ1 : κ < 1) (hρ : 0 < ρ)
    (hx : RegularGaps κ ρ p (realGaps x))
    (Y : ℕ → Particles Ω)
    (hY : ∀ n, GreatestLowerDensityGapSolution P F B (Y n) β (paddedGapPositions x (dyadicGapPadding n)))
    (hTail : ∀ᵐ ω ∂P, ∀ a T, TsaiCompactTailAnchors (fun t i => Y a i t ω) T) :
    ∀ᵐ ω ∂P,
      let l := fun t i => tsaiGapArrayLimit (fun n i t => Y n i t ω) i t
      UniformTsaiBlockLowerDensity κ (ρ/2) l ∧ UniformGapLowerDensity (ρ/2) l := by
  choose d hdp hSol using fun n => (hY n).1
  have hMono (i : ℤ) : Antitone fun n => realGaps (paddedGapPositions x (dyadicGapPadding n)) i := by
    intro a b hab
    simp only [realGaps_paddedGapPositions]
    exact max_le_max_left _ (dyadicGapPadding_antitone hab)
  have htend := ae_tendsto_of_decreasing_greatestLowerDensityGapSolutions hMono hY
  have hBlock := ae_tsai_uniform_padding_block_lower hB hβ hκ hκ1 hρ hx Y
    (fun a => ⟨d a, hSol a⟩) hTail
  filter_upwards [hBlock, htend, ae_all_iff.mpr (fun a => (hSol a).2)] with ω hb hlim hs
  let l := fun t i => tsaiGapArrayLimit (fun n i t => Y n i t ω) i t
  have hL : UniformTsaiBlockLowerDensity κ (ρ/2) l :=
    uniformTsaiBlockLowerDensity_of_pointwise_tendsto (fun t i => hlim i t) hb
  have hPos (t : Time) (i : ℤ) : 0 ≤ l t i :=
    ge_of_tendsto (hlim i t) (Eventually.of_forall (fun a => ((hs a).2.1 i t).le))
  exact ⟨hL, hL.uniformGapLowerDensity hκ hκ1 (by positivity) hPos⟩

end
end InfiniteDyson
