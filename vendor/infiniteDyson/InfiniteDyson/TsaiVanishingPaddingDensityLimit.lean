module

public import InfiniteDyson.TsaiVanishingPaddingLimit
public import InfiniteDyson.TsaiDensityPropagationReflection

/-! Passage of Tsai's uniform block density to a pointwise limit, and
its consequence for both anchored tails in Proposition 6.3 of
arXiv:1405.6692v3. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Consecutive blocks with lower bounds can be accumulated exactly. -/
theorem complete_blocks_mass_lower {m : ℤ → ℤ} (hm : StrictMono m)
    {q : ℤ → ℝ} {C : ℝ}
    (hblock : ∀ b, C*(integerGapBlock m b).card ≤ ∑ i ∈ integerGapBlock m b, q i)
    {a b : ℤ} (hab : a ≤ b) :
    C*((m b : ℝ)-m a) ≤ ∑ i ∈ Finset.Ico (m a) (m b), q i := by
  have hh := complete_blocks_mass_upper (q := fun i => -q i) (C := -C) hm
    (fun j => by simp only [Finset.sum_neg_distrib, neg_mul, neg_le_neg_iff]; exact hblock j)
    hab
  simpa only [Finset.sum_neg_distrib, neg_mul, neg_le_neg_iff] using hh

private theorem UniformTsaiBlockLowerDensity.positive_tail
    {κ δ : ℝ} {l : Time → ℤ → ℝ}
    (h : UniformTsaiBlockLowerDensity κ δ l) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hδ : 0 ≤ δ) (hl : ∀ t i, 0 ≤ l t i)
    (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℤ, N ≤ m.natAbs → 0 < m → ∀ t ≤ T,
      δ-ε ≤ gapAverage (l t) 1 m := by
  obtain ⟨k, hk, hdense⟩ := h T
  let θ := 1/κ
  let m := tsaiBlockBoundary θ k
  have hθ : 1 < θ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hθa : θ*(1-κ) = θ-1 := by dsimp [θ]; field_simp
  have hm := tsaiBlockBoundary_strictMono hθ hk
  have hm0 := tsaiBlockBoundary_zero hθ k
  obtain ⟨C, _, hC⟩ := exists_tsaiGapBlock_card_le_of_endpoint hθ (by linarith) hθa hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((particle_error_div_tendsto_zero hκ (δ*C) (δ*C)).eventually_le_const hε)
  refine ⟨N, ?_⟩
  intro r hr hrpos t ht
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  obtain ⟨b, hb, hbr, hrb⟩ := exists_integerGapBlock_index hm (show m 0 ≤ r by
    rw [show m 0 = 0 from hm0]; exact hrpos.le)
  have hbmass := complete_blocks_mass_lower (m := m) hm (C := δ)
    (fun j => hdense k le_rfl j t ht) hb
  rw [show m 0 = 0 from hm0, Int.cast_zero, sub_zero] at hbmass
  have hlower : δ * (m b : ℝ) ≤ ∑ i ∈ Finset.Ico 0 r, l t i := hbmass.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hbr) (fun i _ _ => hl t i))
  have hcover := hC b r ⟨hbr, hrb.le⟩
  have hcard : ((tsaiGapBlock θ k b).card : ℝ) = (m (b+1) : ℝ)-m b := by
    rw [tsaiGapBlock_card_real hθ hk, Int.cast_sub]
  rw [hcard] at hcover
  have hfringe : (r : ℝ)-m b ≤ C*(1+|(r : ℝ)|^(1-κ)) :=
    (sub_le_sub_right (by exact_mod_cast hrb.le) _).trans hcover
  have hfringe' := mul_le_mul_of_nonneg_left hfringe hδ
  have hfrac := hN r.natAbs hr
  have hrabs : (r.natAbs : ℝ) = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_pos hr0]
  rw [hrabs] at hfrac
  have hpower := (div_le_iff₀ hr0).mp hfrac
  have hloss : δ*((r : ℝ)-m b) ≤ ε*(r : ℝ) := by
    have hEq : δ*(C*(1+|(r : ℝ)|^(1-κ))) = δ*C+(δ*C)*(r : ℝ)^(1-κ) := by
      rw [abs_of_pos hr0]
      ring
    rw [hEq] at hfringe'
    exact hfringe'.trans hpower
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, gapBlock_card, abs_of_pos hr0]
  simp only [gapBlock, min_eq_left hrpos.le, max_eq_right hrpos.le]
  apply (le_div_iff₀ hr0).mpr
  linarith only [hlower, hloss]



theorem UniformTsaiBlockLowerDensity.uniformGapLowerDensity
    {κ δ : ℝ} {l : Time → ℤ → ℝ}
    (h : UniformTsaiBlockLowerDensity κ δ l) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hδ : 0 ≤ δ) (hl : ∀ t i, 0 ≤ l t i) :
    UniformGapLowerDensity δ l := by
  intro T ε hε
  obtain ⟨Npos, hp⟩ := h.positive_tail hκ hκ1 hδ hl T hε
  obtain ⟨Nneg, hn⟩ := (h.reflection hκ hκ1).positive_tail hκ hκ1 hδ
    (fun t i => hl t (-i-1)) T hε
  refine ⟨max Npos Nneg, ?_⟩
  intro m hm hm0 t ht
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · have hh := hn (-m) (by simpa using (le_max_right Npos Nneg).trans hm) (by omega) t ht
    simpa only [gapAverage_gapReflection, neg_neg] using hh
  · exact hp m ((le_max_left Npos Nneg).trans hm) hpos t ht

/-- A common block lower bound for all padded systems survives their
pointwise finite-coordinate convergence, with the same random scale. -/
theorem uniformTsaiBlockLowerDensity_of_pointwise_tendsto
    {κ δ : ℝ} {Y : ℕ → Time → ℤ → ℝ} {l : Time → ℤ → ℝ}
    (ht : ∀ t i, Tendsto (fun n => Y n t i) atTop (𝓝 (l t i)))
    (h : ∀ T : Time, ∃ K : ℕ, 2 ≤ K ∧ ∀ n k, K ≤ k → ∀ b : ℤ, ∀ t ≤ T,
      δ * (tsaiGapBlock (1/κ) k b).card ≤
        intervalGapMass (Y n t) (tsaiBlockBoundary (1/κ) k b)
          (tsaiBlockBoundary (1/κ) k (b+1))) :
    UniformTsaiBlockLowerDensity κ δ l := by
  intro T
  obtain ⟨K, hK, hbound⟩ := h T
  refine ⟨K, hK, ?_⟩
  intro k hk b t htT
  let A := tsaiGapBlock (1/κ) k b
  change δ * A.card ≤ ∑ i ∈ A, l t i
  exact ge_of_tendsto (tendsto_finsetSum (s := A) (fun i _ => ht t i))
    (Eventually.of_forall (fun n => hbound n k hk b t htT))

end
end InfiniteDyson
