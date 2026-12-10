module

public import InfiniteDyson.BesselBlockProbabilities
public import InfiniteDyson.TsaiBlockDensity
public import InfiniteDyson.TsaiBlockAnchors

/-! The deterministic finite time grid and common block event of
Assiotis–Li, arXiv:2609.26386v1, Lemma 8.17, Step 2. The infinite common
lower solution is supplied explicitly; no existence assertion for it is
hidden in these block estimates. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson
noncomputable section

/-- Equally spaced deterministic times, with both endpoints included. -/
def tsaiTimeGrid (T : Time) (n : ℕ) (j : Fin (n + 1)) : Time :=
  (j.val : Time) * (T / (n : Time))

@[simp] theorem tsaiTimeGrid_zero (T : Time) (n : ℕ) : tsaiTimeGrid T n 0 = 0 := by
  simp [tsaiTimeGrid]

@[simp] theorem tsaiTimeGrid_last (T : Time) {n : ℕ} (hn : 0 < n) :
    tsaiTimeGrid T n (Fin.last n) = T := by
  simp only [tsaiTimeGrid, Fin.val_last]
  have hn' : (n : Time) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_div_cancel₀ T hn'

theorem tsaiTimeGrid_strictMono {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    StrictMono (tsaiTimeGrid T n) := by
  intro i j hij
  apply mul_lt_mul_of_pos_right (by exact_mod_cast hij)
  exact div_pos hT (by exact_mod_cast hn)

theorem tsaiTimeGrid_le (T : Time) {n : ℕ} (hn : 0 < n) (j : Fin (n + 1)) :
    tsaiTimeGrid T n j ≤ T := by
  have hj : (j.val : Time) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hh := mul_le_mul_of_nonneg_right hj (show 0 ≤ T / (n : Time) from zero_le)
  change tsaiTimeGrid T n j ≤ tsaiTimeGrid T n (Fin.last n) at hh
  simpa only [tsaiTimeGrid_last T hn] using hh

theorem tsaiTimeGrid_elapsed (T : Time) {n : ℕ} (_hn : 0 < n) (j : Fin n) :
    tsaiTimeGrid T n j.succ - tsaiTimeGrid T n j.castSucc = T / (n : Time) := by
  simp only [tsaiTimeGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_tsub_cancel_left]

/-- Every positive horizon admits a finite positive equal-width partition
whose elapsed time is at most a prescribed deterministic positive window. -/
theorem exists_tsai_time_grid_fine (T : Time) {δ : Time} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ T / (n : Time) ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / (δ : ℝ))
  have hn0 : 0 < n := by
    have hh : 0 ≤ (T : ℝ) / (δ : ℝ) := div_nonneg T.coe_nonneg δ.coe_nonneg
    by_contra! hz
    have he : n = 0 := by omega
    simp only [he, Nat.cast_zero] at hn
    linarith
  refine ⟨n, hn0, ?_⟩
  have hh := (div_lt_iff₀ (show (0 : ℝ) < δ from hδ)).mp hn
  change (T : ℝ) / (n : ℝ) ≤ (δ : ℝ)
  exact (div_le_iff₀ (by exact_mod_cast hn0)).mpr (by nlinarith)


/-- The finite grid intervals cover the whole compact horizon, including
the final endpoint. -/
theorem exists_tsai_time_grid_interval (T : Time) {n : ℕ} (hn : 0 < n)
    {t : Time} (ht : t ≤ T) : ∃ j : Fin n,
      t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ) := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => tsaiTimeGrid T n j ≤ t)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S Fin.val hS
  have hjt : tsaiTimeGrid T n j ≤ t := (Finset.mem_filter.mp hj).2
  by_cases hjlast : j.val = n
  · have hje : j = Fin.last n := Fin.ext hjlast
    have htT : T ≤ t := by simpa only [hje, tsaiTimeGrid_last T hn] using hjt
    have hte : t = T := le_antisymm ht htT
    let i : Fin n := ⟨n - 1, by omega⟩
    have his : i.succ = Fin.last n := by apply Fin.ext; dsimp [i]; omega
    exact ⟨i, by simpa only [hte, his, tsaiTimeGrid_last T hn, mem_Icc] using
      (And.intro (tsaiTimeGrid_le T hn i.castSucc) (le_refl T))⟩
  · have hjn : j.val < n := by omega
    let i : Fin n := ⟨j.val, hjn⟩
    have hic : i.castSucc = j := Fin.ext rfl
    refine ⟨i, by simpa only [hic] using hjt, ?_⟩
    by_contra! hu
    have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.le⟩
    have hh := hmax i.succ hmem
    dsimp [i] at hh
    omega

/-- Within one fixed interval, the elapsed clock never exceeds its common
width. Combined with `besselPrefixSup_zero_mono`, this allows the same
short-window Bessel cap at every intermediate time. -/
theorem tsaiTimeGrid_elapsed_le (T : Time) {n : ℕ} (hn : 0 < n) (j : Fin n)
    {t : Time} (ht : t ≤ tsaiTimeGrid T n j.succ) :
    t - tsaiTimeGrid T n j.castSucc ≤ T / (n : Time) := by
  simpa only [tsaiTimeGrid_elapsed T hn j] using
    tsub_le_tsub_right ht (tsaiTimeGrid T n j.castSucc)

/-- An elapsed-time path viewed at the original physical clock. -/
def physicalBesselPath (s : Time) (Q : Time → ℝ) (t : Time) : ℝ := Q (t - s)

theorem physicalBesselPath_continuous {s : Time} {Q : Time → ℝ} (hQ : Continuous Q) :
    Continuous (physicalBesselPath s Q) := by
  exact hQ.comp (continuous_id.sub continuous_const)

private theorem toNNReal_sub_nonneg_clock (r : ℝ) (s : Time) :
    r.toNNReal - s = (r - (s : ℝ)).toNNReal := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub_def, Real.coe_toNNReal']
  have hs := s.coe_nonneg
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    simp only [max_eq_right hr', zero_sub, max_eq_right (neg_nonpos.mpr hs),
      max_eq_right (by linarith : r - (s : ℝ) ≤ 0)]

/-- Literal translation of the reciprocal integral from elapsed time to
physical time, including the singular zero at the left endpoint. -/
theorem physicalBesselPath_integral (s v : Time) (Q : Time → ℝ) (hsv : s ≤ v) :
    (∫ r in (s : ℝ)..(v : ℝ), (physicalBesselPath s Q r.toNNReal)⁻¹) =
      ∫ r in (0 : ℝ)..((v - s : Time) : ℝ), (Q r.toNNReal)⁻¹ := by
  simp_rw [physicalBesselPath, toNNReal_sub_nonneg_clock]
  have hh := intervalIntegral.integral_comp_sub_right (fun r : ℝ => (Q r.toNNReal)⁻¹)
    (s : ℝ) (a := (s : ℝ)) (b := (v : ℝ))
  simpa only [sub_self, NNReal.coe_sub hsv] using hh

/-- The actual elapsed-time Bessel equation supplies every physical-clock
hypothesis required by the regular lower-solution comparison theorem. -/
theorem NonnegativeReciprocalPath.physical_clock
    {β : ℝ} {G Q : Time → ℝ} (s : Time)
    (hQ : NonnegativeReciprocalPath β (fun t => G (s + t) - G s) Q)
    (hp : ∀ t, 0 < t → 0 < Q t) (T : Time) (_hsT : s ≤ T) :
    Continuous (physicalBesselPath s Q) ∧
    (∀ v ∈ Icc s T, 0 ≤ physicalBesselPath s Q v) ∧
    (∀ v ∈ Ioc s T, 0 < physicalBesselPath s Q v) ∧
    (∀ v ∈ Icc s T, IntervalIntegrable
      (fun r : ℝ => (physicalBesselPath s Q r.toNNReal)⁻¹) volume (s : ℝ) (v : ℝ)) ∧
    (∀ v ∈ Icc s T, physicalBesselPath s Q v = G v - G s +
      β * ∫ r in (s : ℝ)..(v : ℝ), (physicalBesselPath s Q r.toNNReal)⁻¹) := by
  refine ⟨physicalBesselPath_continuous hQ.1, fun v _ => hQ.2.1 _,
    fun v hv => hp _ (tsub_pos_iff_lt.mpr hv.1), ?_, ?_⟩
  · intro v hv
    have hh := (hQ.2.2.2 (v - s)).1.comp_sub_right (s : ℝ)
    simp only [zero_add, NNReal.coe_sub hv.1, sub_add_cancel] at hh
    simpa only [physicalBesselPath, toNNReal_sub_nonneg_clock] using hh
  · intro v hv
    rw [physicalBesselPath_integral s v Q hv.1]
    have hh := (hQ.2.2.2 (v - s)).2.1
    dsimp only at hh
    rw [add_tsub_cancel_of_le hv.1] at hh
    exact hh


/-- Elapsed prefix suprema are monotone in their horizon. -/
theorem besselPrefixSup_zero_mono {Q : Time → ℝ} (hQ : Continuous Q)
    {u v : Time} (huv : u ≤ v) : besselPrefixSup Q 0 u ≤ besselPrefixSup Q 0 v := by
  apply csSup_le ((nonempty_Icc.mpr (show (0 : Time) ≤ u from zero_le)).image Q)
  rintro y ⟨t, ht, rfl⟩
  exact le_csSup ((isCompact_Icc.image hQ).bddAbove) (mem_image_of_mem Q ⟨ht.1, ht.2.trans huv⟩)

/-- The physical-clock supremum is exactly the elapsed-clock supremum. -/
theorem physicalBesselPath_prefixSup {Q : Time → ℝ} {s T : Time} (hsT : s ≤ T) :
    besselPrefixSup (physicalBesselPath s Q) s T = besselPrefixSup Q 0 (T - s) := by
  unfold besselPrefixSup
  congr 1
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - s, ⟨zero_le, tsub_le_tsub_right ht.2 s⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨s + t, ⟨le_add_of_nonneg_right (show 0 ≤ t from zero_le), ?_⟩, ?_⟩
    · have hh := add_le_add (le_refl s) ht.2
      simpa only [add_tsub_cancel_of_le hsT] using hh
    · simp only [physicalBesselPath, add_tsub_cancel_left]

/-- The coordinatewise interval infimum of nonnegative gaps is nonnegative. -/
theorem gapPrefixInf_nonneg {L : Time → ℝ} {s T : Time} (hsT : s ≤ T)
    (hL : ∀ t, 0 ≤ L t) : 0 ≤ gapPrefixInf L s T := by
  apply le_csInf ((nonempty_Icc.mpr hsT).image L)
  rintro y ⟨t, ht, rfl⟩
  exact hL t

/-- A compact interval infimum is below every gap value in that interval. -/
theorem gapPrefixInf_le {L : Time → ℝ} (hL : Continuous L) {s T t : Time}
    (ht : t ∈ Icc s T) : gapPrefixInf L s T ≤ L t :=
  csInf_le ((isCompact_Icc.image hL).bddBelow) (mem_image_of_mem L ht)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- The actual regular common lower solution has the required backward
bound against every supplied deterministic-restart Bessel family. -/
theorem RegularDysonSolution.ae_elapsed_bessel_gap_backward
    {F : Filtration Time m} {B X : Particles Ω} {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x X)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hρ : 0 < ρ) (s T h : Time)
    (hsT : s ≤ T) (hTh : T - s ≤ h) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ,
      realGaps (fun j => X j T ω) i -
        gapPrefixInf (fun t => realGaps (fun j => X j t ω) i) s T ≤
          besselPrefixSup (fun t => Q i t ω) 0 h := by
  filter_upwards [hX.ae_bessel_gap_comparison hβ hκ hρ, ae_all_iff.mpr hQ] with ω hc hq
  intro i
  let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
  have hg : (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω) =
      (fun t => G (s + t) - G s) := by
    funext t
    dsimp [brownianShift, G]
    ring
  have hp := hq i
  rw [hg] at hp
  obtain ⟨hcont, hnonneg, hpos, hint, heq⟩ := hp.1.physical_clock s hp.2 T hsT
  have hh := hc i s T hsT (physicalBesselPath s (fun t => Q i t ω))
    hcont hnonneg hpos hint heq
  refine hh.2.1.trans ?_
  change Q i (T - s) ω ≤ _
  exact le_csSup ((isCompact_Icc.image hp.1.1).bddAbove)
    (mem_image_of_mem (fun t => Q i t ω) ⟨zero_le, hTh⟩)

/-- Uniform original lower-gap controls imply the deterministic density
part (8.33a) on every sufficiently large physical block scale. -/
theorem exists_tsai_lower_block_threshold
    {κ ρ p D M : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (T : Time) (L : ℤ → Time → ℝ)
    (hL : ∀ t ≤ T, ∀ i, 0 < L i t)
    (hgap : ∀ t ≤ T, GapControls κ ρ p (fun i => L i t) D M) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ b : ℤ, ∀ t ≤ T,
      (3 * ρ / 4) * (tsaiGapBlock (1 / κ) (k + 2) b).card ≤
        intervalGapMass (fun i => L i t) (tsaiBlockBoundary (1 / κ) (k + 2) b)
          (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (8 * (2 : ℝ) ^ (1 / κ) * D / ρ)
  refine ⟨K, ?_⟩
  intro k hk b t ht
  have hkpos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hkreal : (K : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : K ≤ k + 2)
  have hscale : 2 * (2 : ℝ) ^ (1 / κ) * D / (k + 2 : ℕ) ≤ ρ / 4 := by
    apply (div_le_iff₀ hkpos).mpr
    have hh := (div_le_iff₀ hρ).mp (hK.trans hkreal)
    nlinarith
  have hh := tsaiGapBlock_lower_of_gapControls hκ hκ₁ (by omega : 2 ≤ k + 2)
    hD (hL t ht) (hgap t ht) b
  exact (mul_le_mul_of_nonneg_right (by linarith : 3 * ρ / 4 ≤
    ρ - 2 * (2 : ℝ) ^ (1 / κ) * D / (k + 2 : ℕ))
    (Nat.cast_nonneg _)).trans hh

/-- Subtracting the short Bessel block cap from the endpoint density
produces the interval-infimum density (8.34). -/
theorem tsai_intervalInf_block_lower
    {θ ρ : ℝ} {k : ℕ} (L : ℤ → Time → ℝ) (Q : ℤ → ℝ) (s T : Time)
    (hendpoint : ∀ b : ℤ, (3 * ρ / 4) * (tsaiGapBlock θ k b).card ≤
      intervalGapMass (fun i => L i T) (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b + 1)))
    (hshort : ∀ b : ℤ, (∑ i ∈ tsaiGapBlock θ k b, Q i) ≤
      (ρ / 4) * (tsaiGapBlock θ k b).card)
    (hback : ∀ i, L i T - gapPrefixInf (L i) s T ≤ Q i) (b : ℤ) :
    (ρ / 2) * (tsaiGapBlock θ k b).card ≤
      intervalGapMass (fun i => gapPrefixInf (L i) s T)
        (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b + 1)) := by
  have hs := Finset.sum_le_sum (s := tsaiGapBlock θ k b)
    (fun i _ => hback i)
  simp only [Finset.sum_sub_distrib] at hs
  have he := hendpoint b
  have hq := hshort b
  change (3 * ρ / 4) * (tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, L i T at he
  change (ρ / 2) * (tsaiGapBlock θ k b).card ≤ ∑ i ∈ tsaiGapBlock θ k b, gapPrefixInf (L i) s T
  linarith


/-- The deterministic one-sided anchors (8.35), with the source half-open
endpoint conventions and the same deterministic positive constant. -/
theorem exists_tsai_intervalInf_anchors
    {θ ρ : ℝ} {k : ℕ} (hθ : 1 < θ) (hk : 2 ≤ k) (hρ : 0 < ρ)
    (l : ℤ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hlower : ∀ b : ℤ, (ρ / 2) * (tsaiGapBlock θ k b).card ≤
      intervalGapMass l (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b + 1)))
    (b : ℤ) :
    (∃ i ∈ Finset.Ico (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b + 1)),
      ∀ r > i, (ρ / (4 * (1 + (2 : ℝ) ^ (θ + 2)))) * (r - i : ℤ) ≤ intervalGapMass l i r) ∧
    (∃ i ∈ Finset.Ioc (tsaiBlockBoundary θ k b) (tsaiBlockBoundary θ k (b + 1)),
      ∀ r < i, (ρ / (4 * (1 + (2 : ℝ) ^ (θ + 2)))) * (i - r : ℤ) ≤ intervalGapMass l r i) := by
  let m : ℤ → ℤ := tsaiBlockBoundary θ k
  let R : ℝ := (2 : ℝ) ^ (θ + 2)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : ρ / (4 * (1 + R)) ≤ (ρ / 2) / (1 + R) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hcard (j : ℤ) : ((m (j + 1) - m j : ℤ) : ℝ) = (tsaiGapBlock θ k j).card := by
    exact_mod_cast (tsaiGapBlock_card hθ hk j).symm
  have hlow (j : ℤ) : (ρ / 2) * (m (j + 1) - m j : ℤ) ≤ intervalGapMass l (m j) (m (j + 1)) := by
    rw [hcard]
    exact hlower j
  have hrat (j : ℤ) : ((m (j + 2) - m (j + 1) : ℤ) : ℝ) ≤
      R * (m (j + 1) - m j : ℤ) := by
    rw [hcard, show j + 2 = (j + 1) + 1 by omega, hcard]
    exact (tsaiGapBlock_card_adjacent hθ hk j).1
  have hrat' (j : ℤ) : ((m (j + 1) - m j : ℤ) : ℝ) ≤
      R * (m (j + 2) - m (j + 1) : ℤ) := by
    rw [hcard, show j + 2 = (j + 1) + 1 by omega, hcard]
    exact (tsaiGapBlock_card_adjacent hθ hk j).2
  exact ⟨exists_block_right_anchor (tsaiBlockBoundary_strictMono hθ hk) hl
      (by positivity) hR hlow hrat hc b,
    exists_block_left_anchor (tsaiBlockBoundary_strictMono hθ hk) hl
      (by positivity) hR hlow hrat' hc b⟩


/-- The coordinatewise infimum on the `j`th fixed grid interval. -/
def tsaiIntervalInf (T : Time) (n : ℕ) (L : ℤ → Time → Ω → ℝ) (j : Fin n)
    (i : ℤ) (ω : Ω) : ℝ := gapPrefixInf (fun t => L i t ω)
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)

/-- The complete fixed-scale common block conclusions (8.33)–(8.35).
The lower density is retained for every time in `[0,T]`, which is the
stronger estimate used to obtain (8.33a) at the grid endpoints. -/
def TsaiCommonBlockBounds (κ ρ β : ℝ) (T : Time) (n : ℕ)
    (Q : Fin (n + 1) → ℤ → Time → Ω → ℝ) (L : ℤ → Time → Ω → ℝ)
    (B : Particles Ω) (k : ℕ) (ω : Ω) : Prop :=
  (∀ b : ℤ, ∀ t ≤ T, (3 * ρ / 4) * (tsaiGapBlock (1 / κ) (k + 2) b).card ≤
    intervalGapMass (fun i => L i t ω) (tsaiBlockBoundary (1 / κ) (k + 2) b)
      (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1))) ∧
  (∀ b : ℤ, ∀ j : Fin n, (∑ i ∈ tsaiGapBlock (1 / κ) (k + 2) b,
    besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T / (n : Time))) ≤
      (ρ / 4) * (tsaiGapBlock (1 / κ) (k + 2) b).card) ∧
  (∀ b : ℤ, (∑ i ∈ tsaiGapBlock (1 / κ) (k + 2) b,
    besselPrefixSup (fun t => Q 0 i t ω) 0 T) ≤
      (4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) + Real.sqrt (2 * β * (T : ℝ)) + 1) *
        (tsaiGapBlock (1 / κ) (k + 2) b).card) ∧
  (∀ b : ℤ, ∀ i ∈ Finset.Icc (tsaiBlockBoundary (1 / κ) (k + 2) b)
      (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1)),
    compactPrefixAbs (fun t => B i t ω) T ≤ 2 * Real.sqrt (T : ℝ) *
      Real.sqrt ((tsaiGapBlock (1 / κ) (k + 2) b).card : ℝ)) ∧
  (∀ b : ℤ, ∀ j : Fin n, (ρ / 2) * (tsaiGapBlock (1 / κ) (k + 2) b).card ≤
    intervalGapMass (fun i => tsaiIntervalInf T n L j i ω)
      (tsaiBlockBoundary (1 / κ) (k + 2) b) (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1))) ∧
  (∀ b : ℤ, ∀ j : Fin n,
    (∃ i ∈ Finset.Ico (tsaiBlockBoundary (1 / κ) (k + 2) b)
      (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1)), ∀ r > i,
      (ρ / (4 * (1 + (2 : ℝ) ^ (1 / κ + 2)))) * (r - i : ℤ) ≤
        intervalGapMass (fun i => tsaiIntervalInf T n L j i ω) i r) ∧
    (∃ i ∈ Finset.Ioc (tsaiBlockBoundary (1 / κ) (k + 2) b)
      (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1)), ∀ r < i,
      (ρ / (4 * (1 + (2 : ℝ) ^ (1 / κ + 2)))) * (i - r : ℤ) ≤
        intervalGapMass (fun i => tsaiIntervalInf T n L j i ω) r i)) ∧
  (∀ j : Fin n, ∀ i : ℤ, 0 ≤ tsaiIntervalInf T n L j i ω ∧
    ∀ t ∈ Icc (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ),
      tsaiIntervalInf T n L j i ω ≤ L i t ω)

variable [IsProbabilityMeasure P]

/-- Generic common block event with the original lower gap controls and
backward comparison exposed as explicit premises. -/
theorem BrownianFamily.ae_tsai_common_block_event
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {κ ρ p β : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ) (hβ : 0 ≤ β)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n + 1) → ℤ → Time → Ω → ℝ)
    (hQa : ∀ j i, StronglyAdapted (brownianShiftFiltration F (tsaiTimeGrid T n j)) (Q j i))
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i + 1) t ω -
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt ((T / (n : Time) : Time) : ℝ) +
      Real.sqrt (2 * β * ((T / (n : Time) : Time) : ℝ)) < ρ / 4)
    (L : ℤ → Time → Ω → ℝ)
    (hL : ∀ᵐ ω ∂P, (∀ t i, 0 < L i t ω) ∧ (∀ i, Continuous (fun t => L i t ω)) ∧
      ∃ D M : ℝ, 0 ≤ D ∧ ∀ t ≤ T, GapControls κ ρ p (fun i => L i t ω) D M)
    (hback : ∀ᵐ ω ∂P, ∀ j : Fin n, ∀ i : ℤ,
      L i (tsaiTimeGrid T n j.succ) ω - tsaiIntervalInf T n L j i ω ≤
        besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T / (n : Time))) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K, TsaiCommonBlockBounds κ ρ β T n Q L B k ω := by
  have hθ : 1 < 1 / κ := (lt_div_iff₀ hκ).mpr (by linarith)
  have hs := hB.ae_tsai_block_controls hβ hθ (tsaiTimeGrid T n) Q hQa hQ
    (T / (n : Time)) T hT hsmall
  filter_upwards [hs, hL, hback] with ω hs hl hb
  obtain ⟨Ks, hKs⟩ := hs
  obtain ⟨hp, hc, D, M, hD, hgap⟩ := hl
  obtain ⟨Kl, hKl⟩ := exists_tsai_lower_block_threshold hκ hκ₁ hρ hD T
    (fun i t => L i t ω) (fun t _ i => hp t i) hgap
  refine ⟨max Ks Kl, ?_⟩
  intro k hk
  have hsk := hKs k ((le_max_left Ks Kl).trans hk)
  have hlk := hKl k ((le_max_right Ks Kl).trans hk)
  have hgrid (j : Fin n) : tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ :=
    (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
  have hmin (j : Fin n) (b : ℤ) : (ρ / 2) * (tsaiGapBlock (1 / κ) (k + 2) b).card ≤
      intervalGapMass (fun i => tsaiIntervalInf T n L j i ω)
        (tsaiBlockBoundary (1 / κ) (k + 2) b) (tsaiBlockBoundary (1 / κ) (k + 2) (b + 1)) :=
    tsai_intervalInf_block_lower (fun i t => L i t ω)
      (fun i => besselPrefixSup (fun t => Q j.castSucc i t ω) 0 (T / (n : Time)))
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ)
      (fun b => hlk b _ (tsaiTimeGrid_le T hn j.succ)) (fun b => (hsk b).1 j.castSucc)
      (hb j) b
  have hmin0 (j : Fin n) (i : ℤ) : 0 ≤ tsaiIntervalInf T n L j i ω :=
    gapPrefixInf_nonneg (hgrid j) (fun t => (hp t i).le)
  exact ⟨hlk, (fun b j => (hsk b).1 j.castSucc), (fun b => (hsk b).2.1 0),
    (fun b => (hsk b).2.2), (fun b j => hmin j b),
    (fun b j => exists_tsai_intervalInf_anchors hθ (by omega) hρ _ (hmin0 j) (hmin j) b),
    fun j i => ⟨hmin0 j i, fun t ht => gapPrefixInf_le (hc i) ht⟩⟩


/-- The actual nonnegative Bessel supremum has the same explicit mean cap
as its absolute-prefix representative. -/
theorem BrownianFamily.besselPrefix_mean_le
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 0 ≤ β) (i : ℤ) (Q : Time → Ω → ℝ) (hQa : StronglyAdapted F Q)
    (hQ : ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i + 1) t ω - B i t ω) (fun t => Q t ω) ∧ ∀ t, 0 < t → 0 < Q t ω)
    (T : Time) :
    (∫ ω, besselPrefixSup (fun t => Q t ω) 0 T ∂P) ≤
      4 * brownianPrefixMeanConstant * Real.sqrt (T : ℝ) + Real.sqrt (2 * β * (T : ℝ)) := by
  have he : (fun ω => besselPrefixSup (fun t => Q t ω) 0 T) =ᵐ[P]
      (fun ω => compactPrefixAbs (fun t => Q t ω) T) := by
    filter_upwards [hQ] with ω hq
    exact besselPrefixSup_zero_eq_compactPrefixAbs hq.1.2.1 T
  rw [integral_congr_ae he]
  exact (hB.integral_besselPrefix_le hβ i Q hQa hQ T).2

/-- A supplied actual regular common lower solution discharges both the
original uniform-gap premise and the same-driver backward comparison in
the generic common block event. This theorem asserts no existence of that
infinite lower solution. -/
theorem RegularDysonSolution.ae_tsai_common_block_event
    {F : Filtration Time m} {B X : Particles Ω} {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x X) (hB : BrownianFamily P F B)
    (hβ : 0 ≤ β) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    {T : Time} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Q : Fin (n + 1) → ℤ → Time → Ω → ℝ)
    (hQa : ∀ j i, StronglyAdapted (brownianShiftFiltration F (tsaiTimeGrid T n j)) (Q j i))
    (hQ : ∀ j i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i + 1) t ω -
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω)
    (hsmall : 4 * brownianPrefixMeanConstant * Real.sqrt ((T / (n : Time) : Time) : ℝ) +
      Real.sqrt (2 * β * ((T / (n : Time) : Time) : ℝ)) < ρ / 4) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K,
      TsaiCommonBlockBounds κ ρ β T n Q (fun i t ω => realGaps (fun j => X j t ω) i) B k ω := by
  apply hB.ae_tsai_common_block_event (p := p) hκ hκ₁ hρ hβ hT hn Q hQa hQ hsmall
    (fun i t ω => realGaps (fun j => X j t ω) i)
  · filter_upwards [hX.2] with ω hx
    have hr := hx.2.1
    obtain ⟨D, M, hgap⟩ := hr.2.2 T
    have hD : 0 ≤ D := by
      have hh := (hgap 0 zero_le) 1 (by norm_num)
      exact (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)).trans hh.1
    exact ⟨hr.1, hr.2.1, D, M, hD, hgap⟩
  · apply ae_all_iff.mpr
    intro j
    have hsT : tsaiTimeGrid T n j.castSucc ≤ tsaiTimeGrid T n j.succ :=
      (tsaiTimeGrid_strictMono hT hn Fin.castSucc_lt_succ).le
    have hh := hX.ae_elapsed_bessel_gap_backward hβ hκ hρ
      (tsaiTimeGrid T n j.castSucc) (tsaiTimeGrid T n j.succ) (T / (n : Time))
      hsT (tsaiTimeGrid_elapsed T hn j).le (Q j.castSucc) (hQ j.castSucc)
    exact hh

/-- Literal deterministic partition and complete Step 2 event from an
actual Brownian family and a supplied actual regular common lower
solution. The fixed grid includes zero, and (8.32) is proved for every
interval. The random scale and anchors are independent of finite-system
labels, since no finite system enters the theorem. -/
theorem RegularDysonSolution.exists_tsai_common_block_event
    {F : Filtration Time m} {B X : Particles Ω} {β κ ρ p γ : ℝ} {x : ℤ → ℝ}
    (hX : RegularDysonSolution P F B β κ ρ p γ x X) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hκ : 0 < κ) (hκ₁ : κ < 1) (hρ : 0 < ρ)
    (T : Time) (hT : 0 < T) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : Fin (n + 1) → ℤ → Time → Ω → ℝ,
      (∀ j i, StronglyAdapted (brownianShiftFiltration F (tsaiTimeGrid T n j)) (Q j i)) ∧
      (∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
        (fun t => brownianShift B (tsaiTimeGrid T n j) (i + 1) t ω -
          brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
          ∀ t, 0 < t → 0 < Q j i t ω) ∧
      (∀ j : Fin n, 2 * (∫ ω, besselPrefixSup (fun t => Q j.castSucc 0 t ω) 0
        (tsaiTimeGrid T n j.succ - tsaiTimeGrid T n j.castSucc) ∂P) ≤ ρ / 4) ∧
      (∀ᵐ ω ∂P, ∃ K : ℕ, ∀ k ≥ K,
        TsaiCommonBlockBounds κ ρ β T n Q
          (fun i t ω => realGaps (fun j => X j t ω) i) B k ω) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_bessel_prefix_horizon β
    (show 0 < ρ / 8 by positivity)
  obtain ⟨n, hn, hwidth⟩ := exists_tsai_time_grid_fine T hδ
  obtain ⟨Q, hQa, hQ, _⟩ := hB.exists_countable_shifted_bessel_gaps β hβ (tsaiTimeGrid T n)
  have hQ' : ∀ᵐ ω ∂P, ∀ j i, NonnegativeReciprocalPath β
      (fun t => brownianShift B (tsaiTimeGrid T n j) (i + 1) t ω -
        brownianShift B (tsaiTimeGrid T n j) i t ω) (fun t => Q j i t ω) ∧
        ∀ t, 0 < t → 0 < Q j i t ω := by
    simpa only [brownianShift] using hQ
  have hcap := hsmall (T / (n : Time)) hwidth
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨n, hn, Q, hQa, hQ', ?_, ?_⟩
  · intro j
    rw [tsaiTimeGrid_elapsed T hn j]
    have hh := (hB.deterministicShift (tsaiTimeGrid T n j.castSucc)).besselPrefix_mean_le
      hβ0 0 (Q j.castSucc 0) (hQa j.castSucc 0)
      (hQ'.mono fun ω hω => hω j.castSucc 0) (T / (n : Time))
    linarith
  · exact hX.ae_tsai_common_block_event hB hβ0 hκ hκ₁ hρ hT hn Q hQa
      (fun j i => hQ'.mono fun ω hω => hω j i) (by linarith)


omit [IsProbabilityMeasure P] in
/-- The finite-system version of the elapsed Bessel control, with the
original active-label tests and both signs of the gap displacement. -/
theorem FiniteDysonSolution.ae_elapsed_bessel_gap_bounds
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hβ : 0 ≤ β) (s T h : Time)
    (hsT : s ≤ T) (hTh : T - s ≤ h) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J →
      ∀ v ∈ Icc s T,
        -realGaps (fun j => X j s ω) i ≤
          realGaps (fun j => X j v ω) i - realGaps (fun j => X j s ω) i ∧
        realGaps (fun j => X j v ω) i - realGaps (fun j => X j s ω) i ≤
          besselPrefixSup (fun t => Q i t ω) 0 h := by
  filter_upwards [hX.ae_bessel_gap_controls hβ, ae_all_iff.mpr hQ] with ω hc hq
  intro i hi hi1 v hv
  let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
  have hg : (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω) =
      (fun t => G (s + t) - G s) := by
    funext t
    dsimp [brownianShift, G]
    ring
  have hp := hq i
  rw [hg] at hp
  obtain ⟨hcont, hnonneg, hpos, hint, heq⟩ := hp.1.physical_clock s hp.2 T hsT
  have hh := (hc i hi hi1 s T hsT (physicalBesselPath s (fun t => Q i t ω))
    hcont hnonneg hpos hint heq).2.1 v hv
  rw [physicalBesselPath_prefixSup hsT] at hh
  exact ⟨hh.1, hh.2.trans (besselPrefixSup_zero_mono hp.1.1 hTh)⟩

omit [IsProbabilityMeasure P] in
/-- In the initial interval the finite equation and actual Brownian zero
starts identify the gap at zero with the prescribed initial gap. -/
theorem FiniteDysonSolution.ae_initial_elapsed_bessel_gap_bounds
    {F : Filtration Time m} {B X : Particles Ω} {β : ℝ} {J : Finset ℤ} {x : ℤ → ℝ}
    (hX : FiniteDysonSolution P F B β J x X) (hB : BrownianFamily P F B) (hβ : 0 ≤ β)
    (T : Time) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B 0 (i + 1) t ω - brownianShift B 0 i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, i ∈ J → i + 1 ∈ J → ∀ v ≤ T,
      -realGaps x i ≤ realGaps (fun j => X j v ω) i - realGaps x i ∧
      realGaps (fun j => X j v ω) i - realGaps x i ≤
        besselPrefixSup (fun t => Q i t ω) 0 T := by
  have hb := ae_all_iff.mpr fun i => (hB.1 i).1.eval_zero_ae_eq_zero
  have he := hX.ae_elapsed_bessel_gap_bounds hβ 0 T T zero_le (by simp) Q hQ
  filter_upwards [he, hX.2, hb] with ω he hx hb
  have hzero (j : ℤ) (hj : j ∈ J) : X j 0 ω = x j := by
    have hh := (hx.2.2 j hj 0).2
    simpa only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero, hb j] using hh
  intro i hi hi1 v hv
  have hh := he i hi hi1 v ⟨zero_le, hv⟩
  simpa only [realGaps, hzero (i + 1) hi1, hzero i hi] using hh

end
end InfiniteDyson
