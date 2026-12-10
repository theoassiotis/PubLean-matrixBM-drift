module

public import InfiniteDyson.AbsoluteGapDriftCompatibility
public import InfiniteDyson.TsaiDensityPropagationDrift

/-! Boundary flux for ordered regular gap solutions, Tsai arXiv:1405.6692v3,
(2.21)–(2.22) and Lemma 4.1(a). The factor `1/2` is included in the
coefficient `β/2` of the gap equation. -/

@[expose] public section
open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Difference of inverse distances at the same two particle labels. The
ordering assumption in the application is on their adjacent gaps. -/
def tsaiOrderedFluxTerm (x y : ℤ → ℝ) (i j : ℤ) : ℝ :=
  |x j - x i|⁻¹ - |y j - y i|⁻¹

/-- The interaction to the right of the boundary label. -/
def tsaiOrderedRightFlux (x y : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, if i < j then tsaiOrderedFluxTerm x y i j else 0

/-- The interaction to the left of the boundary label. -/
def tsaiOrderedLeftFlux (x y : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, if j < i then tsaiOrderedFluxTerm x y i j else 0

theorem tsaiOrderedFluxTerm_eq_mass {l u : ℤ → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hu : ∀ k, 0 ≤ u k) {i j : ℤ} (hij : i ≤ j) :
    tsaiOrderedFluxTerm (gapPrimitive l) (gapPrimitive u) i j =
      (intervalGapMass l i j)⁻¹ - (intervalGapMass u i j)⁻¹ := by
  have hmass (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) :
      0 ≤ intervalGapMass w i j := sum_nonneg fun k _ => hw k
  unfold tsaiOrderedFluxTerm
  rw [← intervalGapMass_eq_primitive_sub _ hij, ← intervalGapMass_eq_primitive_sub _ hij,
    abs_of_nonneg (hmass _ hl), abs_of_nonneg (hmass _ hu)]

theorem tsaiOrderedFluxTerm_symm (x y : ℤ → ℝ) (i j : ℤ) :
    tsaiOrderedFluxTerm x y i j = tsaiOrderedFluxTerm x y j i := by
  simp only [tsaiOrderedFluxTerm, abs_sub_comm]

theorem tsaiOrderedFluxTerm_nonneg {x y : ℤ → ℝ}
    (hx : StrictMono x) (hle : ∀ k, realGaps x k ≤ realGaps y k) (i j : ℤ) :
    0 ≤ tsaiOrderedFluxTerm x y i j := by
  suffices h : ∀ a b : ℤ, a ≤ b → 0 ≤ tsaiOrderedFluxTerm x y a b by
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [tsaiOrderedFluxTerm_symm]
      exact h j i hji
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab'
  · simp [tsaiOrderedFluxTerm]
  have hpos : 0 < x b - x a := sub_pos.mpr (hx hab')
  have hsum := sum_le_sum (s := Finset.Ico a b) (fun k _ => hle k)
  rw [sum_realGaps_Ico _ hab, sum_realGaps_Ico _ hab] at hsum
  unfold tsaiOrderedFluxTerm
  rw [abs_of_pos hpos, abs_of_pos (hpos.trans_le hsum)]
  exact sub_nonneg.mpr (inv_anti₀ hpos hsum)

theorem tsaiOrderedRightFlux_nonneg {x y : ℤ → ℝ}
    (hx : StrictMono x) (hle : ∀ k, realGaps x k ≤ realGaps y k) (i : ℤ) :
    0 ≤ tsaiOrderedRightFlux x y i := by
  apply tsum_nonneg
  intro j
  split_ifs
  · exact tsaiOrderedFluxTerm_nonneg hx hle i j
  · exact le_rfl

theorem tsaiOrderedLeftFlux_nonneg {x y : ℤ → ℝ}
    (hx : StrictMono x) (hle : ∀ k, realGaps x k ≤ realGaps y k) (i : ℤ) :
    0 ≤ tsaiOrderedLeftFlux x y i := by
  apply tsum_nonneg
  intro j
  split_ifs
  · exact tsaiOrderedFluxTerm_nonneg hx hle i j
  · exact le_rfl

/-- The pointwise signed reciprocal difference is the difference of the two
nonnegative direction masks defining the boundary flux. -/
theorem tsaiOrderedFluxTerm_signed {x y : ℤ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (i j : ℤ) : (y i - y j)⁻¹ - (x i - x j)⁻¹ =
      (if i < j then tsaiOrderedFluxTerm x y i j else 0) -
        (if j < i then tsaiOrderedFluxTerm x y i j else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [tsaiOrderedFluxTerm, ite_eq_left hij, ite_eq_right hij.not_gt, sub_zero,
      abs_of_pos (sub_pos.mpr (hx hij)), abs_of_pos (sub_pos.mpr (hy hij))]
    rw [show y i - y j = -(y j - y i) by ring, show x i - x j = -(x j - x i) by ring,
      inv_neg, inv_neg]
    ring
  · simp
  · simp only [tsaiOrderedFluxTerm, ite_eq_left hji, ite_eq_right hji.not_gt,
      abs_of_nonpos (sub_nonpos.mpr (hx hji).le), abs_of_nonpos (sub_nonpos.mpr (hy hji).le)]
    rw [show -(y j - y i) = y i - y j by ring, show -(x j - x i) = x i - x j by ring]
    ring

/-- The quantitative reciprocal bound holds uniformly when the second label
is at least `3/2` as far from the origin as the first. -/
theorem abs_tsaiOrderedFluxTerm_le_of_regular_deviation
    {x y : ℤ → ℝ} {κ ρ D : ℝ} (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ k, |x k - x 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hy : ∀ k, |y k - y 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    {i j : ℤ} (hj : 0 < |(j : ℝ)|) (hsep : 3 * |(i : ℝ)| ≤ 2 * |(j : ℝ)|)
    (hsmall : 4 * D * |(j : ℝ)| ^ (-κ) ≤ (ρ / 6) / 2) :
    |tsaiOrderedFluxTerm x y i j| ≤ (8 * D / (ρ / 6) ^ 2) * |(j : ℝ)| ^ (-1 - κ) := by
  let n := |(j : ℝ)|
  let d := |x j - x i|
  let e := |y j - y i|
  have hpow : |(i : ℝ)| ^ (1 - κ) ≤ n ^ (1 - κ) :=
    Real.rpow_le_rpow (abs_nonneg _) (by dsimp [n]; linarith) (by linarith)
  have hinc (z : ℤ → ℝ)
      (hz : ∀ k, |z k - z 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ)) :
      |z j - z i - ρ * ((j : ℝ) - (i : ℝ))| ≤ 2 * D * n ^ (1 - κ) := by
    calc
      _ = |(z j - z 0 - ρ * (j : ℝ)) - (z i - z 0 - ρ * (i : ℝ))| := by congr 1; ring
      _ ≤ |z j - z 0 - ρ * (j : ℝ)| + |z i - z 0 - ρ * (i : ℝ)| := abs_sub _ _
      _ ≤ 2 * D * n ^ (1 - κ) := by linarith [hz j, hz i, mul_le_mul_of_nonneg_left hpow hD]
  have hd : abs (d - ρ * |(j : ℝ) - (i : ℝ)|) ≤ 2 * D * n ^ (1 - κ) := by
    calc
      _ = abs (|x j - x i| - |ρ * ((j : ℝ) - (i : ℝ))|) := by
        rw [abs_mul, abs_of_pos hρ]
      _ ≤ _ := (abs_abs_sub_abs_le_abs_sub _ _).trans (hinc x hx)
  have he : abs (e - ρ * |(j : ℝ) - (i : ℝ)|) ≤ 2 * D * n ^ (1 - κ) := by
    calc
      _ = abs (|y j - y i| - |ρ * ((j : ℝ) - (i : ℝ))|) := by
        rw [abs_mul, abs_of_pos hρ]
      _ ≤ _ := (abs_abs_sub_abs_le_abs_sub _ _).trans (hinc y hy)
  have hdist : n / 3 ≤ |(j : ℝ) - (i : ℝ)| := by
    have ht := abs_sub_abs_le_abs_sub (j : ℝ) (i : ℝ)
    dsimp [n]
    linarith
  have hden : (ρ / 6) * n ≤ |d| := by
    rw [abs_of_nonneg (abs_nonneg _)]
    have hn : 0 < n := hj
    have hrep : n ^ (1 - κ) = n * n ^ (-κ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn]
      congr 1
    have hsc : 2 * D * n ^ (1 - κ) ≤ (ρ / 6) * n := by
      rw [hrep]
      have hsmall' : 4 * D * n ^ (-κ) ≤ (ρ / 6) / 2 := hsmall
      calc
        _ = (4 * D * n ^ (-κ)) * n / 2 := by ring
        _ ≤ (((ρ / 6) / 2) * n) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall' hn.le) (by norm_num)
        _ ≤ _ := by nlinarith [mul_nonneg hρ.le hn.le]
    have hd₀ := (abs_le.mp hd).1
    have hdist' := mul_le_mul_of_nonneg_left hdist hρ.le
    linarith
  have hdelta : |e - d| ≤ 4 * D * n ^ (1 - κ) := by
    calc
      _ = |(e - ρ * |(j : ℝ) - (i : ℝ)|) - (d - ρ * |(j : ℝ) - (i : ℝ)|)| := by
        congr 1
        ring
      _ ≤ abs (e - ρ * |(j : ℝ) - (i : ℝ)|) + abs (d - ρ * |(j : ℝ) - (i : ℝ)|) := abs_sub _ _
      _ ≤ _ := by linarith
  change |d⁻¹ - e⁻¹| ≤ (8 * D / (ρ / 6) ^ 2) * n ^ (-1 - κ)
  rw [abs_sub_comm]
  calc
    _ ≤ (2 * (4 * D) / (ρ / 6) ^ 2) * n ^ (-1 - κ) :=
      abs_inv_sub_inv_le_of_linear_displacement (by positivity) hj (by positivity)
        hden hdelta hsmall
    _ = _ := by ring


/-- A compact time window with regular controls has a common sublinear
primitive-deviation bound for both of its ordered gap paths. -/
theorem exists_tsaiOrdered_primitives_deviation {x y : Time → ℤ → ℝ}
    {κ ρ p : ℝ} (hx : RegularGapPath κ ρ p x) (hy : RegularGapPath κ ρ p y) (T : Time) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ t ≤ T, ∀ k, |x t k - x t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ)) ∧
      (∀ t ≤ T, ∀ k, |y t k - y t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ)) := by
  obtain ⟨Dx, Mx, hX⟩ := hx.2.2 T
  obtain ⟨Dy, My, hY⟩ := hy.2.2 T
  let D := max 0 (max Dx Dy)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_, ?_⟩
  · intro t ht k
    by_cases hk : k = 0
    · subst k
      simp only [sub_self, Int.cast_zero, mul_zero, abs_zero]
      positivity
    · exact ((hX t ht).particle_deviation (hx.1 t) hk).trans
        (mul_le_mul_of_nonneg_right ((le_max_left Dx Dy).trans (le_max_right _ _)) (by positivity))
  · intro t ht k
    by_cases hk : k = 0
    · subst k
      simp only [sub_self, Int.cast_zero, mul_zero, abs_zero]
      positivity
    · exact ((hY t ht).particle_deviation (hy.1 t) hk).trans
        (mul_le_mul_of_nonneg_right ((le_max_right Dx Dy).trans (le_max_right _ _)) (by positivity))

/-- One threshold controls the far flux uniformly over a compact-time
regularity event and over all eligible choices of endpoint. -/
theorem exists_tsaiOrdered_flux_tail_bound {τ : Type*} {S : Set τ} {x y : τ → ℤ → ℝ}
    {κ ρ D : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ t ∈ S, ∀ k, |x t k - x t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hy : ∀ t ∈ S, ∀ k, |y t k - y t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ)) :
    ∃ M : ℕ, ∀ t ∈ S, ∀ i j : ℤ, j ∉ labelBlock M → 3 * |(i : ℝ)| ≤ 2 * |(j : ℝ)| →
      |tsaiOrderedFluxTerm (x t) (y t) i j| ≤
        (8 * D / (ρ / 6) ^ 2) * |(j : ℝ)| ^ (-1 - κ) := by
  obtain ⟨M, _, hM⟩ := exists_reciprocal_displacement_threshold (A := 4 * D)
    (c := ρ / 6) hκ (by positivity) 0
  refine ⟨M, ?_⟩
  intro t ht i j hj hsep
  obtain ⟨_, hj₀, hsmall⟩ := hM M le_rfl j hj
  exact abs_tsaiOrderedFluxTerm_le_of_regular_deviation hκ₁ hρ hD (hx t ht) (hy t ht) hj₀ hsep hsmall

private theorem eventually_tsaiOrdered_flux_mask_bound {τ : Type*} {S : Set τ}
    {x y : τ → ℤ → ℝ} {κ ρ D : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ t ∈ S, ∀ k, |x t k - x t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hy : ∀ t ∈ S, ∀ k, |y t k - y t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (i : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    ∀ᶠ j : ℤ in cofinite, ∀ t ∈ S, ‖if p j then tsaiOrderedFluxTerm (x t) (y t) i j else 0‖ ≤
      (8 * D / (ρ / 6) ^ 2) * |(j : ℝ)| ^ (-1 - κ) := by
  obtain ⟨M, hM⟩ := exists_tsaiOrdered_flux_tail_bound hκ hκ₁ hρ hD hx hy
  let K := max M (2 * i.natAbs)
  filter_upwards [(labelBlock K).finite_toSet.compl_mem_cofinite] with j hj t ht
  have hjK : j ∉ labelBlock K := hj
  have hjM : j ∉ labelBlock M := by
    contrapose! hjK
    simp only [labelBlock, Finset.mem_Icc] at *
    have hMK : (M : ℤ) ≤ (K : ℤ) := by exact_mod_cast le_max_left M (2 * i.natAbs)
    exact ⟨by omega, by omega⟩
  have hcast : (i.natAbs : ℝ) = |(i : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs i)
  have hjabs := abs_label_gt_of_not_mem hjK
  have hK : ((2 * i.natAbs : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right M (2 * i.natAbs)
  have hsep : 3 * |(i : ℝ)| ≤ 2 * |(j : ℝ)| := by
    have hK' : (2 : ℝ) * i.natAbs ≤ K := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hK
    rw [hcast] at hK'
    linarith [abs_nonneg (i : ℝ)]
  split_ifs
  · simpa only [Real.norm_eq_abs] using hM t ht i j hjM hsep
  · rw [norm_zero]
    positivity

private theorem summable_tsaiOrdered_flux_majorant {κ ρ D : ℝ} (hκ : 0 < κ) :
    Summable (fun j : ℤ => (8 * D / (ρ / 6) ^ 2) * |(j : ℝ)| ^ (-1 - κ)) := by
  have hs : Summable (fun j : ℤ => |(j : ℝ)| ^ (-1 - κ)) := by
    convert Real.summable_abs_int_rpow (by linarith : (1 : ℝ) < 1 + κ) using 1
    funext j
    congr 1
    ring
  exact hs.mul_left _

/-- A fixed boundary has a summable directional flux, with all exclusions
represented by a mask. -/
theorem summable_tsaiOrdered_flux_mask {x y : ℤ → ℝ} {κ ρ D : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ k, |x k - x 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hy : ∀ k, |y k - y 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (i : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    Summable (fun j : ℤ => if p j then tsaiOrderedFluxTerm x y i j else 0) := by
  apply (summable_tsaiOrdered_flux_majorant (ρ := ρ) (D := D) hκ).of_norm_bounded_eventually
  filter_upwards [eventually_tsaiOrdered_flux_mask_bound (S := (univ : Set Unit))
    (x := fun _ => x) (y := fun _ => y) hκ hκ₁ hρ hD (fun _ _ => hx) (fun _ _ => hy) i p]
    with j hj
  exact hj () (mem_univ ())

/-- Uniform convergence of the finite boundary interactions on each compact
time interval, used for continuity and integration of the positive fluxes. -/
theorem tendstoUniformlyOn_tsaiOrdered_flux_mask {τ : Type*} {S : Set τ} {x y : τ → ℤ → ℝ}
    {κ ρ D : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hx : ∀ t ∈ S, ∀ k, |x t k - x t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hy : ∀ t ∈ S, ∀ k, |y t k - y t 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (i : ℤ) (p : ℤ → Prop) [DecidablePred p] :
    TendstoUniformlyOn (fun K t => ∑ j ∈ labelBlock K,
      if p j then tsaiOrderedFluxTerm (x t) (y t) i j else 0)
      (fun t => ∑' j : ℤ, if p j then tsaiOrderedFluxTerm (x t) (y t) i j else 0) atTop S := by
  intro ε hε
  exact tendsto_labelBlock.eventually
    (tendstoUniformlyOn_tsum_of_cofinite_eventually (summable_tsaiOrdered_flux_majorant hκ)
      (eventually_tsaiOrdered_flux_mask_bound hκ hκ₁ hρ hD hx hy i p) ε hε)

/-- The sign and normalization of (2.22) in the native principal drift. -/
theorem principalDrift_sub_eq_tsaiOrdered_flux {x y : ℤ → ℝ} {κ ρ p D : ℝ}
    (hx : RegularGaps κ ρ p (realGaps x)) (hy : RegularGaps κ ρ p (realGaps y))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hX : ∀ k, |x k - x 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ))
    (hY : ∀ k, |y k - y 0 - ρ * (k : ℝ)| ≤ D * |(k : ℝ)| ^ (1 - κ)) (i : ℤ) :
    principalDrift y i - principalDrift x i = tsaiOrderedRightFlux x y i - tsaiOrderedLeftFlux x y i := by
  have hfin := (hy.labelCenteredDrift_tendsto hκ hρ i).sub (hx.labelCenteredDrift_tendsto hκ hρ i)
  have hr := ((summable_tsaiOrdered_flux_mask hκ hκ₁ hρ hD hX hY i (i < ·)).hasSum.comp
    tendsto_labelBlock)
  have hl := ((summable_tsaiOrdered_flux_mask hκ hκ₁ hρ hD hX hY i (· < i)).hasSum.comp
    tendsto_labelBlock)
  apply tendsto_nhds_unique hfin
  apply (hr.sub hl).congr'
  apply Eventually.of_forall
  intro K
  change (∑ j ∈ labelBlock K, (if i < j then tsaiOrderedFluxTerm x y i j else 0)) -
    (∑ j ∈ labelBlock K, (if j < i then tsaiOrderedFluxTerm x y i j else 0)) =
      (∑ j ∈ labelBlock K, (y i - y j)⁻¹) - (∑ j ∈ labelBlock K, (x i - x j)⁻¹)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => (tsaiOrderedFluxTerm_signed hx.strictMono hy.strictMono i j).symm


/-- Finite gap sums make each anchored primitive coordinate continuous. -/
theorem continuous_tsaiOrdered_gapPrimitive {z : Time → ℤ → ℝ}
    (hz : ∀ j, Continuous (fun t => z t j)) (i : ℤ) :
    Continuous (fun t => gapPrimitive (z t) i) := by
  by_cases hi : 0 ≤ i
  · simpa only [gapPrimitive_of_nonneg _ hi] using
      (continuous_finsetSum (Finset.Ico 0 i) (fun j _ => hz j))
  · have hi' : i ≤ 0 := le_of_not_ge hi
    simp only [gapPrimitive_of_nonpos _ hi']
    exact (continuous_finsetSum (Finset.Ico i 0) (fun j _ => hz j)).neg

/-- Masked interaction sums of the regular paths are continuous on compact
time intervals, including for one-sided tails. -/
theorem continuousOn_tsaiOrdered_flux_mask {x y : Time → ℤ → ℝ} {κ ρ p : ℝ}
    (hx : RegularGapPath κ ρ p x) (hy : RegularGapPath κ ρ p y)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ)
    (hxc : ∀ j, Continuous (fun t => x t j)) (hyc : ∀ j, Continuous (fun t => y t j))
    (T : Time) (i : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ContinuousOn (fun t => ∑' j : ℤ, if P j then tsaiOrderedFluxTerm (x t) (y t) i j else 0)
      (Iic T) := by
  obtain ⟨D, hD, hX, hY⟩ := exists_tsaiOrdered_primitives_deviation hx hy T
  apply (tendstoUniformlyOn_tsaiOrdered_flux_mask hκ hκ₁ hρ hD hX hY i P).continuousOn
  apply Frequently.of_forall
  intro K
  apply continuousOn_finsetSum
  intro j _
  by_cases hP : P j
  · simp only [ite_eq_left hP]
    by_cases hji : j = i
    · subst j
      have he : (fun t : Time => tsaiOrderedFluxTerm (x t) (y t) i i) = fun _ => 0 := by
        funext t
        simp [tsaiOrderedFluxTerm]
      rw [he]
      exact continuousOn_const
    · apply Continuous.continuousOn
      unfold tsaiOrderedFluxTerm
      apply Continuous.sub
      · apply ((hxc j).sub (hxc i)).abs.inv₀
        intro t
        exact abs_ne_zero.mpr (sub_ne_zero.mpr ((hx.regularGaps_at t).strictMono.injective.ne hji))
      · apply ((hyc j).sub (hyc i)).abs.inv₀
        intro t
        exact abs_ne_zero.mpr (sub_ne_zero.mpr ((hy.regularGaps_at t).strictMono.injective.ne hji))
  · simp only [ite_eq_right hP]
    exact continuousOn_const

/-- Integrability needed to compare the two boundary terms on a time subinterval. -/
theorem intervalIntegrable_tsaiOrdered_flux_mask {x y : Time → ℤ → ℝ} {κ ρ p : ℝ}
    (hx : RegularGapPath κ ρ p x) (hy : RegularGapPath κ ρ p y)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ)
    (hxc : ∀ j, Continuous (fun t => x t j)) (hyc : ∀ j, Continuous (fun t => y t j))
    (u v : Time) (i : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    IntervalIntegrable (fun t : ℝ => ∑' j : ℤ,
      if P j then tsaiOrderedFluxTerm (x t.toNNReal) (y t.toNNReal) i j else 0)
      volume (u : ℝ) (v : ℝ) := by
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_tsaiOrdered_flux_mask hx hy hκ hκ₁ hρ hxc hyc (max u v) i P).comp
    continuous_real_toNNReal.continuousOn
  intro t ht
  apply Real.toNNReal_le_iff_le_coe.mpr
  apply ht.2.trans_eq
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (show (u : ℝ) ≤ v by exact_mod_cast h)]
  · rw [max_eq_left h, max_eq_left (show (v : ℝ) ≤ u by exact_mod_cast h)]

/-- The mass excess of a finite gap interval for the ordered pair. -/
def tsaiOrderedGapExcess (l u : ℤ → ℝ) (a b : ℤ) : ℝ :=
  intervalGapMass (fun i => u i - l i) a b

theorem tsaiOrderedGapExcess_eq_sub (l u : ℤ → ℝ) (a b : ℤ) :
    tsaiOrderedGapExcess l u a b = intervalGapMass u a b - intervalGapMass l a b := by
  unfold tsaiOrderedGapExcess intervalGapMass
  rw [Finset.sum_sub_distrib]

/-- After cancelling the common noise, the mass difference changes only by
its signed boundary fluxes, with the precise coefficient in Tsai (2.21). -/
theorem LowerDensityGapSolution.ae_tsaiOrdered_gap_evolution
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B L U : Particles Ω} {β ρ₀ κ ρ p : ℝ} {w : ℤ → ℝ}
    (hL : LowerDensityGapSolution P F B L β ρ₀ w)
    (hU : LowerDensityGapSolution P F B U β ρ₀ w)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hρ : 0 < ρ)
    (hLo : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => L i t ω)))
    (hUp : ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => U i t ω))) :
    ∀ᵐ ω ∂P,
      let x := fun t : Time => gapPrimitive (fun i => L i t ω)
      let y := fun t : Time => gapPrimitive (fun i => U i t ω)
      (∀ i (u v : Time),
        IntervalIntegrable (fun t : ℝ => tsaiOrderedRightFlux (x t.toNNReal) (y t.toNNReal) i)
          volume (u : ℝ) (v : ℝ) ∧
        IntervalIntegrable (fun t : ℝ => tsaiOrderedLeftFlux (x t.toNNReal) (y t.toNNReal) i)
          volume (u : ℝ) (v : ℝ)) ∧
      ∀ a b : ℤ, a ≤ b → ∀ s t : Time,
        tsaiOrderedGapExcess (fun i => L i t ω) (fun i => U i t ω) a b -
          tsaiOrderedGapExcess (fun i => L i s ω) (fun i => U i s ω) a b =
        β / 2 * ∫ r in (s : ℝ)..(t : ℝ),
          (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) b -
            tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) b) -
          (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) a -
            tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) a) := by
  filter_upwards [hL.ae_summed_gap_evolution, hU.ae_summed_gap_evolution, hLo, hUp, hL.2, hU.2]
    with ω hLe hUe hx hy hl hu
  let x := fun t : Time => gapPrimitive (fun i => L i t ω)
  let y := fun t : Time => gapPrimitive (fun i => U i t ω)
  have hxc (i : ℤ) : Continuous (fun t => x t i) := continuous_tsaiOrdered_gapPrimitive hl.1 i
  have hyc (i : ℤ) : Continuous (fun t => y t i) := continuous_tsaiOrdered_gapPrimitive hu.1 i
  refine ⟨fun i s t => ⟨?_, ?_⟩, ?_⟩
  · exact intervalIntegrable_tsaiOrdered_flux_mask hx hy hκ hκ₁ hρ hxc hyc s t i (i < ·)
  · exact intervalIntegrable_tsaiOrdered_flux_mask hx hy hκ hκ₁ hρ hxc hyc s t i (· < i)
  intro a b hab s t
  obtain ⟨hLInt, hLTime⟩ := hLe a b hab s t
  obtain ⟨hUInt, hUTime⟩ := hUe a b hab s t
  let DL := fun r : ℝ => ∑ i ∈ Ico a b, absoluteAdjacentGapDrift (x r.toNNReal) i
  let DU := fun r : ℝ => ∑ i ∈ Ico a b, absoluteAdjacentGapDrift (y r.toNNReal) i
  have heq (r : ℝ) : DU r - DL r =
      (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) b -
        tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) b) -
      (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) a -
        tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) a) := by
    obtain ⟨D, hD, hX, hY⟩ := exists_tsaiOrdered_primitives_deviation hx hy r.toNNReal
    have hregX := hx.regularGaps_at r.toNNReal
    have hregY := hy.regularGaps_at r.toNNReal
    change RegularGaps κ ρ p (realGaps (x r.toNNReal)) at hregX
    change RegularGaps κ ρ p (realGaps (y r.toNNReal)) at hregY
    simp only [DU, DL, hregX.absoluteAdjacentGapDrift_eq_infiniteGapDrift hκ hρ,
      hregY.absoluteAdjacentGapDrift_eq_infiniteGapDrift hκ hρ]
    change (∑ i ∈ Ico a b, realGaps (principalDrift (y r.toNNReal)) i) -
      (∑ i ∈ Ico a b, realGaps (principalDrift (x r.toNNReal)) i) = _
    rw [sum_realGaps_Ico _ hab, sum_realGaps_Ico _ hab, ←
      principalDrift_sub_eq_tsaiOrdered_flux hregX hregY hκ hκ₁ hρ hD
        (hX _ le_rfl) (hY _ le_rfl), ←
      principalDrift_sub_eq_tsaiOrdered_flux hregX hregY hκ hκ₁ hρ hD
        (hX _ le_rfl) (hY _ le_rfl)]
    ring
  change tsaiOrderedGapExcess _ _ a b - tsaiOrderedGapExcess _ _ a b = β / 2 *
    ∫ r in (s : ℝ)..(t : ℝ),
      (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) b -
        tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) b) -
      (tsaiOrderedRightFlux (x r.toNNReal) (y r.toNNReal) a -
        tsaiOrderedLeftFlux (x r.toNNReal) (y r.toNNReal) a)
  simp only [tsaiOrderedGapExcess_eq_sub]
  simp_rw [← heq]
  rw [intervalIntegral.integral_sub (show IntervalIntegrable DU volume _ _ from hUInt)
    (show IntervalIntegrable DL volume _ _ from hLInt)]
  change _ = β / 2 * ((∫ r in (s : ℝ)..(t : ℝ), DU r) - ∫ r in (s : ℝ)..(t : ℝ), DL r)
  linarith only [hLTime, hUTime]

end
end InfiniteDyson
