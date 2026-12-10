module

public import InfiniteDyson.TsaiStationaryGapDensityCore
public import InfiniteDyson.RegularReciprocal
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Signed block conventions and the fixed-time lower-density predicate
used in Tsai, arXiv:1405.6692v3, Lemma 5.4. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped BigOperators ENNReal Topology
namespace InfiniteDyson

/-- The fixed-time version of the source lower-density qualification. -/
def TsaiFixedGapLowerDensity (γ : ℝ) (l : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
    γ-ε ≤ gapAverage l 1 m

/-- The same finite average before passing from nonnegative extended reals
to the finite nonnegative gaps in the construction. -/
def tsaiStationaryGapAverage (l : ℤ → ℝ≥0∞) (m : ℤ) : ℝ≥0∞ :=
  (∑ i ∈ gapBlock m, l i) / ((gapBlock m).card : ℝ≥0∞)

theorem tsaiStationaryGapAverage_ofReal {l : ℤ → ℝ}
    (hl : ∀ i, 0 ≤ l i) (m : ℤ) :
    tsaiStationaryGapAverage (fun i => ENNReal.ofReal (l i)) m =
      ENNReal.ofReal (gapAverage l 1 m) := by
  by_cases hm : m = 0
  · subst m
    simp [tsaiStationaryGapAverage, gapAverage, gapBlock]
  · have hc : 0 < ((gapBlock m).card : ℝ) := by
      rw [gapBlock_card]
      exact abs_pos.mpr (by exact_mod_cast hm)
    simp only [tsaiStationaryGapAverage, gapAverage, Real.rpow_eq_pow, Real.rpow_one,
      ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hl i)]

theorem tsai_sum_Ico_natCast {A : Type*} [AddCommMonoid A]
    (f : ℤ → A) (k : ℕ) :
    (∑ i ∈ Finset.Ico 0 (k:ℤ), f i) = ∑ j ∈ Finset.range k, f (j:ℤ) := by
  symm
  apply Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.range k) => (j:ℤ))
  · intro j hj
    simp only [Finset.mem_Ico, Finset.mem_range] at *
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
  · intro a ha b hb he
    exact_mod_cast he
  · intro i hi
    have hi0 : 0 ≤ i := (Finset.mem_Ico.mp hi).1
    refine ⟨i.toNat, ?_, Int.toNat_of_nonneg hi0⟩
    apply Finset.mem_range.mpr
    have hi1 := (Finset.mem_Ico.mp hi).2
    omega
  · intro j hj
    rfl

theorem tsaiStationaryGapAverage_natCast (l : ℤ → ℝ≥0∞) (k : ℕ) :
    tsaiStationaryGapAverage l (k:ℤ) =
      (∑ j ∈ Finset.range k, l (j:ℤ)) / (k:ℝ≥0∞) := by
  have hs := tsai_sum_Ico_natCast l k
  have hc : (Finset.Ico (0:ℤ) (k:ℤ)).card = k := by
    simpa using Int.card_Ico_of_le 0 (k:ℤ) (Nat.cast_nonneg _)
  simpa only [tsaiStationaryGapAverage, gapBlock,
    min_eq_left (Nat.cast_nonneg k), max_eq_right (Nat.cast_nonneg k), hc] using
    congrArg (fun a : ℝ≥0∞ => a/(k:ℝ≥0∞)) hs

theorem tsaiStationaryGapAverage_neg_natCast (l : ℤ → ℝ≥0∞) (k : ℕ) :
    tsaiStationaryGapAverage l (-(k:ℤ)) =
      (∑ j ∈ Finset.range k, l (-(j:ℤ)-1)) / (k:ℝ≥0∞) := by
  have hr : (∑ i ∈ Finset.Ico (-(k:ℤ)) 0, l i) =
      ∑ i ∈ Finset.Ico 0 (k:ℤ), l (-i-1) := by
    symm
    let e : ℤ ≃ ℤ := ⟨fun i => -i-1, fun i => -i-1,
      by intro i; dsimp; omega, by intro i; dsimp; omega⟩
    apply Finset.sum_equiv e
    · intro i
      simp only [Finset.mem_Ico]
      change (0 ≤ i ∧ i < (k:ℤ)) ↔ -(k:ℤ) ≤ -i-1 ∧ -i-1 < 0
      omega
    · intro i hi
      rfl
  have hc : (Finset.Ico (-(k:ℤ)) (0:ℤ)).card = k := by
    simp
  dsimp [tsaiStationaryGapAverage, gapBlock]
  rw [min_eq_right (by omega), max_eq_left (by omega), hc, hr,
    tsai_sum_Ico_natCast (fun i => l (-i-1)) k]

theorem ofReal_le_liminf_of_eventually_lower {f : ℕ → ℝ} {γ : ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, γ-ε ≤ f k) :
    ENNReal.ofReal γ ≤ liminf (fun k => ENNReal.ofReal (f k)) atTop := by
  have hb (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (γ-ε) ≤
      liminf (fun k => ENNReal.ofReal (f k)) atTop :=
    le_liminf_of_le (by isBoundedDefault) ((hf ε hε).mono fun k hk => ENNReal.ofReal_le_ofReal hk)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (γ-1/((n:ℝ)+1))) atTop
      (𝓝 (ENNReal.ofReal γ)) := by
    apply ENNReal.tendsto_ofReal
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto ht (Eventually.of_forall (fun n => hb _ (by positivity)))

theorem eventually_lower_of_ofReal_le_liminf {f : ℕ → ℝ} {γ : ℝ}
    (hf : ∀ k, 0 ≤ f k)
    (hlim : ENNReal.ofReal γ ≤ liminf (fun k => ENNReal.ofReal (f k)) atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, γ-ε ≤ f k := by
  by_cases hγ : 0 < γ
  · have hlt : ENNReal.ofReal (γ-ε) < ENNReal.ofReal γ :=
      (ENNReal.ofReal_lt_ofReal_iff hγ).mpr (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hlim)] with k hk
    by_contra hn
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_ge hn)) hk
  · exact Eventually.of_forall (fun k => by linarith [hf k])

theorem TsaiFixedGapLowerDensity.eventually_natCast {γ : ℝ} {l : ℤ → ℝ}
    (h : TsaiFixedGapLowerDensity γ l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, γ-ε ≤ gapAverage l 1 (k:ℤ) := by
  obtain ⟨M,hM⟩ := h ε hε
  filter_upwards [eventually_ge_atTop (max M 1)] with k hk
  exact hM _ (by simpa using (le_max_left M 1).trans hk) (by omega)

theorem TsaiFixedGapLowerDensity.eventually_neg_natCast {γ : ℝ} {l : ℤ → ℝ}
    (h : TsaiFixedGapLowerDensity γ l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, γ-ε ≤ gapAverage l 1 (-(k:ℤ)) := by
  obtain ⟨M,hM⟩ := h ε hε
  filter_upwards [eventually_ge_atTop (max M 1)] with k hk
  exact hM _ (by simpa using (le_max_left M 1).trans hk) (by omega)

/-- The two one-sided ergodic density statements are exactly the source's
signed-label epsilon statement, including its half-open negative block. -/
theorem tsaiFixedGapLowerDensity_iff_signed_liminf {γ : ℝ} {l : ℤ → ℝ}
    (hl : ∀ i, 0 ≤ l i) : TsaiFixedGapLowerDensity γ l ↔
      (ENNReal.ofReal γ ≤ liminf (fun k : ℕ =>
        tsaiStationaryGapAverage (fun i => ENNReal.ofReal (l i)) (k:ℤ)) atTop) ∧
      (ENNReal.ofReal γ ≤ liminf (fun k : ℕ =>
        tsaiStationaryGapAverage (fun i => ENNReal.ofReal (l i)) (-(k:ℤ))) atTop) := by
  simp_rw [tsaiStationaryGapAverage_ofReal hl]
  constructor
  · intro h
    exact ⟨ofReal_le_liminf_of_eventually_lower (fun ε hε => h.eventually_natCast hε),
      ofReal_le_liminf_of_eventually_lower (fun ε hε => h.eventually_neg_natCast hε)⟩
  · rintro ⟨hp,hn⟩ ε hε
    have hnonneg (m : ℤ) : 0 ≤ gapAverage l 1 m := by
      simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one]
      exact div_nonneg (Finset.sum_nonneg (fun i _ => hl i)) (Nat.cast_nonneg _)
    obtain ⟨Mp,hMp⟩ := eventually_atTop.mp
      (eventually_lower_of_ofReal_le_liminf (fun k => hnonneg (k:ℤ)) hp hε)
    obtain ⟨Mn,hMn⟩ := eventually_atTop.mp
      (eventually_lower_of_ofReal_le_liminf (fun k => hnonneg (-(k:ℤ))) hn hε)
    refine ⟨max Mp Mn, ?_⟩
    intro m hm hm0
    by_cases hmpos : 0 ≤ m
    · have hcast : (m.natAbs:ℤ) = m := by omega
      simpa only [hcast] using hMp m.natAbs ((le_max_left Mp Mn).trans hm)
    · have hcast : -(m.natAbs:ℤ) = m := by omega
      simpa only [hcast] using hMn m.natAbs ((le_max_right Mp Mn).trans hm)

end InfiniteDyson
