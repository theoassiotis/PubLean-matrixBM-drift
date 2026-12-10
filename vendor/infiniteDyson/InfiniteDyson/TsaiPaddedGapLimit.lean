module

public import InfiniteDyson.TsaiForcedGapComparison
public import InfiniteDyson.TsaiGapCompression
public import InfiniteDyson.UpperEnvelopeCanonicalIdentity

/-! Dominated passage after the positive compact-prefix bound in Tsai,
arXiv:1405.6692v3, Proposition 5.6, and the greatest-solution comparison
in Proposition 2.5. Both the lagged iteration and the unlagged dyadic
sequence use the same summable compression majorant. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The pointwise infimum of a decreasing countable family of gap paths. -/
def tsaiGapArrayLimit (Q : ℕ → ℤ → Time → ℝ) (i : ℤ) (t : Time) : ℝ :=
  ⨅ n, Q n i t

private theorem bddBelow_gapArray {Q : ℕ → ℤ → Time → ℝ}
    (hpos : ∀ n i t, 0 < Q n i t) (i : ℤ) (t : Time) : BddBelow (range fun n => Q n i t) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n i t).le⟩

theorem tendsto_tsaiGapArrayLimit {Q : ℕ → ℤ → Time → ℝ}
    (hpos : ∀ n i t, 0 < Q n i t) (hanti : ∀ i t, Antitone (fun n => Q n i t))
    (i : ℤ) (t : Time) : Tendsto (fun n => Q n i t) atTop (𝓝 (tsaiGapArrayLimit Q i t)) :=
  tendsto_atTop_ciInf (hanti i t) (bddBelow_gapArray hpos i t)

private theorem abs_gapPrimitive_mono_of_nonneg {z w : ℤ → ℝ}
    (hz : ∀ j, 0 ≤ z j) (hzw : ∀ j, z j ≤ w j) (i : ℤ) :
    |gapPrimitive z i| ≤ |gapPrimitive w i| := by
  have hs (l u : ℤ) :
      |∑ j ∈ Finset.Ico l u, z j| ≤ |∑ j ∈ Finset.Ico l u, w j| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hz j),
      abs_of_nonneg (Finset.sum_nonneg fun j _ => (hz j).trans (hzw j))]
    exact Finset.sum_le_sum fun j _ => hzw j
  by_cases hi : 0 ≤ i
  · simpa only [gapPrimitive_of_nonneg _ hi] using hs 0 i
  · have hi' : i ≤ 0 := le_of_not_ge hi
    simpa only [gapPrimitive_of_nonpos _ hi', abs_neg] using hs i 0

private theorem tsaiGapArrayLimit_kernelMajorant
    {Q : ℕ → ℤ → Time → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQc : ∀ n i, Continuous (Q n i)) (hQp : ∀ n i t, 0 < Q n i t)
    (hLocal : ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit Q i t)
    (hDensity : UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit Q i t))
    (i : ℤ) (T : Time) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ t ≤ T, ∀ k,
      tsaiGapCompressionKernel i k (fun j => tsaiGapArrayLimit Q j t) ≤ b k := by
  let L := tsaiGapArrayLimit Q
  have hLp (t : Time) (j : ℤ) : 0 < L j t := by
    obtain ⟨ε, hε, hL⟩ := hLocal j t
    exact hε.trans_le (hL t le_rfl)
  apply hDensity.exists_tsaiGapCompressionKernelMajorant_of_bounds hρ hLp i T
  · intro j
    have hc : Continuous (fun t => gapPrimitive (fun k => Q 0 k t) j) := by
      simpa only [gapPrimitive_zero, sub_zero] using
        (continuous_particle_difference_of_gaps
          (x := fun t => gapPrimitive (fun k => Q 0 k t))
          (fun k => by simpa only [realGaps_gapPrimitive] using hQc 0 k) j)
    refine ⟨compactPrefixAbs (fun t => gapPrimitive (fun k => Q 0 k t) j) T, ?_⟩
    intro t ht
    refine (abs_gapPrimitive_mono_of_nonneg (fun k => (hLp t k).le) ?_ j).trans
      (le_compactPrefixAbs hc ht)
    exact fun k => ciInf_le (bddBelow_gapArray hQp k t) 0
  intro k
  by_cases hki : k = i
  · subst k
    exact ⟨0, fun _ _ => by simp [tsaiGapCompressionKernel]⟩
  by_cases hks : k = i + 1
  · subst k
    exact ⟨0, fun _ _ => by simp [tsaiGapCompressionKernel]⟩
  have hmass (l u : ℤ) (hlu : l < u) : ∃ ε : ℝ, 0 < ε ∧
      ∀ t ≤ T, ε ≤ intervalGapMass (fun j => L j t) l u := by
    obtain ⟨ε, hε, he⟩ := hLocal l T
    exact ⟨ε, hε, fun t ht => (he t ht).trans (Finset.single_le_sum
      (fun j _ => (hLp t j).le) (Finset.mem_Ico.mpr ⟨le_rfl, hlu⟩))⟩
  have hd : ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapCompressionDistance i k (fun j => L j t) := by
    by_cases hk : k ≤ i
    · simpa only [tsaiGapCompressionDistance, ite_eq_left hk] using hmass k i (by omega)
    · simpa only [tsaiGapCompressionDistance, ite_eq_right hk] using hmass (i + 1) k (by omega)
  obtain ⟨ε, hε, he⟩ := hd
  exact ⟨(ε ^ 2)⁻¹, fun t ht => inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le (he t ht) 2)⟩

private theorem tendsto_tsaiGapCompressionTerm
    {y : ℕ → ℝ} {y₀ : ℝ} (hy : Tendsto y atTop (𝓝 y₀)) (hy₀ : 0 ≤ y₀)
    {z : ℕ → ℤ → ℝ} {z₀ : ℤ → ℝ} (hz : ∀ j, Tendsto (fun n => z n j) atTop (𝓝 (z₀ j)))
    (hz₀ : ∀ j, 0 < z₀ j) (i k : ℤ) :
    Tendsto (fun n => tsaiGapCompressionTerm i k (y n) (z n)) atTop
      (𝓝 (tsaiGapCompressionTerm i k y₀ z₀)) := by
  by_cases hki : k = i
  · subst k
    simp only [tsaiGapCompressionTerm, tsaiGapCompressionDistance_self, zero_mul, div_zero]
    exact tendsto_const_nhds
  by_cases hks : k = i + 1
  · subst k
    simp only [tsaiGapCompressionTerm, tsaiGapCompressionDistance_succ, zero_mul, div_zero]
    exact tendsto_const_nhds
  have hd : Tendsto (fun n => tsaiGapCompressionDistance i k (z n)) atTop
      (𝓝 (tsaiGapCompressionDistance i k z₀)) := by
    by_cases hk : k ≤ i
    · simpa only [tsaiGapCompressionDistance, ite_eq_left hk, intervalGapMass] using
        (tendsto_finsetSum (Finset.Ico k i) (fun j _ => hz j))
    · simpa only [tsaiGapCompressionDistance, ite_eq_right hk, intervalGapMass] using
        (tendsto_finsetSum (Finset.Ico (i + 1) k) (fun j _ => hz j))
  have hp := tsaiGapCompressionDistance_pos hz₀ hki hks
  exact hy.div (hd.mul (hy.add hd)) (mul_pos hp (add_pos_of_nonneg_of_pos hy₀ hp)).ne'

private theorem tsaiGapCompression_norm_le_of_majorant {z : ℤ → ℝ}
    (hz : ∀ j, 0 ≤ z j) {y M : ℝ} (hy : 0 ≤ y) (hM : y ≤ M) (i : ℤ)
    {b : ℤ → ℝ} (hb : Summable b) (hcap : ∀ k, tsaiGapCompressionKernel i k z ≤ b k) :
    ‖tsaiGapCompression i y z‖ ≤ (1 / 2) * ∑' k, M * b k := by
  have hBound (k : ℤ) : ‖tsaiGapCompressionTerm i k y z‖ ≤ M * b k :=
    (tsaiGapCompressionTerm_le_mul_kernel i k hz hy).trans
      (mul_le_mul hM (hcap k) (tsaiGapCompressionKernel_nonneg i k z) (hy.trans hM))
  have h := (hb.mul_left M).of_norm_bounded hBound
  rw [tsaiGapCompression, norm_mul, Real.norm_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
  exact mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum hBound (hb.mul_left M))) (by norm_num)

/-- Once the limiting path has a positive bound for each gap over compact
times, dominated convergence yields the actual infinite gap equation and
continuity. `σ` allows either the preceding or the current environment
from the same array, as in the two cases of Proposition 5.6. -/
theorem tsaiGapArrayLimit_of_forced_equations
    {β ρ : ℝ} (hρ : 0 < ρ) {W : ℤ → Time → ℝ} (hW : ∀ i, Continuous (W i))
    {Q : ℕ → ℤ → Time → ℝ} (hQc : ∀ n i, Continuous (Q n i))
    (hQp : ∀ n i t, 0 < Q n i t) (hanti : ∀ i t, Antitone (fun n => Q n i t))
    {x : ℕ → ℤ → ℝ} {x₀ : ℤ → ℝ} (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (x₀ i)))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hQe : ∀ᶠ n in atTop, ∀ i, TsaiForcedGapEquation β (x n i) (W i) (Q n i)
      (fun y t => tsaiGapCompression i y (fun j => Q (σ n) j t)))
    (hLocal : ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit Q i t)
    (hDensity : UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit Q i t)) :
    let L := tsaiGapArrayLimit Q
    (∀ i, Continuous (L i)) ∧ (∀ i t, 0 < L i t) ∧
    (∀ i t, Summable (fun k => tsaiGapCompressionTerm i k (L i t) (fun j => L j t))) ∧
    (∀ i a b, IntervalIntegrable (fun r : ℝ => (L i r.toNNReal)⁻¹ -
      tsaiGapCompression i (L i r.toNNReal) (fun j => L j r.toNNReal)) volume a b) ∧
    ∀ i, TsaiForcedGapEquation β (x₀ i) (W i) (L i)
      (fun y t => tsaiGapCompression i y (fun j => L j t)) := by
  let L := tsaiGapArrayLimit Q
  have hLim (i : ℤ) (t : Time) : Tendsto (fun n => Q n i t) atTop (𝓝 (L i t)) :=
    tendsto_tsaiGapArrayLimit hQp hanti i t
  have hLp (i : ℤ) (t : Time) : 0 < L i t := by
    obtain ⟨ε, hε, he⟩ := hLocal i t
    exact hε.trans_le (he t le_rfl)
  have hCompare (n : ℕ) (i : ℤ) (t : Time) : L i t ≤ Q n i t :=
    ciInf_le (bddBelow_gapArray hQp i t) n
  have hM (i : ℤ) (T : Time) := tsaiGapArrayLimit_kernelMajorant hρ hQc hQp hLocal hDensity i T
  have hLSum (i : ℤ) (t : Time) : Summable (fun k => tsaiGapCompressionTerm i k (L i t) (fun j => L j t)) := by
    obtain ⟨b, hb, he⟩ := hM i t
    apply summable_tsaiGapCompressionTerm (fun j => (hLp j t).le) (hLp i t).le
    apply hb.of_norm_bounded
    intro k
    rw [Real.norm_of_nonneg (tsaiGapCompressionKernel_nonneg _ _ _)]
    exact he t le_rfl k
  let F (i : ℤ) (n : ℕ) (t : Time) := (Q n i t)⁻¹ -
    tsaiGapCompression i (Q n i t) (fun j => Q (σ n) j t)
  let D (i : ℤ) (t : Time) := (L i t)⁻¹ - tsaiGapCompression i (L i t) (fun j => L j t)
  have hKernel (i : ℤ) (n : ℕ) (t : Time) (k : ℤ) :
      tsaiGapCompressionKernel i k (fun j => Q (σ n) j t) ≤ tsaiGapCompressionKernel i k (fun j => L j t) :=
    tsaiGapCompressionKernel_antitone (fun j => hLp j t) (fun j => hCompare _ j t) i k
  have hPoint (i : ℤ) (t : Time) : Tendsto (fun n => F i n t) atTop (𝓝 (D i t)) := by
    apply ((hLim i t).inv₀ (hLp i t).ne').sub
    obtain ⟨b, hb, he⟩ := hM i t
    have hTerm (k : ℤ) := tendsto_tsaiGapCompressionTerm (hLim i t) (hLp i t).le
      (fun j => (hLim j t).comp hσ) (fun j => hLp j t) i k
    have hDom : ∀ᶠ n in atTop, ∀ k : ℤ,
        ‖tsaiGapCompressionTerm i k (Q n i t) (fun j => Q (σ n) j t)‖ ≤ Q 0 i t * b k := by
      exact Eventually.of_forall fun n k =>
        (tsaiGapCompressionTerm_le_mul_kernel i k (fun j => (hQp _ j t).le) (hQp n i t).le).trans
          (mul_le_mul (hanti i t (Nat.zero_le n)) ((hKernel i n t k).trans (he t le_rfl k))
            (tsaiGapCompressionKernel_nonneg _ _ _) (hQp 0 i t).le)
    exact (tendsto_tsum_of_dominated_convergence (hb.mul_left _) hTerm hDom).const_mul (1 / 2)
  have hD (i : ℤ) (a b : ℝ) :
      IntervalIntegrable (fun r : ℝ => D i r.toNNReal) volume a b ∧
      Tendsto (fun n => ∫ r in a..b, F i n r.toNNReal) atTop (𝓝 (∫ r in a..b, D i r.toNNReal)) := by
    apply clamped_integrals_tendsto_of_compact_bound _ (hPoint i) _ a b
    · exact Eventually.of_forall fun n =>
        ((hQc n i).inv₀ fun t => (hQp n i t).ne').sub
          ((hDensity.mono fun t j => hCompare (σ n) j t).continuous_tsaiGapCompression
            hρ (fun t j => hQp (σ n) j t) (hQc (σ n)) (fun t => (hQp n i t).le) (hQc n i) i)
    intro T
    obtain ⟨ε, hε, hLower⟩ := hLocal i T
    obtain ⟨b, hb, he⟩ := hM i T
    let A := compactPrefixAbs (Q 0 i) T
    refine ⟨0, ε⁻¹ + (1 / 2) * ∑' k, A * b k, ?_⟩
    intro n _ t ht
    have hUpper : Q n i t ≤ A := (hanti i t (Nat.zero_le n)).trans
      ((le_abs_self _).trans (le_compactPrefixAbs (hQc 0 i) ht))
    have hInv : ‖(Q n i t)⁻¹‖ ≤ ε⁻¹ := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hQp n i t).le)]
      exact inv_anti₀ hε ((hLower t ht).trans (hCompare n i t))
    exact (norm_sub_le _ _).trans (add_le_add hInv
      (tsaiGapCompression_norm_le_of_majorant (fun j => (hQp (σ n) j t).le) (hQp n i t).le
        hUpper i hb (fun k => (hKernel i n t k).trans (he t ht k))))
  have hEq (i : ℤ) : TsaiForcedGapEquation β (x₀ i) (W i) (L i)
      (fun y t => tsaiGapCompression i y (fun j => L j t)) := by
    intro t
    have hRight := ((hx i).add (tendsto_const_nhds (x := W i t))).add
      (((hD i 0 t).2).const_mul β)
    exact tendsto_nhds_unique (hLim i t) (hRight.congr' (hQe.mono fun n hn => (hn i t).symm))
  refine ⟨?_, hLp, hLSum, fun i a b => (hD i a b).1, hEq⟩
  intro i
  have hPrimitive := (intervalIntegral.continuous_primitive (fun a b => (hD i a b).1) 0).comp
    NNReal.continuous_coe
  exact ((continuous_const.add (hW i)).add (hPrimitive.const_mul β)).congr (fun t => (hEq i t).symm)

/-- Deterministic continuous positive solutions of the free and forced
equations in Tsai (2.8). Lower density is checked separately at each stage. -/
structure TsaiGapIterates (β : ℝ) (a : ℤ → ℝ) (W : ℤ → Time → ℝ)
    (Q : ℕ → ℤ → Time → ℝ) : Prop where
  continuous : ∀ n i, Continuous (Q n i)
  positive : ∀ n i t, 0 < Q n i t
  free : ∀ i, TsaiForcedGapEquation β (a i) (W i) (Q 0 i) (fun _ _ => 0)
  step : ∀ n i, TsaiForcedGapEquation β (a i) (W i) (Q (n + 1) i)
    (fun y t => tsaiGapCompression i y (fun j => Q n j t))

private theorem tsai_forcedGap_le_of_environment_le
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b)
    {W X Y : Time → ℝ} (hXc : Continuous X) (hYc : Continuous Y)
    (hXp : ∀ t, 0 < X t) (hYp : ∀ t, 0 < Y t)
    {ρz ρw : ℝ} (hρz : 0 < ρz) (hρw : 0 < ρw)
    {z w : ℤ → Time → ℝ} (hzc : ∀ j, Continuous (z j)) (hwc : ∀ j, Continuous (w j))
    (hzp : ∀ j t, 0 < z j t) (hwp : ∀ j t, 0 < w j t)
    (hzd : UniformGapLowerDensity ρz (fun t j => z j t))
    (hwd : UniformGapLowerDensity ρw (fun t j => w j t))
    (hzw : ∀ j t, z j t ≤ w j t) (i : ℤ)
    (hX : TsaiForcedGapEquation β a W X (fun y t => tsaiGapCompression i y (fun j => z j t)))
    (hY : TsaiForcedGapEquation β b W Y (fun y t => tsaiGapCompression i y (fun j => w j t))) :
    ∀ t, X t ≤ Y t := by
  have hKz (t : Time) := hzd.summable_tsaiGapCompressionKernel hρz (fun t j => hzp j t) hzc i t
  have hKw (t : Time) := hwd.summable_tsaiGapCompressionKernel hρw (fun t j => hwp j t) hwc i t
  exact tsai_forcedGap_same_driver_order hβ hab hXc hYc hXp hYp
    (hzd.continuous_tsaiGapCompression hρz (fun t j => hzp j t) hzc (fun t => (hXp t).le) hXc i)
    (hwd.continuous_tsaiGapCompression hρw (fun t j => hwp j t) hwc (fun t => (hYp t).le) hYc i)
    (fun t => (tsaiGapCompression_monotoneOn (fun j => (hzp j t).le) (hKz t)).mono
      (fun _ hj => hj.le))
    (fun t _ hy => tsaiGapCompression_antitone_environment (fun j => hzp j t)
      (fun j => hzw j t) hy.le (hKz t) (hKw t)) hX hY

/-- Tsai Proposition 3.1(b), allowing different positive lower densities. -/
theorem TsaiGapIterates.le_of_start_le
    {β : ℝ} (hβ : 0 ≤ β) {a b : ℤ → ℝ} (hab : ∀ i, a i ≤ b i)
    {W : ℤ → Time → ℝ} {Q R : ℕ → ℤ → Time → ℝ}
    (hQ : TsaiGapIterates β a W Q) (hR : TsaiGapIterates β b W R)
    {ρQ ρR : ℝ} (hρQ : 0 < ρQ) (hρR : 0 < ρR)
    (hQD : ∀ n, UniformGapLowerDensity ρQ (fun t i => Q n i t))
    (hRD : ∀ n, UniformGapLowerDensity ρR (fun t i => R n i t)) :
    ∀ n i t, Q n i t ≤ R n i t := by
  intro n
  induction n with
  | zero =>
      intro i
      exact tsai_forcedGap_same_driver_order hβ (hab i) (hQ.continuous 0 i) (hR.continuous 0 i)
        (hQ.positive 0 i) (hR.positive 0 i) continuous_const continuous_const
        (fun _ => monotoneOn_const) (fun _ _ _ => le_rfl) (hQ.free i) (hR.free i)
  | succ n ih =>
      intro i
      exact tsai_forcedGap_le_of_environment_le hβ (hab i)
        (hQ.continuous (n + 1) i) (hR.continuous (n + 1) i)
        (hQ.positive (n + 1) i) (hR.positive (n + 1) i) hρQ hρR
        (hQ.continuous n) (hR.continuous n) (hQ.positive n) (hR.positive n) (hQD n) (hRD n) ih i
        (hQ.step n i) (hR.step n i)

/-- The base dominance by the free gap uses only nonnegative compression. -/
private theorem tsai_forcedGap_le_free_with_env
    {β a b : ℝ} (hβ : 0 ≤ β) (hab : a ≤ b)
    {W X Y : Time → ℝ} (hXc : Continuous X) (hYc : Continuous Y)
    (hXp : ∀ t, 0 < X t) (hYp : ∀ t, 0 < Y t)
    {ρ : ℝ} (hρ : 0 < ρ) {z : ℤ → Time → ℝ} (hzc : ∀ j, Continuous (z j))
    (hzp : ∀ j t, 0 < z j t) (hzd : UniformGapLowerDensity ρ (fun t j => z j t)) (i : ℤ)
    (hX : TsaiForcedGapEquation β a W X (fun y t => tsaiGapCompression i y (fun j => z j t)))
    (hY : TsaiForcedGapEquation β b W Y (fun _ _ => 0)) : ∀ t, X t ≤ Y t := by
  intro T
  have hc := hzd.continuous_tsaiGapCompression hρ (fun t j => hzp j t) hzc
    (fun t => (hXp t).le) hXc i
  exact tsai_forcedGap_le_free_on hβ hab (C := fun y t => tsaiGapCompression i y (fun j => z j t))
    hXc.continuousOn hYc.continuousOn
    (fun t _ => hXp t) (fun t _ => hYp t) hc.continuousOn
    (fun t _ => tsaiGapCompression_nonneg (fun j => (hzp j t).le) (hXp t).le i)
    (fun t _ => hX t) (fun t _ => by simpa only [sub_zero] using hY t) T le_rfl

/-- Tsai Proposition 3.1(a), the decreasing order of the iterates. -/
theorem TsaiGapIterates.antitone
    {β : ℝ} (hβ : 0 ≤ β) {a : ℤ → ℝ} {W : ℤ → Time → ℝ} {Q : ℕ → ℤ → Time → ℝ}
    (hQ : TsaiGapIterates β a W Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hQD : ∀ n, UniformGapLowerDensity ρ (fun t i => Q n i t)) :
    ∀ i t, Antitone (fun n => Q n i t) := by
  have hNext (n : ℕ) : ∀ i t, Q (n + 1) i t ≤ Q n i t := by
    induction n with
    | zero =>
        intro i
        exact tsai_forcedGap_le_free_with_env hβ le_rfl (hQ.continuous 1 i) (hQ.continuous 0 i)
          (hQ.positive 1 i) (hQ.positive 0 i) hρ (hQ.continuous 0) (hQ.positive 0) (hQD 0) i
          (hQ.step 0 i) (hQ.free i)
    | succ n ih =>
        intro i
        exact tsai_forcedGap_le_of_environment_le hβ le_rfl
          (hQ.continuous (n + 2) i) (hQ.continuous (n + 1) i)
          (hQ.positive (n + 2) i) (hQ.positive (n + 1) i) hρ hρ
          (hQ.continuous (n + 1)) (hQ.continuous n) (hQ.positive (n + 1)) (hQ.positive n)
          (hQD (n + 1)) (hQD n) ih i (hQ.step (n + 1) i) (hQ.step n i)
  exact fun i t => antitone_nat_of_succ_le (fun n => hNext n i t)

/-- Every positive lower-density solution from smaller initial gaps is
dominated at each step, as in the greatest-solution part of Proposition 2.5. -/
theorem TsaiGapIterates.solution_le
    {β : ℝ} (hβ : 0 ≤ β) {a b : ℤ → ℝ} (hab : ∀ i, a i ≤ b i)
    {W R : ℤ → Time → ℝ} {Q : ℕ → ℤ → Time → ℝ}
    (hQ : TsaiGapIterates β b W Q) {ρQ ρR : ℝ} (hρQ : 0 < ρQ) (hρR : 0 < ρR)
    (hQD : ∀ n, UniformGapLowerDensity ρQ (fun t i => Q n i t))
    (hRc : ∀ i, Continuous (R i)) (hRp : ∀ i t, 0 < R i t)
    (hRD : UniformGapLowerDensity ρR (fun t i => R i t))
    (hR : ∀ i, TsaiForcedGapEquation β (a i) (W i) (R i)
      (fun y t => tsaiGapCompression i y (fun j => R j t))) :
    ∀ i t, R i t ≤ tsaiGapArrayLimit Q i t := by
  suffices h : ∀ n i t, R i t ≤ Q n i t from fun i t => le_ciInf (fun n => h n i t)
  intro n
  induction n with
  | zero =>
      intro i
      exact tsai_forcedGap_le_free_with_env hβ (hab i) (hRc i) (hQ.continuous 0 i)
        (hRp i) (hQ.positive 0 i) hρR hRc hRp hRD i (hR i) (hQ.free i)
  | succ n ih =>
      intro i
      exact tsai_forcedGap_le_of_environment_le hβ (hab i) (hRc i) (hQ.continuous (n + 1) i)
        (hRp i) (hQ.positive (n + 1) i) hρR hρQ hRc (hQ.continuous n) hRp (hQ.positive n)
        hRD (hQD n) ih i (hR i) (hQ.step n i)

private theorem strictMono_gapPrimitive_of_positive {z : ℤ → ℝ} (hz : ∀ j, 0 < z j) :
    StrictMono (gapPrimitive z) := by
  apply strictMono_int_of_lt_succ
  intro j
  apply sub_pos.mp
  change 0 < realGaps (gapPrimitive z) j
  simpa only [realGaps_gapPrimitive] using hz j

/-- The existing positive gap solution satisfies Tsai's scalar equation
with its own gap environment. This verifies the coefficient conversion
from the adjacent particle drift to `η` in (2.2). -/
theorem LowerDensityGapSolution.ae_tsaiForcedGapEquation
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Q : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ}
    (h : LowerDensityGapSolution P F B Q β ρ x) : ∀ᵐ ω ∂P, ∀ i,
    TsaiForcedGapEquation β (realGaps x i) (fun t => B (i + 1) t ω - B i t ω)
      (fun t => Q i t ω) (fun y t => tsaiGapCompression i y (fun j => Q j t ω)) := by
  filter_upwards [h.2] with ω hω
  intro i t
  have hDrift (r : ℝ) : absoluteAdjacentGapDrift (gapPrimitive (fun j => Q j r.toNNReal ω)) i =
      2 * ((Q i r.toNNReal ω)⁻¹ -
        tsaiGapCompression i (Q i r.toNNReal ω) (fun j => Q j r.toNNReal ω)) := by
    simpa only [realGaps_gapPrimitive] using
      absoluteAdjacentGapDrift_eq_twice_tsaiGapDrift
        (strictMono_gapPrimitive_of_positive (fun j => hω.2.1 j r.toNNReal)) i
  have hEq := (hω.2.2.2.2 i).2.2 t
  simp_rw [hDrift] at hEq
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    div_mul_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] at hEq
  exact hEq

/-- Collect the deterministic dominated passage into a solution on the
original Brownian space, with measurable infimum at every fixed time. -/
theorem lowerDensityGapSolution_of_tsaiGapArrayLimit
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} (hB : BrownianFamily P F B) {β ρ : ℝ} (hρ : 0 < ρ)
    {x : ℤ → ℝ} {a : ℕ → ℤ → ℝ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (realGaps x i)))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {Q : ℕ → Particles Ω} (hAdapt : ∀ n i, Adapted F (Q n i))
    (hData : ∀ᵐ ω ∂P,
      (∀ n i, Continuous (fun t => Q n i t ω)) ∧ (∀ n i t, 0 < Q n i t ω) ∧
      (∀ i t, Antitone (fun n => Q n i t ω)) ∧
      (∀ᶠ n in atTop, ∀ i,
        TsaiForcedGapEquation β (a n i) (fun t => B (i + 1) t ω - B i t ω)
          (fun t => Q n i t ω) (fun y t => tsaiGapCompression i y (fun j => Q (σ n) j t ω))) ∧
      UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) ∧
      ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) :
    LowerDensityGapSolution P F B
      (fun i t ω => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) β ρ x := by
  refine ⟨fun i t => Measurable.iInf (fun n => hAdapt n i t), ?_⟩
  filter_upwards [hData, ae_all_iff.mpr (fun i => (hB.1 i).1.cont),
    ae_all_iff.mpr (fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero)] with ω hω hBc hB0
  obtain ⟨hQc, hQp, hAnti, hQe, hD, hL⟩ := hω
  obtain ⟨hc, hp, hs, hi, hEq⟩ := tsaiGapArrayLimit_of_forced_equations (β := β) hρ
    (W := fun i t => B (i + 1) t ω - B i t ω)
    (fun i => continuous_sub.comp ((hBc (i + 1)).prodMk (hBc i))) hQc hQp hAnti ha hσ hQe hL hD
  let L := tsaiGapArrayLimit (fun n i t => Q n i t ω)
  have hZero (i : ℤ) : L i 0 = realGaps x i := by
    have h := hEq i 0
    simpa only [hB0, sub_self, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero,
      add_zero] using h
  have hmono (t : Time) : StrictMono (gapPrimitive (fun j => L j t)) :=
    strictMono_gapPrimitive_of_positive (fun j => hp j t)
  refine ⟨hc, hp, hZero, hD, fun i => ?_⟩
  have hDrift (r : ℝ) : absoluteAdjacentGapDrift (gapPrimitive (fun j => L j r.toNNReal)) i =
      2 * ((L i r.toNNReal)⁻¹ - tsaiGapCompression i (L i r.toNNReal) (fun j => L j r.toNNReal)) := by
    simpa only [realGaps_gapPrimitive] using absoluteAdjacentGapDrift_eq_twice_tsaiGapDrift (hmono r.toNNReal) i
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hTerm (k : ℤ) : gapCompressionTerm (gapPrimitive (fun j => L j t)) i k =
        tsaiGapCompressionTerm i k (L i t) (fun j => L j t) := by
      simpa only [realGaps_gapPrimitive] using (tsaiGapCompressionTerm_realGaps (hmono t) i k).symm
    change Summable (fun k => gapCompressionTerm (gapPrimitive (fun j => L j t)) i k)
    simp_rw [hTerm]
    exact hs i t
  · intro a b
    change IntervalIntegrable (fun r : ℝ => absoluteAdjacentGapDrift
      (gapPrimitive (fun j => L j r.toNNReal)) i) volume a b
    simp_rw [hDrift]
    exact (hi i a b).const_mul 2
  · intro t
    change L i t = realGaps x i + (B (i + 1) t ω - B i t ω) + β / 2 *
      ∫ r in (0 : ℝ)..(t : ℝ), absoluteAdjacentGapDrift (gapPrimitive (fun j => L j r.toNNReal)) i
    simp_rw [hDrift, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, div_mul_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)]
    exact hEq i t

/-- The infimum of adapted Tsai iterates is an actual greatest gap
solution once the compact lower density and strict positivity bounds
for the limit have been supplied. The original filtration is retained. -/
theorem greatestLowerDensityGapSolution_of_tsaiGapIterates
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} (hB : BrownianFamily P F B) {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ)
    {x : ℤ → ℝ} {Q : ℕ → Particles Ω} (hAdapt : ∀ n i, Adapted F (Q n i))
    (hData : ∀ᵐ ω ∂P,
      TsaiGapIterates β (realGaps x) (fun i t => B (i + 1) t ω - B i t ω) (fun n i t => Q n i t ω) ∧
      UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) ∧
      ∀ i T, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ T, ε ≤ tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) :
    GreatestLowerDensityGapSolution P F B
      (fun i t ω => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t) β x := by
  have hRows (ω : Ω)
      (hQ : ∀ n i t, 0 < Q n i t ω)
      (hD : UniformGapLowerDensity ρ (fun t i => tsaiGapArrayLimit (fun n i t => Q n i t ω) i t)) (n : ℕ) :
      UniformGapLowerDensity ρ (fun t i => Q n i t ω) :=
    hD.mono fun t i => ciInf_le (bddBelow_gapArray hQ i t) n
  constructor
  · let σ (n : ℕ) := n - 1
    have hσ : Tendsto σ atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      dsimp [σ]
      omega
    refine ⟨ρ, hρ, lowerDensityGapSolution_of_tsaiGapArrayLimit (β := β) hB hρ
      (a := fun _ => realGaps x) (fun _ => tendsto_const_nhds) hσ hAdapt ?_⟩
    filter_upwards [hData] with ω hω
    obtain ⟨hQ, hD, hL⟩ := hω
    refine ⟨hQ.continuous, hQ.positive, hQ.antitone hβ hρ (hRows ω hQ.positive hD), ?_, hD, hL⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn i
    simpa only [Nat.sub_add_cancel hn, σ] using hQ.step (n - 1) i
  intro ρR hρR y R hy hR
  filter_upwards [hData, hR.2, hR.ae_tsaiForcedGapEquation] with ω hω hRω hRe
  exact hω.1.solution_le hβ hy hρ hρR (hRows ω hω.1.positive hω.2.1)
    hRω.1 hRω.2.1 hRω.2.2.2.1 hRe

end

end InfiniteDyson

end
