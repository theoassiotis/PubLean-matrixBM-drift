module

public import InfiniteDyson.TsaiBlockAnchors
public import InfiniteDyson.UpperEnvelopeLowerDensity

/-! The exterior compression from Tsai, arXiv:1405.6692v3, equation (2.3).
The scalar argument stays separate from the environment, as required by the
iteration (2.8b). The estimates implement (2.15), (2.16), and (3.1). -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

/-- Gap mass from the nearer endpoint of the distinguished gap to particle `k`.
The distinguished gap indexed by `i` does not enter either interval. -/
def tsaiGapCompressionDistance (i k : ℤ) (z : ℤ → ℝ) : ℝ :=
  if k ≤ i then intervalGapMass z k i else intervalGapMass z (i + 1) k

def tsaiGapCompressionTerm (i k : ℤ) (y : ℝ) (z : ℤ → ℝ) : ℝ :=
  let d := tsaiGapCompressionDistance i k z
  y / (d * (y + d))

/-- The two missing particle labels have distance zero and contribute zero.
For every other label, the denominator is the product of the two endpoint
distances when the distinguished gap is set to `y`. -/
def tsaiGapCompression (i : ℤ) (y : ℝ) (z : ℤ → ℝ) : ℝ :=
  (1 / 2) * ∑' k : ℤ, tsaiGapCompressionTerm i k y z

def tsaiGapCompressionKernel (i k : ℤ) (z : ℤ → ℝ) : ℝ :=
  (tsaiGapCompressionDistance i k z ^ 2)⁻¹

/-- Translating the integer labels commutes with the compression,
as used in the stationary iteration of Tsai Lemma 5.2. -/
theorem tsaiGapCompression_shift (i k : ℤ) (y : ℝ) (z : ℤ → ℝ) :
    tsaiGapCompression i y (fun j => z (j + k)) = tsaiGapCompression (i + k) y z := by
  have hMass (a b : ℤ) : intervalGapMass (fun j => z (j + k)) a b = intervalGapMass z (a + k) (b + k) := by
    unfold intervalGapMass
    rw [← Finset.map_add_right_Ico a b k, Finset.sum_map]
    rfl
  have hDist (j : ℤ) : tsaiGapCompressionDistance i j (fun h => z (h + k)) =
      tsaiGapCompressionDistance (i + k) (j + k) z := by
    by_cases hj : j ≤ i
    · simp only [tsaiGapCompressionDistance, ite_eq_left hj, ite_eq_left (show j + k ≤ i + k by omega)]
      exact hMass j i
    · simp only [tsaiGapCompressionDistance, ite_eq_right hj,
        ite_eq_right (show ¬j + k ≤ i + k by omega), show i + k + 1 = i + 1 + k by omega]
      exact hMass (i + 1) j
  unfold tsaiGapCompression
  congr 1
  calc
    _ = ∑' j : ℤ, tsaiGapCompressionTerm (i + k) (j + k) y z :=
      tsum_congr (fun j => by simp only [tsaiGapCompressionTerm, hDist j])
    _ = _ := (Equiv.addRight k).tsum_eq (fun j => tsaiGapCompressionTerm (i + k) j y z)

@[simp] theorem tsaiGapCompressionDistance_self (i : ℤ) (z : ℤ → ℝ) :
    tsaiGapCompressionDistance i i z = 0 := by
  simp [tsaiGapCompressionDistance, intervalGapMass]

@[simp] theorem tsaiGapCompressionDistance_succ (i : ℤ) (z : ℤ → ℝ) :
    tsaiGapCompressionDistance i (i + 1) z = 0 := by
  simp [tsaiGapCompressionDistance, intervalGapMass, show ¬i + 1 ≤ i by omega]

theorem tsaiGapCompressionDistance_nonneg {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j) (i k : ℤ) :
    0 ≤ tsaiGapCompressionDistance i k z := by
  unfold tsaiGapCompressionDistance intervalGapMass
  split <;> exact Finset.sum_nonneg fun j _ => hz j

theorem tsaiGapCompressionDistance_mono {z w : ℤ → ℝ} (h : ∀ j, z j ≤ w j) (i k : ℤ) :
    tsaiGapCompressionDistance i k z ≤ tsaiGapCompressionDistance i k w := by
  unfold tsaiGapCompressionDistance intervalGapMass
  split <;> exact Finset.sum_le_sum fun j _ => h j

theorem tsaiGapCompressionDistance_pos {z : ℤ → ℝ} (hz : ∀ j, 0 < z j) {i k : ℤ}
    (hki : k ≠ i) (hks : k ≠ i + 1) : 0 < tsaiGapCompressionDistance i k z := by
  have hmass {l u : ℤ} (hlu : l < u) : 0 < intervalGapMass z l u :=
    (hz l).trans_le (Finset.single_le_sum (fun j _ => (hz j).le)
      (Finset.mem_Ico.mpr ⟨le_rfl, hlu⟩))
  unfold tsaiGapCompressionDistance
  split <;> apply hmass <;> omega

theorem tsaiGapCompressionKernel_nonneg (i k : ℤ) (z : ℤ → ℝ) :
    0 ≤ tsaiGapCompressionKernel i k z := by
  unfold tsaiGapCompressionKernel
  positivity

theorem tsaiGapCompressionKernel_antitone {z w : ℤ → ℝ} (hz : ∀ j, 0 < z j)
    (hzw : ∀ j, z j ≤ w j) (i k : ℤ) :
    tsaiGapCompressionKernel i k w ≤ tsaiGapCompressionKernel i k z := by
  by_cases hki : k = i
  · subst k; simp [tsaiGapCompressionKernel]
  by_cases hks : k = i + 1
  · subst k; simp [tsaiGapCompressionKernel]
  have hp := tsaiGapCompressionDistance_pos hz hki hks
  exact inv_anti₀ (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le (tsaiGapCompressionDistance_mono hzw i k) 2)

@[simp] theorem tsaiGapCompression_zero (i : ℤ) (z : ℤ → ℝ) :
    tsaiGapCompression i 0 z = 0 := by
  simp [tsaiGapCompression, tsaiGapCompressionTerm]

theorem tsaiGapCompressionTerm_nonneg {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    {y : ℝ} (hy : 0 ≤ y) (i k : ℤ) : 0 ≤ tsaiGapCompressionTerm i k y z := by
  unfold tsaiGapCompressionTerm
  have hd := tsaiGapCompressionDistance_nonneg hz i k
  positivity

theorem tsaiGapCompression_nonneg {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    {y : ℝ} (hy : 0 ≤ y) (i : ℤ) : 0 ≤ tsaiGapCompression i y z := by
  unfold tsaiGapCompression
  exact mul_nonneg (by norm_num) (tsum_nonneg fun k => tsaiGapCompressionTerm_nonneg hz hy i k)

/-- The summand increment in (3.2) has the sign of the increment in `y`. -/
private theorem tsaiGapCompressionTerm_sub (i k : ℤ) (z : ℤ → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 < tsaiGapCompressionDistance i k z) :
    tsaiGapCompressionTerm i k u z - tsaiGapCompressionTerm i k v z =
      (u - v) / ((u + tsaiGapCompressionDistance i k z) * (v + tsaiGapCompressionDistance i k z)) := by
  let d := tsaiGapCompressionDistance i k z
  change u / (d * (u + d)) - v / (d * (v + d)) = (u - v) / ((u + d) * (v + d))
  have hdu : 0 < u + d := add_pos_of_nonneg_of_pos hu hd
  have hdv : 0 < v + d := add_pos_of_nonneg_of_pos hv hd
  field_simp [show d ≠ 0 from hd.ne', hdu.ne', hdv.ne']
  ring

private theorem tsaiGapCompressionTerm_abs_sub_le
    (i k : ℤ) {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |tsaiGapCompressionTerm i k u z - tsaiGapCompressionTerm i k v z| ≤
      |u - v| * tsaiGapCompressionKernel i k z := by
  let d := tsaiGapCompressionDistance i k z
  have hd : 0 ≤ d := tsaiGapCompressionDistance_nonneg hz i k
  rcases hd.eq_or_lt with hd0 | hdpos
  · have heq : tsaiGapCompressionDistance i k z = 0 := hd0.symm
    simp [tsaiGapCompressionTerm, tsaiGapCompressionKernel, heq]
  rw [tsaiGapCompressionTerm_sub i k z hu hv hdpos, abs_div]
  have hpos : 0 < (u + d) * (v + d) := mul_pos (by linarith) (by linarith)
  change |u - v| / |(u + d) * (v + d)| ≤ |u - v| * (d ^ 2)⁻¹
  rw [abs_of_pos hpos, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hdpos)
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) hd (by linarith)

/-- The compression summand is bounded by the scalar gap times the
corresponding inverse-square kernel. -/
theorem tsaiGapCompressionTerm_le_mul_kernel (i k : ℤ) {z : ℤ → ℝ}
    (hz : ∀ j, 0 ≤ z j) {y : ℝ} (hy : 0 ≤ y) :
    ‖tsaiGapCompressionTerm i k y z‖ ≤ y * tsaiGapCompressionKernel i k z := by
  rw [Real.norm_eq_abs]
  simpa only [tsaiGapCompressionTerm, zero_div, sub_zero, abs_of_nonneg hy] using
    (tsaiGapCompressionTerm_abs_sub_le i k hz hy (show 0 ≤ (0 : ℝ) by norm_num))

theorem summable_tsaiGapCompressionTerm {i : ℤ} {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    {y : ℝ} (hy : 0 ≤ y) (hK : Summable (fun k => tsaiGapCompressionKernel i k z)) :
    Summable (fun k => tsaiGapCompressionTerm i k y z) :=
  (hK.mul_left y).of_norm_bounded (fun k => tsaiGapCompressionTerm_le_mul_kernel i k hz hy)

/-- The force increases in the distinguished positive gap, as in (2.15). -/
theorem tsaiGapCompression_monotoneOn {i : ℤ} {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (hK : Summable (fun k => tsaiGapCompressionKernel i k z)) :
    MonotoneOn (fun y => tsaiGapCompression i y z) (Ici 0) := by
  intro u hu v hv huv
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (summable_tsaiGapCompressionTerm hz hu hK).tsum_le_tsum _
    (summable_tsaiGapCompressionTerm hz hv hK)
  intro k
  rcases (tsaiGapCompressionDistance_nonneg hz i k).eq_or_lt with hzero | hpos
  · simp [tsaiGapCompressionTerm, ← hzero]
  have hdiff := tsaiGapCompressionTerm_sub i k z hu hv hpos
  apply sub_nonpos.mp
  rw [hdiff]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv)
    (mul_nonneg (add_nonneg hu hpos.le) (add_nonneg hv hpos.le))

/-- Increasing all surrounding gaps reduces the compression, as in (2.16). -/
theorem tsaiGapCompression_antitone_environment {i : ℤ} {z w : ℤ → ℝ}
    (hz : ∀ j, 0 < z j) (hzw : ∀ j, z j ≤ w j) {y : ℝ} (hy : 0 ≤ y)
    (hKz : Summable (fun k => tsaiGapCompressionKernel i k z))
    (hKw : Summable (fun k => tsaiGapCompressionKernel i k w)) :
    tsaiGapCompression i y w ≤ tsaiGapCompression i y z := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (summable_tsaiGapCompressionTerm (fun j => (hz j).le.trans (hzw j)) hy hKw).tsum_le_tsum _
    (summable_tsaiGapCompressionTerm (fun j => (hz j).le) hy hKz)
  intro k
  by_cases hki : k = i
  · subst k; simp [tsaiGapCompressionTerm]
  by_cases hks : k = i + 1
  · subst k; simp [tsaiGapCompressionTerm]
  have hd := tsaiGapCompressionDistance_pos hz hki hks
  have hle := tsaiGapCompressionDistance_mono hzw i k
  unfold tsaiGapCompressionTerm
  apply div_le_div_of_nonneg_left hy (mul_pos hd (add_pos_of_nonneg_of_pos hy hd))
  exact mul_le_mul hle (add_le_add_right hle _) (add_nonneg hy hd.le) (hd.le.trans hle)

/-- A precise Lipschitz constant for the force on the nonnegative half-line. -/
theorem abs_tsaiGapCompression_sub_le {i : ℤ} {z : ℤ → ℝ} (hz : ∀ j, 0 ≤ z j)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hK : Summable (fun k => tsaiGapCompressionKernel i k z)) :
    |tsaiGapCompression i u z - tsaiGapCompression i v z| ≤
      |u - v| * ((1 / 2) * ∑' k : ℤ, tsaiGapCompressionKernel i k z) := by
  have hU := summable_tsaiGapCompressionTerm hz hu hK
  have hV := summable_tsaiGapCompressionTerm hz hv hK
  rw [tsaiGapCompression, tsaiGapCompression, ← mul_sub, abs_mul, ← hU.tsum_sub hV]
  rw [abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑' k : ℤ, |tsaiGapCompressionTerm i k u z - tsaiGapCompressionTerm i k v z| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hU.sub hV).norm
    _ ≤ ∑' k : ℤ, |u - v| * tsaiGapCompressionKernel i k z :=
      (hU.sub hV).abs.tsum_le_tsum
        (fun k => tsaiGapCompressionTerm_abs_sub_le i k hz hu hv) (hK.mul_left _)
    _ = _ := tsum_mul_left

/-- The scalar-environment convention gives the existing particle
compression when the distinguished gap is read from that environment. -/
theorem tsaiGapCompressionTerm_realGaps {x : ℤ → ℝ} (hx : StrictMono x) (i k : ℤ) :
    tsaiGapCompressionTerm i k (realGaps x i) (realGaps x) = gapCompressionTerm x i k := by
  by_cases hk : k ≤ i
  · have hk₁ : k ≤ i + 1 := by omega
    have hdist : realGaps x i + (x i - x k) = x (i + 1) - x k := by
      simp only [realGaps]
      ring
    simp only [tsaiGapCompressionTerm, tsaiGapCompressionDistance, ite_eq_left hk, intervalGapMass,
      sum_realGaps_Ico x hk, hdist, gapCompressionTerm,
      abs_of_nonneg (sub_nonneg.mpr (hx.monotone hk)),
      abs_of_nonneg (sub_nonneg.mpr (hx.monotone hk₁))]
    rw [mul_comm]
  · have hk₁ : i + 1 ≤ k := by omega
    have hk₀ : i ≤ k := by omega
    have hdist : realGaps x i + (x k - x (i + 1)) = x k - x i := by
      simp only [realGaps]
      ring
    simp only [tsaiGapCompressionTerm, tsaiGapCompressionDistance, ite_eq_right hk, intervalGapMass,
      sum_realGaps_Ico x hk₁, hdist, gapCompressionTerm,
      abs_sub_comm (x (i + 1)) (x k), abs_sub_comm (x i) (x k),
      abs_of_nonneg (sub_nonneg.mpr (hx.monotone hk₁)),
      abs_of_nonneg (sub_nonneg.mpr (hx.monotone hk₀))]

/-- Equation (2.2) has exactly half the particle adjacent drift. -/
theorem absoluteAdjacentGapDrift_eq_twice_tsaiGapDrift {x : ℤ → ℝ}
    (hx : StrictMono x) (i : ℤ) :
    absoluteAdjacentGapDrift x i =
      2 * ((realGaps x i)⁻¹ - tsaiGapCompression i (realGaps x i) (realGaps x)) := by
  simp only [absoluteAdjacentGapDrift, tsaiGapCompression, tsaiGapCompressionTerm_realGaps hx]
  rw [div_eq_mul_inv]
  ring

/-- Evaluation of the compression is measurable on any given environment
for which the distinguished scalar and all surrounding gaps are measurable. -/
theorem measurable_tsaiGapCompression {Ω : Type*} [MeasurableSpace Ω]
    {y : Ω → ℝ} {z : Ω → ℤ → ℝ} (hy : Measurable y)
    (hz : ∀ j, Measurable (fun ω => z ω j)) (i : ℤ) :
    Measurable (fun ω => tsaiGapCompression i (y ω) (z ω)) := by
  apply measurable_const.mul (Measurable.tsum _)
  intro k
  have hd : Measurable (fun ω => tsaiGapCompressionDistance i k (z ω)) := by
    by_cases hk : k ≤ i
    · simpa only [tsaiGapCompressionDistance, ite_eq_left hk, intervalGapMass] using
        (Finset.measurable_sum (Finset.Ico k i) (fun j _ => hz j))
    · simpa only [tsaiGapCompressionDistance, ite_eq_right hk, intervalGapMass] using
        (Finset.measurable_sum (Finset.Ico (i + 1) k) (fun j _ => hz j))
  exact hy.div (hd.mul (hy.add hd))

private theorem continuous_tsaiGapCompressionDistance {z : Time → ℤ → ℝ}
    (hc : ∀ j, Continuous (fun t => z t j)) (i k : ℤ) :
    Continuous (fun t => tsaiGapCompressionDistance i k (z t)) := by
  by_cases hk : k ≤ i
  · simpa only [tsaiGapCompressionDistance, ite_eq_left hk, intervalGapMass] using
      (continuous_finsetSum (Finset.Ico k i) (fun j _ => hc j))
  · simpa only [tsaiGapCompressionDistance, ite_eq_right hk, intervalGapMass] using
      (continuous_finsetSum (Finset.Ico (i + 1) k) (fun j _ => hc j))

private theorem continuous_gapPrimitive_of_continuous_gaps {z : Time → ℤ → ℝ}
    (hc : ∀ j, Continuous (fun t => z t j)) (i : ℤ) :
    Continuous (fun t => gapPrimitive (z t) i) := by
  by_cases hi : 0 ≤ i
  · simpa only [gapPrimitive_of_nonneg _ hi] using
      (continuous_finsetSum (Finset.Ico 0 i) (fun j _ => hc j))
  · have hi' : i ≤ 0 := le_of_not_ge hi
    simp only [gapPrimitive_of_nonpos _ hi']
    exact continuous_neg.comp (continuous_finsetSum (Finset.Ico i 0) (fun j _ => hc j))

private theorem continuous_tsaiGapCompressionKernel {z : Time → ℤ → ℝ}
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j)) (i k : ℤ) :
    Continuous (fun t => tsaiGapCompressionKernel i k (z t)) := by
  by_cases hki : k = i
  · subst k
    simpa [tsaiGapCompressionKernel] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  by_cases hks : k = i + 1
  · subst k
    simpa [tsaiGapCompressionKernel] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  exact ((continuous_tsaiGapCompressionDistance hc i k).pow 2).inv₀
    (fun t => pow_ne_zero _ (tsaiGapCompressionDistance_pos (hz t) hki hks).ne')

/-- Positive lower density controls the inverse-square tail once the two
reference particles are bounded. Only finitely many terms then need their
individual bounds. In particular, the environment need not be continuous. -/
theorem UniformGapLowerDensity.exists_tsaiGapCompressionKernelMajorant_of_bounds
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hLower : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (i : ℤ) (T : Time)
    (hAnchor : ∀ j, ∃ A : ℝ, ∀ t ≤ T, |gapPrimitive (z t) j| ≤ A)
    (hHead : ∀ k, ∃ B : ℝ, ∀ t ≤ T, tsaiGapCompressionKernel i k (z t) ≤ B) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ t ≤ T, ∀ k, tsaiGapCompressionKernel i k (z t) ≤ u k := by
  let x (t : Time) := gapPrimitive (z t)
  have hx (t : Time) : StrictMono (x t) := by
    apply strictMono_int_of_lt_succ
    intro j
    apply sub_pos.mp
    change 0 < realGaps (gapPrimitive (z t)) j
    simpa only [realGaps_gapPrimitive] using hz t j
  obtain ⟨Ai, hi⟩ := hAnchor i
  obtain ⟨As, hs⟩ := hAnchor (i + 1)
  let A := max Ai As
  have hAi (t : Time) (ht : t ≤ T) : |x t i| ≤ A :=
    (hi t ht).trans (le_max_left _ _)
  have hAs (t : Time) (ht : t ≤ T) : |x t (i + 1)| ≤ A :=
    (hs t ht).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hLower T (ρ / 2) (half_pos hρ)
  let c := ρ / 4
  have hcpos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (A / c)
  let K := max N M
  have hFar (k : ℤ) (hk : k ∉ labelBlock K) (t : Time) (ht : t ≤ T) :
      tsaiGapCompressionKernel i k (z t) ≤ (c ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2) := by
    have hLarge := abs_label_gt_of_not_mem hk
    have hkabs : 0 < |(k : ℝ)| := (Nat.cast_nonneg K).trans_lt hLarge
    have hknat : (k.natAbs : ℝ) = |(k : ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun j : ℤ => (j : ℝ)) (Int.natCast_natAbs k)
    have hmK : (M : ℝ) ≤ K := Nat.cast_le.mpr (le_max_right _ _)
    have hmk : (M : ℝ) ≤ (k.natAbs : ℝ) := hknat ▸ hmK.trans hLarge.le
    have hk0 : k ≠ 0 := by
      intro heq
      simp [heq] at hkabs
    have havg : gapAverage (z t) 1 k = |x t k| / |(k : ℝ)| := by
      simpa only [x, realGaps_gapPrimitive, gapPrimitive_zero, sub_zero] using
        (gapAverage_realGaps_one (x := gapPrimitive (z t))
          (fun j => by simpa only [realGaps_gapPrimitive] using hz t j) k)
    have hMass := hM k (by exact_mod_cast hmk) hk0 t ht
    rw [havg, show ρ - ρ / 2 = ρ / 2 by ring] at hMass
    have hX : (ρ / 2) * |(k : ℝ)| ≤ |x t k| := (le_div_iff₀ hkabs).mp hMass
    have hNK : (N : ℝ) ≤ K := Nat.cast_le.mpr (le_max_left _ _)
    have hA : A ≤ c * |(k : ℝ)| := by
      simpa only [mul_comm] using (div_le_iff₀ hcpos).mp (hN.trans (hNK.trans hLarge.le))
    have hSubtract : |x t k| - A ≤ tsaiGapCompressionDistance i k (z t) := by
      by_cases hki : k ≤ i
      · rw [tsaiGapCompressionDistance, ite_eq_left hki, intervalGapMass_eq_primitive_sub _ hki]
        have hdiff := abs_sub_abs_le_abs_sub (x t k) (x t i)
        rw [abs_of_nonpos (sub_nonpos.mpr ((hx t).monotone hki)), neg_sub] at hdiff
        exact (sub_le_sub_left (hAi t ht) _).trans hdiff
      · have hks : i + 1 ≤ k := by omega
        rw [tsaiGapCompressionDistance, ite_eq_right hki, intervalGapMass_eq_primitive_sub _ hks]
        have hdiff := abs_sub_abs_le_abs_sub (x t k) (x t (i + 1))
        rw [abs_of_nonneg (sub_nonneg.mpr ((hx t).monotone hks))] at hdiff
        exact (sub_le_sub_left (hAs t ht) _).trans hdiff
    have hdist : c * |(k : ℝ)| ≤ tsaiGapCompressionDistance i k (z t) := by
      dsimp only [c] at hA ⊢
      linarith only [hX, hA, hSubtract]
    have hprod := mul_pos hcpos hkabs
    have hsq := pow_le_pow_left₀ hprod.le hdist 2
    calc
      _ ≤ ((c * |(k : ℝ)|) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hprod) hsq
      _ = _ := by rw [mul_pow, mul_inv_rev, sq_abs, one_div, mul_comm]
  choose B hB using hHead
  let u (k : ℤ) := if k ∈ labelBlock K then B k else (c ^ 2)⁻¹ * (1 / (k : ℝ) ^ 2)
  have hCof : ∀ᶠ k : ℤ in cofinite, k ∉ labelBlock K := by
    apply eventually_cofinite.mpr
    convert (labelBlock K).finite_toSet using 1
    ext k
    simp
  have hSeries := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left ((c ^ 2)⁻¹)
  refine ⟨u, hSeries.congr_cofinite (hCof.mono fun k hk => (ite_eq_right hk).symm), ?_⟩
  intro t ht k
  by_cases hk : k ∈ labelBlock K
  · simpa only [u, ite_eq_left hk] using hB k t ht
  · simpa only [u, ite_eq_right hk] using hFar k hk t ht

/-- Positive lower density gives a common summable inverse-square majorant
on every compact time interval of a continuous positive gap environment. -/
theorem UniformGapLowerDensity.exists_tsaiGapCompressionKernelMajorant
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hLower : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j))
    (i : ℤ) (T : Time) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ t ≤ T, ∀ k, tsaiGapCompressionKernel i k (z t) ≤ u k := by
  apply hLower.exists_tsaiGapCompressionKernelMajorant_of_bounds hρ hz i T
  · intro j
    exact ⟨compactPrefixAbs (fun t => gapPrimitive (z t) j) T,
      fun _ ht => le_compactPrefixAbs (continuous_gapPrimitive_of_continuous_gaps hc j) ht⟩
  · intro k
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (K := Icc 0 T) (continuous_tsaiGapCompressionKernel hz hc i k).continuousOn
    exact ⟨B, fun t ht => hB ⟨t, ⟨zero_le, ht⟩, rfl⟩⟩

theorem UniformGapLowerDensity.summable_tsaiGapCompressionKernel
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hLower : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j))
    (i : ℤ) (t : Time) : Summable (fun k => tsaiGapCompressionKernel i k (z t)) := by
  obtain ⟨u, hu, h⟩ := hLower.exists_tsaiGapCompressionKernelMajorant hρ hz hc i t
  apply hu.of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (by unfold tsaiGapCompressionKernel; positivity)]
  exact h t le_rfl k

/-- Tsai's Lipschitz estimate (3.1), uniform in time on a compact interval
and in the whole nonnegative distinguished gap variable. -/
theorem UniformGapLowerDensity.exists_tsaiGapCompressionLipschitzOn
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hLower : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j))
    (i : ℤ) (T : Time) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |tsaiGapCompression i u (z t) - tsaiGapCompression i v (z t)| ≤ L * |u - v| := by
  obtain ⟨b, hb, hbound⟩ := hLower.exists_tsaiGapCompressionKernelMajorant hρ hz hc i T
  refine ⟨(1 / 2) * ∑' k, b k, mul_nonneg (by norm_num) (tsum_nonneg fun k => ?_), ?_⟩
  · have hnonneg : 0 ≤ tsaiGapCompressionKernel i k (z 0) := by
      unfold tsaiGapCompressionKernel
      positivity
    exact hnonneg.trans (hbound 0 zero_le k)
  intro t ht u v hu hv
  have hK := hLower.summable_tsaiGapCompressionKernel hρ hz hc i t
  have hsum := hK.tsum_le_tsum (hbound t ht) hb
  calc
    _ ≤ |u - v| * ((1 / 2) * ∑' k, tsaiGapCompressionKernel i k (z t)) :=
      abs_tsaiGapCompression_sub_le (fun j => (hz t j).le) hu hv hK
    _ ≤ |u - v| * ((1 / 2) * ∑' k, b k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) (abs_nonneg _)
    _ = _ := mul_comm _ _

private theorem continuous_tsaiGapCompressionTerm {z : Time → ℤ → ℝ}
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j))
    {y : Time → ℝ} (hy : ∀ t, 0 ≤ y t) (hyc : Continuous y) (i k : ℤ) :
    Continuous (fun t => tsaiGapCompressionTerm i k (y t) (z t)) := by
  by_cases hki : k = i
  · subst k
    simpa [tsaiGapCompressionTerm] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  by_cases hks : k = i + 1
  · subst k
    simpa [tsaiGapCompressionTerm] using (continuous_const : Continuous (fun _ : Time => (0 : ℝ)))
  have hd := continuous_tsaiGapCompressionDistance hc i k
  exact hyc.div (hd.mul (hyc.add hd)) (fun t => by
    have hpos := tsaiGapCompressionDistance_pos (hz t) hki hks
    exact mul_ne_zero hpos.ne' (add_pos_of_nonneg_of_pos (hy t) hpos).ne')

/-- A continuous nonnegative distinguished-gap path in a positive,
lower-density environment has continuous compression. -/
theorem UniformGapLowerDensity.continuous_tsaiGapCompression
    {ρ : ℝ} {z : Time → ℤ → ℝ} (hLower : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j))
    {y : Time → ℝ} (hy : ∀ t, 0 ≤ y t) (hyc : Continuous y) (i : ℤ) :
    Continuous (fun t => tsaiGapCompression i (y t) (z t)) := by
  have hcompact (T : Time) : ContinuousOn (fun t => tsaiGapCompression i (y t) (z t)) (Icc 0 T) := by
    obtain ⟨b, hb, hbound⟩ := hLower.exists_tsaiGapCompressionKernelMajorant hρ hz hc i T
    let A := compactPrefixAbs y T
    have hA (t : Time) (ht : t ≤ T) : y t ≤ A := (le_abs_self _).trans (le_compactPrefixAbs hyc ht)
    have hA0 : 0 ≤ A := (hy 0).trans (hA 0 zero_le)
    have hmaj (k : ℤ) (t : Time) (ht : t ∈ Icc 0 T) :
        ‖tsaiGapCompressionTerm i k (y t) (z t)‖ ≤ A * b k := by
      calc
        _ ≤ y t * tsaiGapCompressionKernel i k (z t) :=
          tsaiGapCompressionTerm_le_mul_kernel i k (fun j => (hz t j).le) (hy t)
        _ ≤ A * b k := mul_le_mul (hA t ht.2) (hbound t ht.2 k)
          (by unfold tsaiGapCompressionKernel; positivity) hA0
    have hsum := tendstoUniformlyOn_tsum_of_cofinite_eventually (hb.mul_left A)
      (Eventually.of_forall hmaj)
    have hs := hsum.continuousOn (Eventually.of_forall (fun s =>
      (continuous_finsetSum s (fun k _ => continuous_tsaiGapCompressionTerm hz hc hy hyc i k)).continuousOn)).frequently
    exact continuousOn_const.mul hs
  apply continuous_iff_continuousAt.mpr
  intro t
  have hneigh : Icc (0 : Time) (t + 1) ∈ 𝓝 t :=
    mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one))
      (fun s hs => ⟨zero_le, hs.le⟩)
  exact ((hcompact (t + 1)) t (mem_of_mem_nhds hneigh)).continuousAt hneigh

end

end InfiniteDyson

end
