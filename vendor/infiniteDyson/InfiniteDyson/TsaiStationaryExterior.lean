module

public import InfiniteDyson.TsaiPaddedGapStep
public import InfiniteDyson.SummedGapDisplacement
public import InfiniteDyson.TsaiBrownianShift
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Normalized exterior compression vanishes at a fixed endpoint of
the stationary iteration, as in Tsai, arXiv:1405.6692v3, (5.5)–(5.10). -/

@[expose] public section

open Set Filter MeasureTheory LaguerreGeneral.Internal
open scoped BigOperators NNReal ENNReal Topology

namespace InfiniteDyson

noncomputable section

/-- The contribution of one exterior particle at distance `d` from
the endpoint of an interval of total gap mass `v`. -/
def tsaiExteriorTerm (d v : ℝ) : ℝ := v / (d * (d + v))

theorem tsaiExteriorTerm_nonneg {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) :
    0 ≤ tsaiExteriorTerm d v := div_nonneg hv (mul_nonneg hd (add_nonneg hd hv))

theorem tsaiExteriorTerm_le_inv {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) :
    tsaiExteriorTerm d v ≤ d⁻¹ := by
  rcases hd.eq_or_lt with h0 | h
  · simp [← h0,tsaiExteriorTerm]
  have hp : 0 < d*(d+v) := mul_pos h (add_pos_of_pos_of_nonneg h hv)
  rw [tsaiExteriorTerm, div_le_iff₀ hp]
  calc
    v ≤ d+v := le_add_of_nonneg_left hd
    _ = d⁻¹ * (d*(d+v)) := by rw [← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

theorem tsaiExteriorTerm_le_mul_inv_sq {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) :
    tsaiExteriorTerm d v ≤ v * (d^2)⁻¹ := by
  rcases hd.eq_or_lt with h0 | h
  · simp [← h0,tsaiExteriorTerm]
  have hsq : d^2 ≤ d*(d+v) := by nlinarith [mul_nonneg hd hv]
  simpa only [tsaiExteriorTerm, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos h) hsq) hv

/-- Sum over both directions from a fixed integer endpoint. In a given
interval only one side contributes, so this all-sided sum is an upper bound. -/
def tsaiAnchorExterior (x : ℤ → ℝ) (i : ℤ) (v : ℝ) : ℝ :=
  (1/2) * ∑' j, tsaiExteriorTerm |x j - x i| v

theorem summedGapLower_le_tsaiAnchorExterior
    {x : ℤ → ℝ} (hx : StrictMono x) {r s : ℤ} (hrs : r < s)
    (J : Finset ℤ)
    (hr : Summable (fun j => tsaiExteriorTerm |x j - x r| (x s-x r)))
    (hs : Summable (fun j => tsaiExteriorTerm |x j - x s| (x s-x r))) :
    summedGapLower J x r s ≤ tsaiAnchorExterior x r (x s-x r) + tsaiAnchorExterior x s (x s-x r) := by
  let v := x s - x r
  have hv : 0 ≤ v := sub_nonneg.mpr ((hx.monotone) hrs.le)
  have hbound (j : ℤ) (hj : j ∈ J \ Finset.Icc r s) :
      v / (|x s-x j| * |x r-x j|) ≤
        tsaiExteriorTerm |x j-x r| v + tsaiExteriorTerm |x j-x s| v := by
    have hjs := (Finset.mem_sdiff.mp hj).2
    simp only [Finset.mem_Icc, not_and_or, not_le] at hjs
    rcases hjs with hjr | hsj
    · have hleft : v / (|x s-x j| * |x r-x j|) = tsaiExteriorTerm |x j-x r| v := by
        rw [tsaiExteriorTerm, abs_of_neg (sub_neg.mpr (hx hjr)), neg_sub,
          abs_of_pos (sub_pos.mpr (hx (hjr.trans hrs))), abs_of_pos (sub_pos.mpr (hx hjr))]
        unfold v
        ring_nf
      rw [hleft]
      exact le_add_of_nonneg_right (tsaiExteriorTerm_nonneg (abs_nonneg _) hv)
    · have hright : v / (|x s-x j| * |x r-x j|) = tsaiExteriorTerm |x j-x s| v := by
        rw [tsaiExteriorTerm, abs_of_pos (sub_pos.mpr (hx hsj)),
          abs_of_neg (sub_neg.mpr (hx hsj)), neg_sub,
          abs_of_neg (sub_neg.mpr (hx (hrs.trans hsj))), neg_sub]
        unfold v
        ring_nf
      rw [hright]
      exact le_add_of_nonneg_left (tsaiExteriorTerm_nonneg (abs_nonneg _) hv)
  unfold tsaiAnchorExterior summedGapLower
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ j ∈ J \ Finset.Icc r s,
        (tsaiExteriorTerm |x j-x r| v + tsaiExteriorTerm |x j-x s| v) := Finset.sum_le_sum hbound
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (hr.sum_le_tsum _ fun j _ => tsaiExteriorTerm_nonneg (abs_nonneg _) hv)
        (hs.sum_le_tsum _ fun j _ => tsaiExteriorTerm_nonneg (abs_nonneg _) hv)

/-- A common summable inverse-square bound gives a vanishing, uniform
normalized exterior contribution for every mass of order at most `n`. -/
theorem exists_tsaiAnchorExterior_normalized_majorant
    (x : Time → ℤ → ℝ) (i : ℤ) (T : Time) (M : ℝ) (hM : 0 ≤ M)
    {u : ℤ → ℝ} (hu : Summable u)
    (hbound : ∀ t ≤ T, ∀ j, (|x t j - x t i|^2)⁻¹ ≤ u j) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ (n : ℕ) (t : Time) (v : ℝ), t ≤ T → 0 ≤ v → v ≤ M*n →
        tsaiAnchorExterior (x t) i v / (n : ℝ) ≤ a n := by
  have hu0 (j : ℤ) : 0 ≤ u j := (by positivity : 0 ≤ (|x 0 j-x 0 i|^2)⁻¹).trans
    (hbound 0 bot_le j)
  let f (n : ℕ) (j : ℤ) := min (Real.sqrt (u j) / (n : ℝ)) (M*u j)
  have hF0 (n : ℕ) (j : ℤ) : 0 ≤ f n j :=
    le_min (by positivity) (mul_nonneg hM (hu0 j))
  have hF (n : ℕ) (j : ℤ) : ‖f n j‖ ≤ M*u j := by
    rw [Real.norm_of_nonneg (hF0 n j)]
    exact min_le_right _ _
  have hLimF (j : ℤ) : Tendsto (fun n => f n j) atTop (𝓝 0) := by
    have hf : Tendsto (fun n : ℕ => Real.sqrt (u j) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact squeeze_zero (fun n => hF0 n j) (fun n => min_le_left _ _) hf
  have hlim := tendsto_tsum_of_dominated_convergence (hu.mul_left M)
    (fun j => hLimF j) (Eventually.of_forall hF)
  refine ⟨fun n => (1/2) * ∑' j, f n j, ?_, ?_, ?_⟩
  · intro n
    exact mul_nonneg (by norm_num) (tsum_nonneg (hF0 n))
  · simpa only [tsum_zero, mul_zero] using hlim.const_mul (1/2 : ℝ)
  intro n t v ht hv hV
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero,div_zero]
    exact mul_nonneg (by norm_num) (tsum_nonneg (hF0 0))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hInv (j : ℤ) : (|x t j-x t i|)⁻¹ ≤ Real.sqrt (u j) := by
    have hB := hbound t ht j
    rw [← inv_pow] at hB
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (|x t j-x t i|)⁻¹)] using Real.sqrt_le_sqrt hB
  let g (j : ℤ) := tsaiExteriorTerm |x t j - x t i| v
  have hg (j : ℤ) : 0 ≤ g j := tsaiExteriorTerm_nonneg (abs_nonneg _) hv
  have hgn (j : ℤ) : g j ≤ v*u j :=
    (tsaiExteriorTerm_le_mul_inv_sq (abs_nonneg _) hv).trans
      (mul_le_mul_of_nonneg_left (hbound t ht j) hv)
  have hSg : Summable g := (hu.mul_left v).of_norm_bounded fun j => by
    rw [Real.norm_of_nonneg (hg j)]
    exact hgn j
  have hgf (j : ℤ) : g j / (n : ℝ) ≤ f n j := by
    apply le_min
    · exact div_le_div_of_nonneg_right
        ((tsaiExteriorTerm_le_inv (abs_nonneg _) hv).trans (hInv j)) hn'.le
    · apply (div_le_iff₀ hn').mpr
      calc
        g j ≤ v*u j := hgn j
        _ ≤ (M*n)*u j := mul_le_mul_of_nonneg_right hV (hu0 j)
        _ = (M*u j)*n := by ring
  unfold tsaiAnchorExterior
  rw [mul_div_assoc, ← tsum_div_const]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hSg.div_const _).tsum_le_tsum hgf ((hu.mul_left M).of_norm_bounded (hF n))

theorem UniformGapLowerDensity.exists_anchor_inv_sq_majorant
    {z : Time → ℤ → ℝ} {ρ : ℝ} (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j)) (i : ℤ) (T : Time) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ t ≤ T, ∀ j, (|gapPrimitive (z t) j - gapPrimitive (z t) i| ^ 2)⁻¹ ≤ u j := by
  obtain ⟨u,hu,hbu⟩ := hD.exists_tsaiGapCompressionKernelMajorant hρ hz hc i T
  obtain ⟨v,hv,hbv⟩ := hD.exists_tsaiGapCompressionKernelMajorant hρ hz hc (i-1) T
  have hu0 (j : ℤ) : 0 ≤ u j := (tsaiGapCompressionKernel_nonneg i j (z 0)).trans (hbu 0 bot_le j)
  have hv0 (j : ℤ) : 0 ≤ v j := (tsaiGapCompressionKernel_nonneg (i-1) j (z 0)).trans (hbv 0 bot_le j)
  refine ⟨fun j => u j + v j, hu.add hv, fun t ht j => ?_⟩
  have hmono : Monotone (gapPrimitive (z t)) := (strictMono_int_of_lt_succ (fun k => by
    have h := congrFun (realGaps_gapPrimitive (z t)) k
    unfold realGaps at h
    linarith [hz t k])).monotone
  by_cases hj : j ≤ i
  · have hd : |gapPrimitive (z t) j - gapPrimitive (z t) i| = intervalGapMass (z t) j i := by
      rw [intervalGapMass_eq_primitive_sub _ hj, abs_of_nonpos (sub_nonpos.mpr (hmono hj)), neg_sub]
    rw [hd]
    exact (by simpa only [tsaiGapCompressionKernel,tsaiGapCompressionDistance,ite_eq_left hj]
      using hbu t ht j : (intervalGapMass (z t) j i ^ 2)⁻¹ ≤ u j).trans (le_add_of_nonneg_right (hv0 j))
  · have hj' : i ≤ j := le_of_lt (lt_of_not_ge hj)
    have hd : |gapPrimitive (z t) j - gapPrimitive (z t) i| = intervalGapMass (z t) i j := by
      rw [intervalGapMass_eq_primitive_sub _ hj', abs_of_nonneg (sub_nonneg.mpr (hmono hj'))]
    rw [hd]
    have hnot : ¬ j ≤ i-1 := by omega
    exact (by simpa only [tsaiGapCompressionKernel,tsaiGapCompressionDistance,ite_eq_right hnot,
      sub_add_cancel] using hbv t ht j : (intervalGapMass (z t) i j ^ 2)⁻¹ ≤ v j).trans
        (le_add_of_nonneg_left (hu0 j))

/-- The gap mass in a signed block, normalized by its size, times a
vanishing exterior integral. Both signs use the same fixed endpoint. -/
def tsaiNormalizedOriginExterior (z : ℤ → ℝ) (m : ℤ) : ℝ :=
  tsaiAnchorExterior (gapPrimitive z) 0 (intervalGapMass z (min 0 m) (max 0 m)) / |(m : ℝ)|

/-- Uniform endpoint estimate for signed intervals, under a compact
bound on normalized masses and a compact lower density. -/
theorem exists_tsaiNormalizedOriginExterior_bound
    {z : Time → ℤ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hD : UniformGapLowerDensity ρ z)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j)) (T : Time)
    (M : ℝ) (hM : 0 ≤ M) (hUp : ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (z t) 1 m ≤ M) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ (t : Time) (m : ℤ), t ≤ T → tsaiNormalizedOriginExterior (z t) m ≤ a m.natAbs := by
  obtain ⟨u,hu,hU⟩ := hD.exists_anchor_inv_sq_majorant hρ hz hc 0 T
  obtain ⟨a,ha,hA,hBound⟩ := exists_tsaiAnchorExterior_normalized_majorant
    (fun t => gapPrimitive (z t)) 0 T M hM hu hU
  refine ⟨a,ha,hA,fun t m ht => ?_⟩
  by_cases hm : m = 0
  · simp [hm,tsaiNormalizedOriginExterior,ha]
  let v := intervalGapMass (z t) (min 0 m) (max 0 m)
  have h0 : 0 ≤ v := Finset.sum_nonneg fun j _ => (hz t j).le
  have hlen : (m.natAbs : ℝ) = |(m : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs m)
  have hV := hUp t ht m hm
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, gapBlock_card] at hV
  change v / |(m : ℝ)| ≤ M at hV
  have hml : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  unfold tsaiNormalizedOriginExterior
  rw [← hlen]
  exact hBound m.natAbs t v ht h0 (hlen ▸ (div_le_iff₀ hml).mp hV)

theorem measurable_tsaiNormalizedOriginExterior {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ℤ → ℝ} (hZ : ∀ j, Measurable (fun ω => Z ω j)) (m : ℤ) :
    Measurable (fun ω => tsaiNormalizedOriginExterior (Z ω) m) := by
  have hP (k : ℤ) : Measurable (fun ω => gapPrimitive (Z ω) k) := by
    by_cases hk : 0 ≤ k
    · simpa only [gapPrimitive_of_nonneg _ hk] using
        (Finset.measurable_sum (Finset.Ico 0 k) (fun j _ => hZ j))
    · simp_rw [gapPrimitive_of_nonpos _ (le_of_not_ge hk)]
      exact (continuous_neg.measurable.comp
        (Finset.measurable_sum (Finset.Ico k 0) (fun j _ => hZ j)))
  have hV : Measurable (fun ω => intervalGapMass (Z ω) (min 0 m) (max 0 m)) :=
    Finset.measurable_sum _ (fun j _ => hZ j)
  apply (measurable_const.mul (Measurable.tsum _)).div_const
  intro j
  have hDist : Measurable (fun ω => |gapPrimitive (Z ω) j-gapPrimitive (Z ω) 0|) :=
    continuous_abs.measurable.comp ((hP j).sub (hP 0))
  exact hV.div (hDist.mul (hDist.add hV))

theorem UniformGapLowerDensity.continuous_tsaiNormalizedOriginExterior
    {z : Time → ℤ → ℝ} {ρ : ℝ} (hD : UniformGapLowerDensity ρ z) (hρ : 0 < ρ)
    (hz : ∀ t j, 0 < z t j) (hc : ∀ j, Continuous (fun t => z t j)) (m : ℤ) :
    Continuous (fun t => tsaiNormalizedOriginExterior (z t) m) := by
  let v (t : Time) := intervalGapMass (z t) (min 0 m) (max 0 m)
  have hv : Continuous v := continuous_finsetSum _ fun j _ => hc j
  have hV0 (t : Time) : 0 ≤ v t := Finset.sum_nonneg (fun j _ => (hz t j).le)
  have hpos (t : Time) : StrictMono (gapPrimitive (z t)) := by
    apply strictMono_int_of_lt_succ
    intro j
    have h := congrFun (realGaps_gapPrimitive (z t)) j
    unfold realGaps at h
    linarith [hz t j]
  let d (j : ℤ) (t : Time) := |gapPrimitive (z t) j - gapPrimitive (z t) 0|
  have hd (j : ℤ) : Continuous (d j) :=
    (continuous_particle_difference_of_gaps (x := fun t => gapPrimitive (z t))
      (fun k => by simpa only [realGaps_gapPrimitive] using hc k) j).abs
  have hterm (j : ℤ) : Continuous (fun t => tsaiExteriorTerm (d j t) (v t)) := by
    by_cases hj : j = 0
    · subst j
      simp [d,tsaiExteriorTerm,continuous_const]
    have hdp (t : Time) : 0 < d j t :=
      abs_pos.mpr (sub_ne_zero.mpr ((hpos t).injective.ne hj))
    exact hv.div ((hd j).mul ((hd j).add hv))
      (fun t => (mul_pos (hdp t) (add_pos_of_pos_of_nonneg (hdp t) (hV0 t))).ne')
  have hT (T : Time) : ContinuousOn (fun t => tsaiNormalizedOriginExterior (z t) m) (Iic T) := by
    obtain ⟨u,hu,hU⟩ := hD.exists_anchor_inv_sq_majorant hρ hz hc 0 T
    let A := compactPrefixAbs v T
    have hA (t : Time) (ht : t ≤ T) : v t ≤ A :=
      (le_abs_self _).trans (le_compactPrefixAbs hv ht)
    have hA0 : 0 ≤ A := (hV0 0).trans (hA 0 bot_le)
    have hb (j : ℤ) (t : Time) (ht : t ∈ Iic T) : ‖tsaiExteriorTerm (d j t) (v t)‖ ≤ A*u j := by
      rw [Real.norm_of_nonneg (tsaiExteriorTerm_nonneg (abs_nonneg _) (hV0 t))]
      exact (tsaiExteriorTerm_le_mul_inv_sq (abs_nonneg _) (hV0 t)).trans
        (mul_le_mul (hA t ht) (hU t ht j) (by positivity) hA0)
    have hsum := tendstoUniformlyOn_tsum_of_cofinite_eventually (hu.mul_left A)
      (Eventually.of_forall hb)
    exact (continuousOn_const.mul (hsum.continuousOn
      (Eventually.of_forall fun s => (continuous_finsetSum s fun j _ => hterm j).continuousOn).frequently)).div_const _
  rw [continuous_iff_continuousAt]
  intro t
  exact (hT (t+1)).continuousAt (Iic_mem_nhds (lt_add_of_pos_right t zero_lt_one))

/-- Causal integral of the normalized exterior bound at the origin. -/
def tsaiOriginExteriorCost {Ω : Type*} (Z : Particles Ω) (m : ℤ) (T : Time) : Ω → ℝ :=
  adaptedTimePrimitive (fun t ω => tsaiNormalizedOriginExterior (fun j => Z j t ω) m) T

theorem tsaiOriginExteriorCost_stronglyAdapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration Time mΩ} {Z : Particles Ω}
    (hZa : ∀ j, StronglyAdapted F (Z j)) (m : ℤ) :
    StronglyAdapted F (tsaiOriginExteriorCost Z m) :=
  adaptedTimePrimitive_stronglyAdapted F _ fun t =>
    (@measurable_tsaiNormalizedOriginExterior Ω (F t) _ (fun j => (hZa j t).measurable) m).stronglyMeasurable

theorem tsaiOriginExteriorCost_eq_integral {Ω : Type*} {Z : Particles Ω} (ω : Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : UniformGapLowerDensity ρ (fun t j => Z j t ω))
    (hz : ∀ t j, 0 < Z j t ω) (hc : ∀ j, Continuous (fun t => Z j t ω)) (m : ℤ) (T : Time) :
    tsaiOriginExteriorCost Z m T ω =
      ∫ r in (0 : ℝ)..(T : ℝ), tsaiNormalizedOriginExterior (fun j => Z j r.toNNReal ω) m := by
  rw [tsaiOriginExteriorCost, adaptedTimePrimitive_eq_integral _ ω
    (hD.continuous_tsaiNormalizedOriginExterior hρ hz hc m) T,
    intervalIntegral.integral_of_le T.coe_nonneg]

theorem tendsto_tsaiOriginExteriorCost_zero
    {Ω : Type*} {Z : Particles Ω} (ω : Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : UniformGapLowerDensity ρ (fun t j => Z j t ω))
    (hz : ∀ t j, 0 < Z j t ω) (hc : ∀ j, Continuous (fun t => Z j t ω))
    (T : Time) (M : ℝ) (hM : 0 ≤ M)
    (hUp : ∀ t ≤ T, ∀ m, m ≠ 0 → gapAverage (fun j => Z j t ω) 1 m ≤ M)
    (mk : ℕ → ℤ) (hMk : Tendsto (fun n => (mk n).natAbs) atTop atTop) :
    Tendsto (fun n => tsaiOriginExteriorCost Z (mk n) T ω) atTop (𝓝 0) := by
  obtain ⟨a,ha,hA,hbound⟩ := exists_tsaiNormalizedOriginExterior_bound hρ hD hz hc T M hM hUp
  have hb (n : ℕ) : 0 ≤ tsaiOriginExteriorCost Z (mk n) T ω ∧
      tsaiOriginExteriorCost Z (mk n) T ω ≤ (T : ℝ) * a (mk n).natAbs := by
    rw [tsaiOriginExteriorCost_eq_integral ω hρ hD hz hc]
    constructor
    · apply intervalIntegral.integral_nonneg T.coe_nonneg
      intro r _
      have hV : 0 ≤ intervalGapMass (fun j => Z j r.toNNReal ω) (min 0 (mk n)) (max 0 (mk n)) :=
        Finset.sum_nonneg fun j _ => (hz _ j).le
      exact div_nonneg (mul_nonneg (by norm_num)
        (tsum_nonneg fun j => tsaiExteriorTerm_nonneg (abs_nonneg _) hV)) (abs_nonneg _)
    · have hC := (hD.continuous_tsaiNormalizedOriginExterior hρ hz hc (mk n)).comp continuous_real_toNNReal
      calc
        _ ≤ ∫ r in (0 : ℝ)..(T : ℝ), a (mk n).natAbs :=
          intervalIntegral.integral_mono_on T.coe_nonneg (hC.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun r hr => hbound _ _
              (Real.toNNReal_le_iff_le_coe.mpr hr.2))
        _ = _ := by simp [smul_eq_mul]
  apply squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2)
  simpa only [Function.comp_def, mul_zero] using (hA.comp hMk).const_mul (T : ℝ)


private theorem gapPrimitive_shift_anchor (z : ℤ → ℝ) (m j : ℤ) :
    gapPrimitive (fun i => z (i+m)) j = gapPrimitive z (j+m) - gapPrimitive z m := by
  let x := fun i => gapPrimitive z (i+m)
  have h : realGaps x = fun i => z (i+m) := by
    funext i
    have hi := congrFun (realGaps_gapPrimitive z) (i+m)
    unfold realGaps x at *
    rw [show i+1+m = i+m+1 by omega]
    exact hi
  rw [← h, gapPrimitive_realGaps]
  simp [x]

/-- Recentered exterior at the other endpoint uses the oppositely signed
interval on the shifted gap row. -/
theorem tsaiNormalizedOriginExterior_shift (z : ℤ → ℝ) (m : ℤ) :
    tsaiNormalizedOriginExterior (fun j => z (j+m)) (-m) =
      tsaiAnchorExterior (gapPrimitive z) m (intervalGapMass z (min 0 m) (max 0 m)) / |(m : ℝ)| := by
  have hmass : intervalGapMass (fun j => z (j+m)) (min 0 (-m)) (max 0 (-m)) =
      intervalGapMass z (min 0 m) (max 0 m) := by
    rw [intervalGapMass_eq_primitive_sub _ (min_le_max), intervalGapMass_eq_primitive_sub _ (min_le_max)]
    simp_rw [gapPrimitive_shift_anchor]
    rw [show max 0 (-m) + m = max 0 m by omega, show min 0 (-m) + m = min 0 m by omega]
    ring
  unfold tsaiNormalizedOriginExterior tsaiAnchorExterior
  rw [hmass, Int.cast_neg, abs_neg, gapPrimitive_zero]
  simp only [sub_zero, gapPrimitive_shift_anchor]
  apply congrArg (fun a : ℝ => (1 / 2 * a) / |(m : ℝ)|)
  exact (Equiv.addRight m).tsum_eq (fun j => tsaiExteriorTerm |gapPrimitive z j - gapPrimitive z m|
    (intervalGapMass z (min 0 m) (max 0 m)))

end
end InfiniteDyson
