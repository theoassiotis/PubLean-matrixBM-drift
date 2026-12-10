module

public import InfiniteDyson.LowerEnvelopeTsaiInputs
public import InfiniteDyson.TsaiGapDisplacement

/-! Infinite-gap versions of Tsai's one-coordinate comparison and summed
interval drift bounds (arXiv:1405.6692v3, (3.8), (5.3)–(5.5), and (6.33)–(6.36)).
Only the absolutely summable gap compression series is used. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

/-- Truncating the summable compression series along the integer blocks
gives the finite adjacent drifts on the same configuration. -/
theorem tendsto_finiteGapDrift_labelBlock_of_summable
    {x : ℤ → ℝ} (hx : StrictMono x) (i : ℤ)
    (hi : Summable (gapCompressionTerm x i)) :
    Tendsto (fun K => finiteGapDrift (labelBlock K) x i) atTop
      (𝓝 (absoluteAdjacentGapDrift x i)) := by
  have h := (tendsto_const_nhds (x := 2 / realGaps x i)).sub
    (hi.hasSum.comp tendsto_labelBlock)
  apply h.congr'
  filter_upwards [tendsto_labelBlock.eventually (eventually_ge_atTop
    ({i, i+1} : Finset ℤ))] with K hK
  rw [finiteGapDrift_eq_two_div_sub_compression_sum _ _ _ (hx.strictMonoOn _)
    (hK (by simp)) (hK (by simp))]
  rfl

/-- The interval sum of absolute adjacent drifts inherits any uniform
upper bound on the finite exterior compression and the exact inward sum.
This is the unbounded-volume version of the endpoint cancellation in
Tsai (5.3)–(5.5). -/
theorem sum_absoluteAdjacentGapDrift_bounds
    {x : ℤ → ℝ} (hx : StrictMono x) {r s : ℤ} (hrs : r < s)
    (habs : ∀ i ∈ Finset.Ico r s, Summable (gapCompressionTerm x i))
    {Kl : ℝ}
    (hKl : ∀ K : ℕ, Finset.Icc r s ⊆ labelBlock K → summedGapLower (labelBlock K) x r s ≤ Kl) :
    -2 * Kl ≤ (∑ i ∈ Finset.Ico r s, absoluteAdjacentGapDrift x i) ∧
      (∑ i ∈ Finset.Ico r s, absoluteAdjacentGapDrift x i) ≤ 2 * summedGapUpper x r s := by
  have hlim := tendsto_finsetSum (s := Finset.Ico r s) fun i hi =>
    tendsto_finiteGapDrift_labelBlock_of_summable hx i (habs i hi)
  have hb : ∀ᶠ K in atTop,
      -2 * Kl ≤ (∑ i ∈ Finset.Ico r s, finiteGapDrift (labelBlock K) x i) ∧
      (∑ i ∈ Finset.Ico r s, finiteGapDrift (labelBlock K) x i) ≤ 2 * summedGapUpper x r s := by
    filter_upwards [tendsto_labelBlock.eventually (eventually_ge_atTop (Finset.Icc r s))] with K hK
    have he : (∑ i ∈ Finset.Ico r s, finiteGapDrift (labelBlock K) x i) =
        2 * (summedGapUpper x r s - summedGapLower (labelBlock K) x r s) := by
      change (∑ i ∈ Finset.Ico r s, realGaps (finiteDrift (labelBlock K) x) i) = _
      rw [sum_realGaps_Ico _ hrs.le, finiteDrift_difference_eq_summedGapUpper_sub_lower hrs hK
        (hx.strictMonoOn _)]
    have hp := summedGapUpper_lower_nonneg hrs hK (hx.strictMonoOn _)
    rw [he]
    exact ⟨by linarith [hKl K hK, hp.1], by linarith [hp.2]⟩
  exact ⟨ge_of_tendsto hlim (hb.mono fun _ h => h.1), le_of_tendsto hlim (hb.mono fun _ h => h.2)⟩

/-- The positive side of endpoint cancellation needs no exterior bound. -/
theorem sum_absoluteAdjacentGapDrift_le_upper
    {x : ℤ → ℝ} (hx : StrictMono x) {r s : ℤ} (hrs : r < s)
    (habs : ∀ i ∈ Finset.Ico r s, Summable (gapCompressionTerm x i)) :
    (∑ i ∈ Finset.Ico r s, absoluteAdjacentGapDrift x i) ≤ 2 * summedGapUpper x r s := by
  apply le_of_tendsto (tendsto_finsetSum (s := Finset.Ico r s) fun i hi =>
    tendsto_finiteGapDrift_labelBlock_of_summable hx i (habs i hi))
  filter_upwards [tendsto_labelBlock.eventually (eventually_ge_atTop (Finset.Icc r s))] with K hK
  change (∑ i ∈ Finset.Ico r s, realGaps (finiteDrift (labelBlock K) x) i) ≤ _
  rw [sum_realGaps_Ico _ hrs.le, finiteDrift_difference_eq_summedGapUpper_sub_lower hrs hK
    (hx.strictMonoOn _)]
  linarith [(summedGapUpper_lower_nonneg hrs hK (hx.strictMonoOn _)).2]

/-- The scalar form of Tsai (3.8), with only interval integrability of the
compressed drift. On an interval where the displacement exceeds the free
Bessel comparison, the common noise cancels and its integral difference is
nonpositive. -/
theorem gap_displacement_le_bessel_of_drift_upper
    (L Q D G : Time → ℝ) {β : ℝ} {s T : Time} (hβ : 0 ≤ β)
    (hLc : Continuous L) (hQc : Continuous Q)
    (hL : ∀ v, 0 < L v)
    (hQ : ∀ v ∈ Icc s T, 0 ≤ Q v)
    (hQpos : ∀ v ∈ Ioc s T, 0 < Q v)
    (hD : ∀ v ∈ Icc s T, D v ≤ β / L v)
    (hDi : ∀ a b : ℝ, IntervalIntegrable (fun r => D r.toNNReal) volume a b)
    (hQi : ∀ v ∈ Icc s T,
      IntervalIntegrable (fun r : ℝ => (Q r.toNNReal)⁻¹) volume (s : ℝ) (v : ℝ))
    (hLe : ∀ v ∈ Icc s T,
      L v = L s + (G v - G s) + ∫ r in (s : ℝ)..(v : ℝ), D r.toNNReal)
    (hQe : ∀ v ∈ Icc s T,
      Q v = G v - G s + β * ∫ r in (s : ℝ)..(v : ℝ), (Q r.toNNReal)⁻¹) :
    ∀ u ∈ Icc s T, ∀ v ∈ Icc u T, L v - L u ≤ Q v := by
  intro u hu v hv
  by_contra! hbad
  let d : Time → ℝ := fun t => L t - L u - Q t
  have hdc : Continuous d := (hLc.sub continuous_const).sub hQc
  have hdu : d u ≤ 0 := by dsimp [d]; linarith [hQ u hu]
  have hdv : 0 < d v := sub_pos.mpr hbad
  let A : Set Time := Icc u v ∩ {t | d t ≤ 0}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hdc continuous_const)
  obtain ⟨a, ha, haMax⟩ := hA.exists_isGreatest ⟨u, ⟨le_rfl, hv.1⟩, hdu⟩
  have hasT : a ∈ Icc s T := ⟨hu.1.trans ha.1.1, ha.1.2.trans hv.2⟩
  have hvsT : v ∈ Icc s T := ⟨hu.1.trans hv.1, hv.2⟩
  have hle (r : ℝ) (hr : r ∈ Ioo (a : ℝ) (v : ℝ)) :
      D r.toNNReal ≤ β * (Q r.toNNReal)⁻¹ := by
    have hr0 : 0 ≤ r := a.coe_nonneg.trans hr.1.le
    have har : a < r.toNNReal := by
      exact_mod_cast (show (a : ℝ) < (r.toNNReal : ℝ) from by
        rw [Real.coe_toNNReal r hr0]; exact hr.1)
    have hrv : r.toNNReal < v := by
      exact_mod_cast (show (r.toNNReal : ℝ) < (v : ℝ) from by
        rw [Real.coe_toNNReal r hr0]; exact hr.2)
    have hrd : 0 < d r.toNNReal := by
      by_contra! h
      exact har.not_ge (haMax ⟨⟨ha.1.1.trans har.le, hrv.le⟩, h⟩)
    have hrr : r.toNNReal ∈ Ioc s T := ⟨hasT.1.trans_lt har, hrv.le.trans hv.2⟩
    have hQL : Q r.toNNReal ≤ L r.toNNReal := by dsimp [d] at hrd; linarith [hL u]
    exact (hD _ ⟨hrr.1.le, hrr.2⟩).trans
      (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inv_anti₀ (hQpos _ hrr) hQL) hβ)
  have hQiav := (hQi a hasT).symm.trans (hQi v hvsT)
  have hInt := intervalIntegral.integral_mono_on_of_le_Ioo
    (show (a : ℝ) ≤ v from ha.1.2) (hDi _ _) (hQiav.const_mul β) hle
  rw [intervalIntegral.integral_const_mul] at hInt
  have hDadd := intervalIntegral.integral_add_adjacent_intervals
    (hDi (s : ℝ) (a : ℝ)) (hDi (a : ℝ) (v : ℝ))
  have hQadd := intervalIntegral.integral_add_adjacent_intervals
    (hQi a hasT) hQiav
  have h1 := hLe a hasT
  have h2 := hLe v hvsT
  have h3 := hQe a hasT
  have h4 := hQe v hvsT
  have hda : L a - L u - Q a ≤ 0 := ha.2
  dsimp only [d] at hdv
  nlinarith

/-- The same-driver bound holds simultaneously for every pair of times
in the window. In particular one can use a path-dependent endpoint in
the first-contact argument of Tsai, Proposition 6.2. -/
theorem LowerDensityGapSolution.ae_elapsed_bessel_comparison
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β ρ x) (hβ : 0 ≤ β)
    (s T h : Time) (hsT : s ≤ T) (hTh : T - s ≤ h) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ u ∈ Icc s T, ∀ v ∈ Icc u T,
      Y i v ω - Y i u ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h := by
  filter_upwards [hY.2, ae_all_iff.mpr hQ] with ω hy hq
  intro i u hu v hv
  let L : Time → ℝ := fun t => Y i t ω
  let G : Time → ℝ := fun t => B (i + 1) t ω - B i t ω
  let D : Time → ℝ := fun t => absoluteAdjacentGapDrift (gapPrimitive (fun j => Y j t ω)) i
  have hg : (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω) =
      (fun t => G (s + t) - G s) := by
    funext t
    dsimp [brownianShift, G]
    ring
  have hp := hq i
  rw [hg] at hp
  obtain ⟨hcont, hnonneg, hpos, hint, heq⟩ := hp.1.physical_clock s hp.2 T hsT
  have hDi := (hy.2.2.2.2 i).2.1
  have hLe (v : Time) (_ : v ∈ Icc s T) :
      L v = L s + (G v - G s) + ∫ r in (s : ℝ)..(v : ℝ), β / 2 * D r.toNNReal := by
    rw [intervalIntegral.integral_const_mul]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hDi 0 (s : ℝ)) (hDi (s : ℝ) (v : ℝ))
    have hv := (hy.2.2.2.2 i).2.2 v
    have hs := (hy.2.2.2.2 i).2.2 s
    dsimp [L, G, D]
    nlinarith
  have hDu (t : Time) (_ : t ∈ Icc s T) : β / 2 * D t ≤ β / L t := by
    have hsum : 0 ≤ ∑' k, gapCompressionTerm (gapPrimitive (fun j => Y j t ω)) i k := by
      apply tsum_nonneg
      intro k
      exact gapCompressionTerm_nonneg (by rw [realGaps_gapPrimitive]; exact (hy.2.1 i t).le)
    dsimp [D, L, absoluteAdjacentGapDrift]
    rw [realGaps_gapPrimitive]
    simp only [div_eq_mul_inv]
    nlinarith
  have hcomp := gap_displacement_le_bessel_of_drift_upper L
    (physicalBesselPath s (fun t => Q i t ω)) (fun t => β / 2 * D t) G hβ
    (hy.1 i) hcont (hy.2.1 i) hnonneg hpos hDu
    (fun a b => (hDi a b).const_mul _) hint hLe heq
  apply (hcomp u hu v hv).trans
  change Q i (v-s) ω ≤ _
  exact le_csSup ((isCompact_Icc.image hp.1.1).bddAbove)
    (mem_image_of_mem (fun t => Q i t ω) ⟨zero_le, (tsub_le_tsub_right hv.2 s).trans hTh⟩)

/-- Forward and backward elapsed Bessel bounds at a deterministic
window, obtained from the common all-times comparison. -/
theorem LowerDensityGapSolution.ae_elapsed_bessel_bounds
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β ρ x) (hβ : 0 ≤ β)
    (s T h : Time) (hsT : s ≤ T) (hTh : T - s ≤ h) (Q : ℤ → Time → Ω → ℝ)
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => brownianShift B s (i + 1) t ω - brownianShift B s i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) :
    ∀ᵐ ω ∂P, ∀ i : ℤ,
      (∀ v ∈ Icc s T, Y i v ω - Y i s ω ≤ besselPrefixSup (fun t => Q i t ω) 0 h) ∧
      Y i T ω - gapPrefixInf (fun t => Y i t ω) s T ≤ besselPrefixSup (fun t => Q i t ω) 0 h := by
  filter_upwards [hY.ae_elapsed_bessel_comparison hβ s T h hsT hTh Q hQ] with ω hcomp
  intro i
  refine ⟨hcomp i s ⟨le_rfl, hsT⟩, ?_⟩
  apply sub_le_comm.mp
  apply le_csInf ⟨Y i s ω, mem_image_of_mem (fun t : Time => Y i t ω)
    (show s ∈ Icc s T from ⟨le_rfl, hsT⟩)⟩
  rintro z ⟨u, hu, rfl⟩
  exact sub_le_comm.mp (hcomp i u hu T ⟨hu.2, le_rfl⟩)

/-- The exact interval-mass evolution in Tsai (5.3) for the absolute adjacent
drift. Only a finite gap sum is taken, so integrability follows directly. -/
theorem LowerDensityGapSolution.ae_summed_gap_evolution
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B Y : Particles Ω} {β ρ : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β ρ x) :
    ∀ᵐ ω ∂P, ∀ r s : ℤ, r ≤ s → ∀ u v : Time,
      let drift := fun t i => absoluteAdjacentGapDrift (gapPrimitive (fun j => Y j t ω)) i
      IntervalIntegrable (fun w : ℝ => ∑ i ∈ Finset.Ico r s, drift w.toNNReal i)
        volume (u : ℝ) (v : ℝ) ∧
      (intervalGapMass (fun i => Y i v ω) r s - intervalGapMass (fun i => Y i u ω) r s) =
        (B s v ω-B s u ω) - (B r v ω-B r u ω) + β/2 *
          ∫ w in (u : ℝ)..(v : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i := by
  filter_upwards [hY.2] with ω hy
  intro r s hrs u v
  let drift := fun t i => absoluteAdjacentGapDrift (gapPrimitive (fun j => Y j t ω)) i
  have hint (a b : ℝ) : IntervalIntegrable (fun w : ℝ => ∑ i ∈ Finset.Ico r s, drift w.toNNReal i)
      volume a b := by
    have hh := IntervalIntegrable.sum (Finset.Ico r s) (fun i _ => (hy.2.2.2.2 i).2.1 a b)
    have hfun : (∑ i ∈ Finset.Ico r s, fun w : ℝ => drift w.toNNReal i) =
        fun w : ℝ => ∑ i ∈ Finset.Ico r s, drift w.toNNReal i := by
      funext w
      exact Finset.sum_apply _ _ _
    rw [← hfun]
    exact hh
  refine ⟨hint _ _, ?_⟩
  have he (t : Time) : intervalGapMass (fun i => Y i t ω) r s =
      intervalGapMass (realGaps x) r s + (B s t ω-B r t ω) + β/2 *
        ∫ w in (0 : ℝ)..(t : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i := by
    change (∑ i ∈ Finset.Ico r s, Y i t ω) = _
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hy.2.2.2.2 i).2.1 0 (t : ℝ))]
    calc
      _ = ∑ i ∈ Finset.Ico r s,
          (realGaps x i + realGaps (fun j => B j t ω) i + β/2 *
            ∫ w in (0 : ℝ)..(t : ℝ), drift w.toNNReal i) :=
        Finset.sum_congr rfl fun i _ => (hy.2.2.2.2 i).2.2 t
      _ = _ := by
        simp only [intervalGapMass, drift, Finset.sum_add_distrib, sum_realGaps_Ico _ hrs,
          Finset.mul_sum]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 (u : ℝ)) (hint (u : ℝ) (v : ℝ))
  have htime : (∫ w in (u : ℝ)..(v : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i) =
      (∫ w in (0 : ℝ)..(v : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i) -
      (∫ w in (0 : ℝ)..(u : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i) := by linarith
  change _ = _ + β/2 * ∫ w in (u : ℝ)..(v : ℝ), ∑ i ∈ Finset.Ico r s, drift w.toNNReal i
  rw [he u, he v, htime]
  ring

end
end InfiniteDyson
