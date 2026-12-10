module

public import InfiniteDyson.TsaiPaddedLimitPositivityComparison
public import InfiniteDyson.TsaiPaddedLimitPositivityDensity

/-! Finite-window compact positivity for the monotone padded gap limit.
All stochastic input is confined to a countable family of positive damped
finite systems driven by the prescribed adjacent noise. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

private theorem continuous_gapPrimitive_path {Q : ℤ → Time → ℝ}
    (hQ : ∀ i, Continuous (Q i)) (i : ℤ) :
    Continuous (fun t => gapPrimitive (fun j => Q j t) i) := by
  by_cases hi : 0 ≤ i
  · simp only [gapPrimitive_of_nonneg _ hi]
    exact continuous_finsetSum _ (fun j _ => hQ j)
  · simp only [gapPrimitive_of_nonpos _ (le_of_not_ge hi)]
    exact (continuous_finsetSum _ (fun j _ => hQ j)).neg

/-- Deterministic datum furnished by finite damped Dyson existence. The
index `k` is twice the damping divided by `β`; only countably many values
and reciprocal-integer starting spacings are required. -/
def TsaiFiniteDampedBarrierFamily (β : ℝ) (W : ℤ → Time → ℝ) : Prop :=
  ∀ (l u : ℤ), l < u → ∀ (k m : ℕ), ∃ V : ℤ → Time → ℝ,
    (∀ j ∈ Finset.Icc l u, Continuous (V j)) ∧
    (∀ t, StrictMonoOn (fun j => V j t) (Icc l u)) ∧
    (∀ j ∈ Finset.Ico l u, realGaps (fun i => V i 0) j = 1 / (m+1 : ℕ)) ∧
    ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => V i t) j = realGaps (fun i => V i 0) j + W j t - W j 0 +
        β/2 * ∫ r in (0:ℝ)..(t:ℝ),
          finiteGapDrift (Finset.Icc l u) (fun i => V i r.toNNReal) j -
            (k:ℝ) * realGaps (fun i => V i r.toNNReal) j

/-- Exact finite-window positivity step of Tsai Proposition 5.6. The
common lower row `ell` need only control exterior interval masses and be
below all rows on this compact horizon; its individual gaps may vanish. -/
theorem tsaiGapArrayLimit_compact_lower_of_directed_anchors
    {Q Z : ℕ → ℤ → Time → ℝ} {β ρQ ρZ c : ℝ}
    (hβ : 0 ≤ β) (hρQ : 0 < ρQ) (hρZ : 0 < ρZ) (hc : 0 < c)
    (hQc : ∀ n i, Continuous (Q n i)) (hQp : ∀ n i t, 0 < Q n i t)
    (hZc : ∀ n i, Continuous (Z n i)) (hZp : ∀ n i t, 0 < Z n i t)
    (hQD : ∀ n, UniformGapLowerDensity ρQ (fun t i => Q n i t))
    (hZD : ∀ n, UniformGapLowerDensity ρZ (fun t i => Z n i t))
    (hQZ : ∀ n i t, Q n i t ≤ Z n i t)
    {W : ℤ → Time → ℝ}
    (hEq : ∀ n i, ∀ t : Time, Q n i t = Q n i 0 + W i t - W i 0 +
      β * ∫ r in (0:ℝ)..(t:ℝ),
        (Q n i r.toNNReal)⁻¹ - tsaiGapCompression i (Q n i r.toNNReal)
          (fun j => Z n j r.toNNReal))
    (hFinite : TsaiFiniteDampedBarrierFamily β W)
    {l u : ℤ} (hlu : l < u) (T : Time) {ell : ℤ → ℝ}
    (hellQ : ∀ n i t, t ≤ T → ell i ≤ Q n i t)
    (hleft : ∀ k ≤ l, c*((l-k:ℤ):ℝ) ≤ intervalGapMass ell k l)
    (hright : ∀ k ≥ u, c*((k-u:ℤ):ℝ) ≤ intervalGapMass ell u k)
    (hstart : ∀ j ∈ Finset.Ico l u, 0 < tsaiGapArrayLimit Q j 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ Finset.Ico l u, ∀ t ≤ T,
      ε ≤ tsaiGapArrayLimit Q j t := by
  have hLQ (n : ℕ) (j : ℤ) (t : Time) : tsaiGapArrayLimit Q j t ≤ Q n j t := by
    apply ciInf_le
    exact ⟨0, by rintro y ⟨m,rfl⟩; exact (hQp m j t).le⟩
  obtain ⟨δ, hδ, hδL⟩ := exists_uniform_positive_lower_bound
    (fun j : Finset.Ico l u => fun _ : Time => tsaiGapArrayLimit Q j 0)
    (fun _ => continuous_const) (fun j _ => hstart j j.property) 0
  obtain ⟨m, hm⟩ := exists_nat_gt (δ⁻¹)
  have hmpos : (0:ℝ) < (m+1:ℕ) := by positivity
  have hsmall : 1/(m+1:ℕ) ≤ δ := by
    apply (div_le_iff₀ hmpos).mpr
    have hhm : δ⁻¹ ≤ (m+1:ℕ) := by push_cast; linarith
    have h := mul_le_mul_of_nonneg_left hhm hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at h
    simpa only [mul_comm] using h
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * tsaiWindowForceBound c)
  obtain ⟨V, hVc, hVo, hV0, hVe⟩ := hFinite l u hlu k m
  let X (n : ℕ) (i : ℤ) (t : Time) := gapPrimitive (fun j => Q n j t) i
  let D (n : ℕ) (t : Time) (i : ℤ) :=
    2 * ((Q n i t)⁻¹ - tsaiGapCompression i (Q n i t) (fun j => Z n j t))
  have hXg (n : ℕ) (i : ℤ) (t : Time) : realGaps (fun j => X n j t) i = Q n i t := by
    exact congrFun (realGaps_gapPrimitive _) i
  have hXc (n : ℕ) (i : ℤ) : Continuous (X n i) := continuous_gapPrimitive_path (hQc n) i
  have hXo (n : ℕ) (t : Time) : StrictMono (fun j => X n j t) :=
    strictMono_int_of_lt_succ (fun j => sub_pos.mp (by
      change 0 < realGaps (fun i => X n i t) j
      rw [hXg]
      exact hQp n j t))
  have hDc (n : ℕ) (j : ℤ) : Continuous (fun t => D n t j) := by
    exact ((hQc n j).inv₀ (fun t => (hQp n j t).ne')).sub
      ((hZD n).continuous_tsaiGapCompression hρZ (fun t j => hZp n j t)
        (hZc n) (fun t => (hQp n j t).le) (hQc n j) j) |>.const_mul 2
  have hVQ (n : ℕ) : ∀ t ≤ T, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => V i t) j ≤ Q n j t := by
    have hcmp := tsai_damped_finite_barrier_comparison β hβ (k:ℝ) (Nat.cast_nonneg k)
      (X n) V (D n) (fun i _ => hXc n i) (fun t => (hXo n t).strictMonoOn _)
      hVc hVo (fun j _ => hDc n j) T
    have hdom : ∀ t ≤ T, ∀ j, j ∈ Finset.Ico l u →
        finiteGapDrift (Finset.Icc l u) (fun i => X n i t) j -
          (k:ℝ)*realGaps (fun i => X n i t) j ≤ D n t j := by
      intro t ht j hj
      have hl : ∀ r ≤ l, c*((l-r:ℤ):ℝ) ≤ intervalGapMass (fun i => Q n i t) r l := by
        intro r hr
        exact (hleft r hr).trans (Finset.sum_le_sum (fun i _ => hellQ n i t ht))
      have hr : ∀ r ≥ u, c*((r-u:ℤ):ℝ) ≤ intervalGapMass (fun i => Q n i t) u r := by
        intro r hr
        exact (hright r hr).trans (Finset.sum_le_sum (fun i _ => hellQ n i t ht))
      have hf := tsaiGapDrift_ge_damped_finite_of_lagged_environment
        (fun i => hQp n i t) (fun i => hQZ n i t) hc hj hl hr
        ((hQD n).summable_tsaiGapCompressionKernel hρQ (fun t i => hQp n i t) (hQc n) j t)
        ((hZD n).summable_tsaiGapCompressionKernel hρZ (fun t i => hZp n i t) (hZc n) j t)
      rw [hXg]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hk (hQp n j t).le) _).trans hf
    have hzero : ∀ j ∈ Finset.Ico l u,
        realGaps (fun i => V i 0) j ≤ realGaps (fun i => X n i 0) j := by
      intro j hj
      rw [hV0 j hj, hXg]
      exact hsmall.trans ((hδL ⟨j,hj⟩ 0 le_rfl).trans (hLQ n j 0))
    have he : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
        realGaps (fun i => V i t) j - realGaps (fun i => X n i t) j =
          realGaps (fun i => V i 0) j - realGaps (fun i => X n i 0) j +
          β/2 * ∫ r in (0:ℝ)..(t:ℝ),
            finiteGapDrift (Finset.Icc l u) (fun i => V i r.toNNReal) j -
              (k:ℝ)*realGaps (fun i => V i r.toNNReal) j - D n r.toNNReal j := by
      intro j hj t
      have hj0 : j ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Icc]; omega
      have hj1 : j+1 ∈ Finset.Icc l u := by simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_Icc]; omega
      have hfv : Continuous (fun t => finiteGapDrift (Finset.Icc l u) (fun i => V i t) j -
          (k:ℝ)*realGaps (fun i => V i t) j) := by
        exact ((continuous_finiteDrift _ _ hVc (fun t i r hi hr hir =>
          hVo t (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hr) hir) hj1).sub
          (continuous_finiteDrift _ _ hVc (fun t i r hi hr hir =>
          hVo t (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hr) hir) hj0)).sub
          (((hVc _ hj1).sub (hVc _ hj0)).const_mul k)
      have hfvInt : IntervalIntegrable (fun r : ℝ =>
          finiteGapDrift (Finset.Icc l u) (fun i => V i r.toNNReal) j -
            (k:ℝ)*realGaps (fun i => V i r.toNNReal) j) volume 0 (t:ℝ) :=
        (hfv.comp continuous_real_toNNReal).intervalIntegrable _ _
      have hDInt : IntervalIntegrable (fun r : ℝ => D n r.toNNReal j) volume 0 (t:ℝ) :=
        ((hDc n j).comp continuous_real_toNNReal).intervalIntegrable _ _
      rw [hXg, hXg, intervalIntegral.integral_sub hfvInt hDInt]
      have hInt : (∫ r in (0:ℝ)..(t:ℝ), D n r.toNNReal j) =
          2 * ∫ r in (0:ℝ)..(t:ℝ),
          (Q n j r.toNNReal)⁻¹ - tsaiGapCompression j (Q n j r.toNNReal)
            (fun i => Z n i r.toNNReal) := intervalIntegral.integral_const_mul _ _
      rw [hInt, hVe j hj t, hEq n j t]
      ring
    simpa only [hXg] using hcmp hdom hzero he
  obtain ⟨ε, hε, hbound⟩ := exists_uniform_positive_lower_bound
    (fun j : Finset.Ico l u => fun t => realGaps (fun i => V i t) j)
    (fun j => by
      have hj := Finset.mem_Ico.mp j.property
      exact (hVc _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).sub
        (hVc _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    (fun j t => by
      have hj := Finset.mem_Ico.mp j.property
      exact sub_pos.mpr (hVo t ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega))) T
  refine ⟨ε,hε,fun j hj t ht => (hbound ⟨j,hj⟩ t ht).trans ?_⟩
  exact le_ciInf (fun n => hVQ n t ht j hj)

end
end InfiniteDyson
