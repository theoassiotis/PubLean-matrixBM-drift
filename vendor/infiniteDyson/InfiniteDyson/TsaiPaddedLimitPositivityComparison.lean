module

public import InfiniteDyson.TsaiPaddedLimitPositivityDecomposition

/-! Finite-window comparison with a constant negative linear gap force.
This is the deterministic comparison in Tsai (5.15)--(5.16); the
positive damped finite barrier is kept separate from its construction. -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology
namespace InfiniteDyson
noncomputable section

theorem tsai_damped_finite_barrier_comparison_aux {l u : ℤ} (β : ℝ) (hβ : 0 ≤ β) (κ : ℝ) (hκ : 0 ≤ κ)
    (X Y : ℤ → Time → ℝ) (D : Time → ℤ → ℝ)
    (_hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYc : ∀ i ∈ Finset.Icc l u, Continuous (Y i))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (Set.Icc l u))
    (hDc : ∀ j ∈ Finset.Ico l u, Continuous (fun t => D t j))
    (T : Time)
    (hdom : ∀ t ≤ T, ∀ j, j ∈ Finset.Ico l u → finiteGapDrift (Finset.Icc l u) (fun i => X i t) j -
      κ * realGaps (fun i => X i t) j ≤ D t j)
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLip : ∀ q r : ℤ → ℝ, StrictMonoOn q (Set.Icc l u) → StrictMonoOn r (Set.Icc l u) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps q j) →
      (∀ j ∈ Finset.Ico l u, ε ≤ realGaps r j) → ∀ j ∈ Finset.Ico l u,
      |finiteGapDrift (Finset.Icc l u) q j - finiteGapDrift (Finset.Icc l u) r j| ≤
        L * ∑ k : Finset.Ico l u, |realGaps q k - realGaps r k|)
    (hXε : ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, ε ≤ realGaps (fun i => X i t) j)
    (hzero : ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j -
            κ * realGaps (fun i => Y i r.toNNReal) j - D r.toNNReal j) :
    ∀ t ≤ T, ∀ j ∈ Finset.Ico l u, realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  let S := Finset.Ico l u
  let a := fun j => realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j
  let v := fun (j : S) (r : ℝ) =>
    finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j -
      κ * realGaps (fun i => Y i r.toNNReal) j - D r.toNNReal j
  let d := fun (j : S) (r : ℝ) => a j + β / 2 * ∫ s in (0 : ℝ)..r, v j s
  let d' := fun (j : S) (r : ℝ) => β / 2 * v j r
  have hYoI (t) : StrictMonoOn (fun i => Y i t) (Set.Icc l u) := hYo t
  have hcont (A : Finset ℤ) (Z : ℤ → Time → ℝ)
      (hc : ∀ i ∈ A, Continuous (Z i)) (ho : ∀ t, StrictMonoOn (fun i => Z i t) (↑A : Set ℤ))
      (j : ℤ) (hj : j ∈ A) (hj1 : j + 1 ∈ A) : Continuous (fun r : ℝ => finiteGapDrift A (fun i => Z i r.toNNReal) j) := by
    exact (((continuous_finiteDrift A (fun t i => Z i t) hc
      (fun t i k hi hk hik => ho t hi hk hik) hj1).sub
      (continuous_finiteDrift A (fun t i => Z i t) hc
        (fun t i k hi hk hik => ho t hi hk hik) hj)).comp continuous_real_toNNReal)
  have hv (j : S) : Continuous (v j) := by
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    exact ((hcont (Finset.Icc l u) Y hYc (by simpa using hYo) j hj0 hj1).sub
      ((((hYc _ hj1).sub (hYc _ hj0)).comp continuous_real_toNNReal).const_mul κ)).sub
      ((hDc j j.property).comp continuous_real_toNNReal)
  have hd (j : S) (r : ℝ) : HasDerivAt (d j) (d' j r) r := by
    convert! ((intervalIntegral.integral_hasDerivAt_right ((hv j).intervalIntegrable _ _)
      (hv j).aestronglyMeasurable.stronglyMeasurableAtFilter (hv j).continuousAt).const_mul (β / 2)).const_add (a j) using 1
  have hdiff (j : S) (r : ℝ) (hr : 0 ≤ r) :
      d j r = realGaps (fun i => Y i r.toNNReal) j - realGaps (fun i => X i r.toNNReal) j := by
    have h := heq j j.property r.toNNReal
    simpa only [Real.coe_toNNReal r hr] using h.symm
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) (j : S) (hj : 0 < d j r) :
      d' j r ≤ (β / 2 * L) * ∑ k : S, max (d k r) 0 := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hj0 : (j : ℤ) ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hj1 : (j : ℤ) + 1 ∈ Finset.Icc l u := by have := j.property; simp only [S, Finset.mem_Ico] at this; simp only [Finset.mem_Icc]; omega
    have hex : finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j -
        κ * realGaps (fun i => X i r.toNNReal) j ≤ D r.toNNReal j :=
      hdom r.toNNReal hrT j j.property
    have hgap : realGaps (fun i => X i r.toNNReal) j ≤
        realGaps (fun i => Y i r.toNNReal) j := by
      rw [hdiff j r hr.1] at hj
      linarith
    have hdamp := mul_le_mul_of_nonneg_left hgap hκ
    have hdrift : finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j -
        κ * realGaps (fun i => Y i r.toNNReal) j - D r.toNNReal j ≤
        finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j -
          finiteGapDrift (Finset.Icc l u) (fun i => X i r.toNNReal) j := by
      linarith
    have hb := finiteGapDrift_one_sided_of_lipschitz ε L hε hLip (hXo r.toNNReal) (hYoI r.toNNReal)
      (hXε r.toNNReal hrT) j.property
      (by rw [hdiff j r hr.1] at hj; linarith)
    have hsum : (∑ k : S, max (d k r) 0) =
        ∑ k : Finset.Ico l u, max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hdiff k r hr.1]
    rw [hsum]
    change β / 2 * _ ≤ _
    calc
      _ ≤ β / 2 * (L * ∑ k : Finset.Ico l u,
          max (realGaps (fun i => Y i r.toNNReal) k - realGaps (fun i => X i r.toNNReal) k) 0) :=
        mul_le_mul_of_nonneg_left (hdrift.trans hb) (by positivity)
      _ = _ := by ring
  have hcmp := finite_comparison_of_one_sided_bound d d' hd (β / 2 * L) T
    (by positivity) T.coe_nonneg (fun j => by simpa [d, a] using hzero j j.property) hbound
  intro t ht j hj
  have h := hcmp t ⟨t.coe_nonneg, by exact_mod_cast ht⟩ ⟨j, hj⟩
  rw [hdiff ⟨j, hj⟩ t t.coe_nonneg] at h
  simpa only [Real.toNNReal_coe, sub_nonpos] using h


/-- Source finite-window comparison with no Lipschitz or compact-positive
premise left over: they follow from the actual finite positive paths. -/
theorem tsai_damped_finite_barrier_comparison {l u : ℤ}
    (β : ℝ) (hβ : 0 ≤ β) (κ : ℝ) (hκ : 0 ≤ κ)
    (X Y : ℤ → Time → ℝ) (D : Time → ℤ → ℝ)
    (hXc : ∀ i ∈ Finset.Icc l u, Continuous (X i))
    (hXo : ∀ t, StrictMonoOn (fun i => X i t) (Set.Icc l u))
    (hYc : ∀ i ∈ Finset.Icc l u, Continuous (Y i))
    (hYo : ∀ t, StrictMonoOn (fun i => Y i t) (Set.Icc l u))
    (hDc : ∀ j ∈ Finset.Ico l u, Continuous (fun t => D t j))
    (T : Time)
    (hdom : ∀ t ≤ T, ∀ j, j ∈ Finset.Ico l u →
      finiteGapDrift (Finset.Icc l u) (fun i => X i t) j -
        κ * realGaps (fun i => X i t) j ≤ D t j)
    (hzero : ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i 0) j ≤ realGaps (fun i => X i 0) j)
    (heq : ∀ j ∈ Finset.Ico l u, ∀ t : Time,
      realGaps (fun i => Y i t) j - realGaps (fun i => X i t) j =
        realGaps (fun i => Y i 0) j - realGaps (fun i => X i 0) j +
        β / 2 * ∫ r in (0 : ℝ)..(t : ℝ),
          finiteGapDrift (Finset.Icc l u) (fun i => Y i r.toNNReal) j -
            κ * realGaps (fun i => Y i r.toNNReal) j - D r.toNNReal j) :
    ∀ t ≤ T, ∀ j ∈ Finset.Ico l u,
      realGaps (fun i => Y i t) j ≤ realGaps (fun i => X i t) j := by
  have hi0 (i : Finset.Ico l u) : (i : ℤ) ∈ Finset.Icc l u := by
    have h := i.property
    simp only [Finset.mem_Ico] at h
    simp only [Finset.mem_Icc]
    omega
  have hi1 (i : Finset.Ico l u) : (i : ℤ)+1 ∈ Finset.Icc l u := by
    have h := i.property
    simp only [Finset.mem_Ico] at h
    simp only [Finset.mem_Icc]
    omega
  obtain ⟨ε, hε, hεX⟩ := exists_uniform_positive_lower_bound
    (fun i : Finset.Ico l u => fun t => realGaps (fun k => X k t) i)
    (fun i => (hXc (i+1) (hi1 i)).sub (hXc i (hi0 i)))
    (fun i t => sub_pos.mpr (hXo t (Finset.mem_Icc.mp (hi0 i))
      (Finset.mem_Icc.mp (hi1 i)) (by omega))) T
  let L := 2 * ((Finset.Icc l u).card : ℝ) / ε^2
  exact tsai_damped_finite_barrier_comparison_aux β hβ κ hκ X Y D hXc hXo hYc hYo hDc T hdom
    ε L hε (by dsimp [L]; positivity)
    (fun q r _ _ hq hr j hj => finiteGapDrift_lipschitz_gap_l1 q r ε hε hq hr hj)
    (fun t ht j hj => hεX ⟨j,hj⟩ t ht) hzero heq


end
end InfiniteDyson
