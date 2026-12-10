module

public import InfiniteDyson.BesselBlockProbabilities
public import InfiniteDyson.UpperEnvelopeLowerDensity

/-! The free Bessel starting row in Tsai's iteration (2.8a).
Its normalized Brownian boundary increment vanishes on compact times. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace InfiniteDyson

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Time m} {B : Particles Ω}

/-- The common Brownian boundary terms are sublinear on all compact time
intervals, simultaneously for the two directions of the spatial lattice. -/
theorem BrownianFamily.ae_signed_boundary_sublinear (hB : BrownianFamily P F B) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j : ℤ, K ≤ j.natAbs → j ≠ 0 →
      ∀ t ≤ T, |B (max 0 j) t ω - B (min 0 j) t ω| ≤ ε * |(j : ℝ)| := by
  let V (k : ℕ) (_ : Unit) : Finset ℤ := {(k : ℤ), -(k : ℤ)}
  have hv (k : ℕ) (b : Unit) : (V k b).card ≤ k+1 := by
    cases k with
    | zero => simp [V]
    | succ k =>
      have h := Finset.card_insert_le (k.succ : ℤ) ({-(k.succ : ℤ)} : Finset ℤ)
      simp only [Finset.card_singleton] at h
      exact h.trans (by omega)
  have hs : Summable (fun kb : ℕ × Unit => Real.exp (-(kb.1 : ℝ))) := by
    have hGeom := summable_geometric_of_lt_one (Real.exp_nonneg (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
    have h : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := by
      refine hGeom.congr (fun n => ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have he := (Equiv.prodUnique ℕ Unit).summable_iff (f := fun n : ℕ => Real.exp (-(n : ℝ)))
    change Summable ((fun n : ℕ => Real.exp (-(n : ℝ))) ∘ (Equiv.prodUnique ℕ Unit))
    exact he.mpr h
  have hK (T : Time) (hT : 0 < T) := hB.ae_eventually_block_max_le hT V
    (fun k _ => k) hv hs
  have hAll (k : ℕ) := hK ((k : Time)+1) (by positivity)
  filter_upwards [ae_all_iff.mpr hAll, ae_all_iff.mpr (fun j : ℤ => (hB.1 j).1.cont)]
    with ω hcontrol hcont
  intro T ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge T
  let H : Time := (k : Time)+1
  have hTH : T ≤ H := hk.trans (le_add_of_nonneg_right zero_le)
  obtain ⟨N,hN⟩ := hcontrol k
  let A := 2 * Real.sqrt (H : ℝ)
  let C := compactPrefixAbs (fun t => B 0 t ω) H
  have hInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLim : Tendsto (fun n : ℕ => A * (Real.sqrt (n : ℝ))⁻¹ + C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero, add_zero] using (hInv.const_mul A).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hLim.eventually_le_const hε)
  refine ⟨max N K, fun j hj hj0 t ht => ?_⟩
  let n := j.natAbs
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hj0
  have hn : (n : ℝ) = |(j : ℝ)| := by
    simpa only [n, Int.cast_natCast, Int.cast_abs] using
      congrArg (fun j : ℤ => (j : ℝ)) (Int.natCast_natAbs j)
  have hV : j ∈ V n () := by
    simp only [V, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hB' := (le_compactPrefixAbs (hcont j) (ht.trans hTH)).trans
    (hN n ((le_max_left _ _).trans hj) () j hV)
  have hC := le_compactPrefixAbs (hcont 0) (ht.trans hTH)
  have hsum : |B (max 0 j) t ω - B (min 0 j) t ω| ≤ A*Real.sqrt (n : ℝ) + C := by
    by_cases hj' : 0 ≤ j
    · rw [max_eq_right hj', min_eq_left hj']
      exact (abs_sub _ _).trans (add_le_add hB' hC)
    · rw [max_eq_left (le_of_not_ge hj'), min_eq_right (le_of_not_ge hj'), abs_sub_comm]
      exact (abs_sub _ _).trans (add_le_add hB' hC)
  have hrate := hK n ((le_max_right _ _).trans hj)
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have heq : (A * Real.sqrt (n : ℝ) + C) / (n : ℝ) =
      A * (Real.sqrt (n : ℝ))⁻¹ + C * (n : ℝ)⁻¹ := by
    have hs : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
      apply (div_eq_iff hn0.ne').2
      conv_rhs => arg 2; rw [← Real.sq_sqrt hn0.le]
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
    rw [add_div, mul_div_assoc, hs, div_eq_mul_inv C]
  rw [← hn]
  apply (div_le_iff₀ hn0).mp
  exact (div_le_div_of_nonneg_right hsum hn0.le).trans (heq.symm ▸ hrate)

/-- The initial unforced gap iterate is bounded below in the source's
uniform density sense whenever every initial gap is at least `γ`. -/
theorem exists_free_tsaiGapIterate (hB : BrownianFamily P F B)
    (β : ℝ) (hβ : 1 ≤ β) (γ : ℝ) (hγ : 0 < γ) (a : ℤ → ℝ) (ha : ∀ i, γ ≤ a i) :
    ∃ Z : Particles Ω, (∀ i, StronglyAdapted F (Z i)) ∧
      ∀ᵐ ω ∂P, UniformGapLowerDensity γ (fun t i => Z i t ω) ∧
        ∀ i, Continuous (fun t => Z i t ω) ∧ (∀ t, 0 < Z i t ω) ∧
          ∀ t, Z i t ω = a i + (B (i+1) t ω - B i t ω) +
            β * ∫ r in (0 : ℝ)..(t : ℝ), (Z i r.toNNReal ω)⁻¹ := by
  classical
  have h (i : ℤ) := exists_positive_bessel_gap hB β hβ i (a i) (hγ.trans_le (ha i))
  choose Z hZa hZ using h
  refine ⟨Z,hZa,?_⟩
  filter_upwards [ae_all_iff.mpr hZ,hB.ae_signed_boundary_sublinear] with ω hZ hBsub
  refine ⟨?_,fun i => ⟨(hZ i).1,(hZ i).2.1,fun t => ((hZ i).2.2 t).2⟩⟩
  intro T ε hε
  obtain ⟨K,hK⟩ := hBsub T ε hε
  refine ⟨K,fun m hm hm0 t ht => ?_⟩
  have hcard : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
  have hlow (i : ℤ) : γ + (B (i+1) t ω - B i t ω) ≤ Z i t ω := by
    have hI : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), (Z i r.toNNReal ω)⁻¹ :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun r _ =>
        inv_nonneg.mpr ((hZ i).2.1 _).le
    linarith [ha i,((hZ i).2.2 t).2,mul_nonneg (zero_le_one.trans hβ) hI]
  have hsum := Finset.sum_le_sum (s := gapBlock m) (fun i _ => hlow i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, gapBlock_card] at hsum
  have hnoise : (∑ i ∈ gapBlock m, (B (i+1) t ω - B i t ω)) =
      B (max 0 m) t ω - B (min 0 m) t ω :=
    sum_realGaps_Ico (fun i => B i t ω) (min_le_max)
  rw [hnoise] at hsum
  have hb := (abs_le.mp (hK m hm hm0 t ht)).1
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, gapBlock_card]
  apply (le_div_iff₀ hcard).mpr
  linarith

end
end InfiniteDyson
