module

public import InfiniteDyson.TsaiBesselGapMoments
public import InfiniteDyson.TsaiDensityPropagationDrift

/-! Propagation of the initial gap moments in Tsai, arXiv:1405.6692v3,
Propositions 2.5–2.6. The upper bound is a deterministic consequence of
the checked backward Bessel comparison and its compact prefix moments. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace InfiniteDyson

private theorem add_rpow_le_two_rpow_mul {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have hmax : 0 ≤ max x y := hx.trans (le_max_left _ _)
  calc
    _ ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) (by
      linarith only [le_max_left x y, le_max_right x y]) hp
    _ = (2 : ℝ) ^ p * max x y ^ p := Real.mul_rpow (by norm_num) hmax
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private theorem rpow_le_factorial_mul_exp {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    {n : ℕ} (hn : p ≤ n) : x ^ p ≤ ((n.factorial : ℝ) + 1) * Real.exp x := by
  have hfact0 : 0 ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  by_cases hx1 : x ≤ 1
  · calc
      x ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow hx hx1 hp
      _ = 1 := Real.one_rpow _
      _ ≤ Real.exp x := Real.one_le_exp hx
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (a := (1 : ℝ)) hfact0) (Real.exp_pos x).le
  · have hpN := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hn
    rw [Real.rpow_natCast] at hpN
    have hpow := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).mp
      (Real.pow_div_factorial_le_exp x hx n)
    calc
      _ ≤ x ^ n := hpN
      _ ≤ (n.factorial : ℝ) * Real.exp x := by simpa only [mul_comm] using hpow
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos x).le

/-- A lower-density solution from regular data retains bounded signed
prefix `p`-moments on compact time intervals. No upper solution is needed. -/
theorem LowerDensityGapSolution.ae_uniform_gapMoment
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {β δ κ ρ p : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β δ x) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hp : 0 ≤ p) (hx : RegularGaps κ ρ p (realGaps x)) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ M : ℝ, ∀ t ≤ T, ∀ j : ℤ, j ≠ 0 →
      gapAverage (fun i => Y i t ω) p j ≤ M := by
  classical
  have hβ0 : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 1).trans hβ
  obtain ⟨_D, M, hM⟩ := hx.2
  obtain ⟨n, hn⟩ := exists_nat_ge p
  let C := (n.factorial : ℝ) + 1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let hBs := hB.deterministicShift (0 : Time)
  choose Q hQa hQ using fun i => exists_zero_bessel_gap hBs β hβ i
  have hK (K : ℕ) : ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ t ≤ (K : Time), ∀ j : ℤ, j ≠ 0 →
      gapAverage (fun i => Y i t ω) p j ≤ A := by
    let T : Time := K
    let Z (i : ℤ) (ω : Ω) := besselPrefixSup (fun t => Q i t ω) 0 T
    have hAve := hBs.ae_bounded_besselPrefix_exp_average hβ0 Q hQa hQ T
    have hDom := hY.ae_elapsed_bessel_bounds hβ0 0 T T zero_le (by simp) Q hQ
    filter_upwards [hAve, hDom, hY.2, ae_all_iff.mpr hQ] with ω hAve hDom hYω hQω
    obtain ⟨D, hD⟩ := hAve
    refine ⟨(2 : ℝ) ^ p * (M + C * D), ?_⟩
    intro t ht j hj
    have hZ (i : ℤ) : 0 ≤ Z i ω := by
      change 0 ≤ besselPrefixSup (fun t => Q i t ω) 0 T
      rw [besselPrefixSup_zero_eq_compactPrefixAbs (hQω i).1.2.1]
      exact compactPrefixAbs_nonneg (hQω i).1.1 _
    have hGap (i : ℤ) : Y i t ω ≤ realGaps x i + Z i ω := by
      have h := (hDom i).1 t ⟨zero_le, ht⟩
      rw [hYω.2.2.1 i] at h
      change Y i t ω - realGaps x i ≤ Z i ω at h
      linarith only [h]
    have hMoment (i : ℤ) : (Y i t ω) ^ p ≤
        (2 : ℝ) ^ p * ((realGaps x i) ^ p + C * Real.exp (Z i ω)) := by
      calc
        _ ≤ (realGaps x i + Z i ω) ^ p := Real.rpow_le_rpow (hYω.2.1 i t).le (hGap i) hp
        _ ≤ (2 : ℝ) ^ p * ((realGaps x i) ^ p + (Z i ω) ^ p) :=
          add_rpow_le_two_rpow_mul hp (hx.1 i).le (hZ i)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
          (rpow_le_factorial_mul_exp hp (hZ i) hn) _) (Real.rpow_nonneg (by norm_num) _)
    have hs := Finset.sum_le_sum (s := gapBlock j) (fun i _ => hMoment i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hDiv := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (gapBlock j).card)
    simp only [mul_div_assoc, add_div] at hDiv
    calc
      _ ≤ (2 : ℝ) ^ p * (gapAverage (realGaps x) p j +
          C * ((∑ i ∈ gapBlock j, Real.exp (Z i ω)) / (gapBlock j).card)) := hDiv
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (hM j hj).2 (mul_le_mul_of_nonneg_left (hD j hj) hC0)) (Real.rpow_nonneg (by norm_num) _)
  filter_upwards [ae_all_iff.mpr hK] with ω hω
  intro T
  obtain ⟨K, hKT⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨M', hM'⟩ := hω K
  exact ⟨M', fun t ht => hM' t (ht.trans (NNReal.coe_le_coe.mp (by exact_mod_cast hKT)))⟩

/-- Combine the independent density and moment bounds to get the regular
gap class for every compact horizon, as in Tsai Lemma 6.4. -/
theorem LowerDensityGapSolution.ae_regularGapPath_of_density_bound
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B Y : Particles Ω} {β δ κ ρ p : ℝ} {x : ℤ → ℝ}
    (hY : LowerDensityGapSolution P F B Y β δ x) (hB : BrownianFamily P F B)
    (hβ : 1 ≤ β) (hp : 0 ≤ p) (hx : RegularGaps κ ρ p (realGaps x))
    (hDensity : ∀ᵐ ω ∂P, ∀ T : Time, ∃ D : ℝ, ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      Real.rpow |(m : ℝ)| κ * |gapAverage (fun i => Y i t ω) 1 m - ρ| ≤ D) :
    ∀ᵐ ω ∂P, RegularGapPath κ ρ p (fun t => gapPrimitive (fun i => Y i t ω)) := by
  filter_upwards [hY.2, hDensity, hY.ae_uniform_gapMoment hB hβ hp hx] with ω hω hD hM
  refine ⟨?_, ?_, ?_⟩
  · simpa only [realGaps_gapPrimitive] using (fun t i => hω.2.1 i t)
  · simpa only [realGaps_gapPrimitive] using hω.1
  · intro T
    obtain ⟨D, hD'⟩ := hD T
    obtain ⟨M, hM'⟩ := hM T
    refine ⟨D, M, fun t ht m hm => ?_⟩
    simpa only [realGaps_gapPrimitive] using And.intro (hD' t ht m hm) (hM' t ht m hm)

end InfiniteDyson

end
