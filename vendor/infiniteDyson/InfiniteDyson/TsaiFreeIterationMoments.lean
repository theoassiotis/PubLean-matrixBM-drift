module

public import InfiniteDyson.TsaiBesselGapMoments
public import InfiniteDyson.TsaiForcedGapComparison

/-! Compact upper averages for the free positive Bessel row (2.8a), used
in Tsai, arXiv:1405.6692v3, Lemma 5.3 around (5.9). The signed block bound
uses the zero-start Bessel comparison on the original drivers. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace InfiniteDyson

private theorem ae_freeGap_le_initial_add_besselPrefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration Time m}
    {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 0 ≤ β)
    {a : ℤ → ℝ} {Z Q : Particles Ω}
    (hZ : ∀ᵐ ω ∂P,
      (∀ i, Continuous (fun t => Z i t ω)) ∧ (∀ i t, 0 < Z i t ω) ∧
      ∀ i, TsaiForcedGapEquation β (a i) (fun t => B (i + 1) t ω - B i t ω)
        (fun t => Z i t ω) (fun _ _ => 0))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β (fun t => B (i + 1) t ω - B i t ω)
      (fun t => Q i t ω) ∧ ∀ t, 0 < t → 0 < Q i t ω) (T : Time) :
    ∀ᵐ ω ∂P, ∀ i t, t ≤ T → Z i t ω ≤ a i + besselPrefixSup (fun v => Q i v ω) 0 T := by
  have hB0 := ae_all_iff.mpr fun i => (hB.1 i).1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hZ, ae_all_iff.mpr hQ, hB0] with ω hZω hQω hb
  obtain ⟨hZc, hZp, hZe⟩ := hZω
  intro i t ht
  let G (v : Time) := B (i + 1) v ω - B i v ω
  let z (v : Time) := Z i v ω
  let q (v : Time) := Q i v ω
  have hG0 : G 0 = 0 := by simp only [G, hb, sub_self]
  have hz0 : z 0 = a i := by
    simpa only [G, z, hb, sub_self, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero]
      using hZe i 0
  have he (v : Time) (_ : v ∈ Icc 0 T) : z v = z 0 + (G v - G 0) +
      ∫ r in ((0 : Time) : ℝ)..(v : ℝ), (β / z r.toNNReal - 0) := by
    simp only [hz0, hG0, sub_zero, NNReal.coe_zero, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    exact (hZe i v).trans (by simp only [sub_zero]; rfl)
  have hq := (hQω i).1
  have hqe (v : Time) (_ : v ∈ Icc 0 T) : q v = (G v - G 0) +
      β * ∫ r in ((0 : Time) : ℝ)..(v : ℝ), (q r.toNNReal)⁻¹ := by
    simpa only [hG0, sub_zero, NNReal.coe_zero] using (hq.2.2.2 v).2.1
  have hComp := time_gap_bessel_comparison z q (fun _ => 0) G hβ
    (hZc i) hq.1 continuous_const (hZp i) (fun v _ => hq.2.1 v)
    (fun v hv => (hQω i).2 v hv.1) (fun _ _ => le_rfl)
    (fun v _ => by simpa only [NNReal.coe_zero] using (hq.2.2.2 v).1)
    he hqe 0 ⟨le_rfl, zero_le⟩ t ⟨zero_le, ht⟩
  have hSup : q t ≤ besselPrefixSup q 0 T :=
    le_csSup ((isCompact_Icc.image hq.1).bddAbove) ⟨t, ⟨zero_le, ht⟩, rfl⟩
  change z t ≤ a i + besselPrefixSup q 0 T
  linarith only [hComp, hSup, hz0]

/-- A free Bessel row with bounded initial signed averages has bounded
averages on every compact horizon. -/
theorem BrownianFamily.ae_uniform_freeGap_firstMoment
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 1 ≤ β)
    {a : ℤ → ℝ} {M : ℝ} (hA : ∀ m : ℤ, m ≠ 0 → gapAverage a 1 m ≤ M)
    {Z : Particles Ω}
    (hZ : ∀ᵐ ω ∂P,
      (∀ i, Continuous (fun t => Z i t ω)) ∧ (∀ i t, 0 < Z i t ω) ∧
      ∀ i, TsaiForcedGapEquation β (a i) (fun t => B (i + 1) t ω - B i t ω)
        (fun t => Z i t ω) (fun _ _ => 0)) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      gapAverage (fun i => Z i t ω) 1 m ≤ C := by
  classical
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  choose Q hQa hQ using fun i => exists_zero_bessel_gap hB β hβ i
  have hK (K : ℕ) : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ (K : Time), ∀ m : ℤ, m ≠ 0 →
      gapAverage (fun i => Z i t ω) 1 m ≤ C := by
    let T : Time := K
    have hAve := hB.ae_bounded_besselPrefix_average hβ0 Q hQa hQ T
    have hUpper := ae_freeGap_le_initial_add_besselPrefix hB hβ0 hZ hQ T
    filter_upwards [hAve, hUpper] with ω hAve hUpper
    obtain ⟨L, hL⟩ := hAve
    refine ⟨max (M + L) 0, le_max_right _ _, ?_⟩
    intro t ht j hj
    have hs := Finset.sum_le_sum (s := gapBlock j) (fun i _ => hUpper i t ht)
    rw [Finset.sum_add_distrib] at hs
    have hdiv := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (gapBlock j).card)
    rw [add_div] at hdiv
    calc
      gapAverage (fun i => Z i t ω) 1 j ≤ gapAverage a 1 j +
          (∑ i ∈ gapBlock j, besselPrefixSup (fun v => Q i v ω) 0 T) / (gapBlock j).card := by
        simpa only [gapAverage, Real.rpow_eq_pow, Real.rpow_one] using hdiv
      _ ≤ M + L := add_le_add (hA j hj) (hL j hj)
      _ ≤ max (M + L) 0 := le_max_left _ _
  filter_upwards [ae_all_iff.mpr hK] with ω hω
  intro T
  obtain ⟨K, hKT⟩ := exists_nat_ge (T : ℝ)
  obtain ⟨C, hC0, hC⟩ := hω K
  exact ⟨C, hC0, fun t ht => hC t (ht.trans (NNReal.coe_le_coe.mp (by exact_mod_cast hKT)))⟩

/-- The initial gap row in the stationary iteration is constant. -/
theorem BrownianFamily.ae_uniform_freeGap_firstMoment_const
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 1 ≤ β)
    (γ : ℝ) {Z : Particles Ω}
    (hZ : ∀ᵐ ω ∂P,
      (∀ i, Continuous (fun t => Z i t ω)) ∧ (∀ i t, 0 < Z i t ω) ∧
      ∀ i, TsaiForcedGapEquation β γ (fun t => B (i + 1) t ω - B i t ω)
        (fun t => Z i t ω) (fun _ _ => 0)) :
    ∀ᵐ ω ∂P, ∀ T : Time, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ m : ℤ, m ≠ 0 →
      gapAverage (fun i => Z i t ω) 1 m ≤ C := by
  apply hB.ae_uniform_freeGap_firstMoment hβ (a := fun _ => γ) (M := γ) _ hZ
  intro j hj
  have hJ : |(j : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hj)
  simp only [gapAverage, Real.rpow_eq_pow, Real.rpow_one, Finset.sum_const, nsmul_eq_mul, gapBlock_card]
  rw [mul_comm, mul_div_cancel_right₀ _ hJ]

/-- Each fixed-time free gap has finite expected positive mass, as needed
for stationary averages and decreasing convergence. -/
theorem BrownianFamily.lintegral_ofReal_freeGap_ne_top
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B) {β : ℝ} (hβ : 1 ≤ β)
    {a : ℤ → ℝ} {Z : Particles Ω}
    (hZ : ∀ᵐ ω ∂P,
      (∀ i, Continuous (fun t => Z i t ω)) ∧ (∀ i t, 0 < Z i t ω) ∧
      ∀ i, TsaiForcedGapEquation β (a i) (fun t => B (i + 1) t ω - B i t ω)
        (fun t => Z i t ω) (fun _ _ => 0)) (i : ℤ) (t : Time) :
    (∫⁻ ω, ENNReal.ofReal (Z i t ω) ∂P) ≠ ∞ := by
  classical
  choose Q hQa hQ using fun j => exists_zero_bessel_gap hB β hβ j
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hUpper := ae_freeGap_le_initial_add_besselPrefix hB hβ0 hZ hQ t
  let f (ω : Ω) := a i + Real.exp (compactPrefixAbs (fun s => Q i s ω) t)
  have hh := hB.integrable_exp_besselPrefix hβ0 i (Q i) (hQa i) (hQ i) t 1
  have hf : Integrable f P := (integrable_const _).add (by simpa only [one_mul] using hh)
  have hMono : ∀ᵐ ω ∂P, ENNReal.ofReal (Z i t ω) ≤ ENNReal.ofReal (f ω) := by
    filter_upwards [hUpper, hQ i] with ω hUpper hQω
    apply ENNReal.ofReal_le_ofReal
    apply (hUpper i t le_rfl).trans
    simp only [besselPrefixSup_zero_eq_compactPrefixAbs hQω.1.2.1, f]
    apply add_le_add_right
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  exact ne_of_lt ((lintegral_mono_ae hMono).trans_lt hf.lintegral_lt_top)

end InfiniteDyson

end
