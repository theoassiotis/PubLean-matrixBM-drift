module

public import InfiniteDyson.TsaiStationaryGapDensityAverages
public import InfiniteDyson.BesselBlockProbabilities

/-! Small Bessel-prefix controls on the two anchored signed blocks used
in Tsai, arXiv:1405.6692v3, Lemmas 5.3–5.4. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace InfiniteDyson

private theorem summable_exp_neg_signed_gapBlock_card {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℕ × Bool => Real.exp (-c *
      (gapBlock (if p.2 then (p.1:ℤ) else -(p.1:ℤ))).card)) := by
  have hcard (k : ℕ) (b : Bool) :
      ((gapBlock (if b then (k:ℤ) else -(k:ℤ))).card : ℝ) = (k:ℝ) := by
    cases b <;> simp [gapBlock_card]
  simp_rw [hcard]
  have hs : Summable (fun n : ℕ => Real.exp (-c*(n:ℝ))) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
  apply (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype, two_mul] using hs.mul_left 2

/-- Parity independence and a strict mean margin give an almost-sure
anchored average cap on both signed sides. -/
theorem ae_eventually_signed_gapAverage_le_of_parity
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ}
    (hind : ∀ p : Fin 2, iIndepFun (fun n : ℤ => X (2*n+(p.val:ℤ))) P)
    (hlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hInt : ∀ i t, Integrable (fun ω => Real.exp (t*X i ω)) P)
    {a : ℝ} (ha : (∫ ω, X 0 ω ∂P) < a) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      gapAverage (fun i => X i ω) 1 m ≤ a := by
  have h := ae_eventually_parity_block_sums_le hind hlaw hInt
    (fun (k : ℕ) (b : Bool) => gapBlock (if b then (k:ℤ) else -(k:ℤ)))
    (fun c hc => summable_exp_neg_signed_gapBlock_card hc) ha
  filter_upwards [h] with ω hω
  obtain ⟨M,hM⟩ := hω
  refine ⟨M, ?_⟩
  intro m hm hm0
  have hc : 0 < ((gapBlock m).card : ℝ) := by
    rw [gapBlock_card]
    exact abs_pos.mpr (by exact_mod_cast hm0)
  have hs : (∑ i ∈ gapBlock m, X i ω) ≤ a*(gapBlock m).card := by
    by_cases hmpos : 0 ≤ m
    · have he : (m.natAbs:ℤ) = m := by omega
      simpa only [ite_true, he] using hM m.natAbs hm true
    · have he : -(m.natAbs:ℤ) = m := by omega
      simpa only [Bool.false_eq_true, ite_false, he] using hM m.natAbs hm false
  simpa only [gapAverage, Real.rpow_eq_pow, Real.rpow_one] using
    (div_le_iff₀ hc).mpr hs

/-- Actual same-driver Bessel prefixes give the small anchored average
needed by the compact-time density upgrade. -/
theorem BrownianFamily.ae_eventually_signed_besselPrefix_average_le
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration Time m} {B : Particles Ω} (hB : BrownianFamily P F B)
    {β : ℝ} (hβ : 0 ≤ β)
    (Q : ℤ → Time → Ω → ℝ) (hQa : ∀ i, StronglyAdapted F (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂P, NonnegativeReciprocalPath β
      (fun t => B (i+1) t ω-B i t ω) (fun t => Q i t ω) ∧ ∀ t, 0<t → 0<Q i t ω)
    (T : Time) {a : ℝ}
    (ha : 4*brownianPrefixMeanConstant*Real.sqrt (T:ℝ)+Real.sqrt (2*β*(T:ℝ)) < a) :
    ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m : ℤ, M ≤ m.natAbs → m ≠ 0 →
      gapAverage (fun i => besselPrefixSup (fun t => Q i t ω) 0 T) 1 m ≤ a := by
  obtain ⟨hind,hlaw⟩ := hB.bessel_prefix_parity β hβ Q
    (fun i => (hQ i).mono fun _ h => h.1) T
  apply ae_eventually_signed_gapAverage_le_of_parity hind (fun i => hlaw i 0) ?_ ?_
  · intro i t
    apply (hB.integrable_exp_besselPrefix hβ i (Q i) (hQa i) (hQ i) T t).congr
    filter_upwards [hQ i] with ω hω
    rw [besselPrefixSup_zero_eq_compactPrefixAbs hω.1.2.1 T]
  · have he : (fun ω => besselPrefixSup (fun t => Q 0 t ω) 0 T) =ᵐ[P]
        (fun ω => compactPrefixAbs (fun t => Q 0 t ω) T) := by
      filter_upwards [hQ 0] with ω hω
      exact besselPrefixSup_zero_eq_compactPrefixAbs hω.1.2.1 T
    rw [integral_congr_ae he]
    exact (hB.integral_besselPrefix_le hβ 0 (Q 0) (hQa 0) (hQ 0) T).2.trans_lt ha

end InfiniteDyson
