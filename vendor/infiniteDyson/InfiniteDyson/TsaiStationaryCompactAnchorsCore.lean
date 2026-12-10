module

public import InfiniteDyson.TsaiStationaryAverages

/-! A positive bounded observable has a positive almost-sure orbit-average
limit. No ergodicity assumption is used. -/
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
namespace InfiniteDyson
variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem nonnegativeOrbitAverage_le_bound (T : Ω → Ω) {g : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : ∀ x, g x ≤ c) (n : ℕ) (x : Ω) :
    nonnegativeOrbitAverage T g n x ≤ c := by
  by_cases hn : n = 0
  · simp [hn, nonnegativeOrbitAverage]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hc (T^[i] x))
  have he : nonnegativeOrbitAverage T (fun _ => c) n x = c := by
    unfold nonnegativeOrbitAverage birkhoffSum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, div_eq_mul_inv,
      mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), mul_one]
  exact (ENNReal.div_le_div_right hsum _).trans_eq he

omit [MeasurableSpace Ω] in
theorem nonnegativeOrbitAverage_const_mul (T : Ω → Ω) (g : Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (n : ℕ) (x : Ω) :
    nonnegativeOrbitAverage T (fun w => c*g w) n x = c*nonnegativeOrbitAverage T g n x := by
  simp only [nonnegativeOrbitAverage, birkhoffSum, ← Finset.mul_sum, mul_div_assoc]

/-- Strictly positive bounded stationary observables retain a strictly
positive limit on almost every ergodic component, without assuming ergodicity. -/
theorem exists_positive_nonnegativeOrbitAverage_limit
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hbound : ∀ x, g x ≤ 1) (hpos : ∀ᵐ x ∂μ, 0 < g x) :
    ∃ L : Ω → ℝ≥0∞, Measurable L ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => nonnegativeOrbitAverage T g n x) atTop (𝓝 (L x)) ∧
        0 < L x ∧ L x ≤ 1 := by
  have hgfin : (∫⁻ x, g x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ∞ by simp) (by simpa using lintegral_mono (μ := μ) hbound)
  obtain ⟨L,hLm,hLc,hLi⟩ := exists_nonnegativeOrbitAverage_limit hT hg hgfin
  let f : ℕ → Ω → ℝ≥0∞ := fun n x => ((n : ℝ≥0∞)*g x) ⊓ 1
  have hfm (n : ℕ) : Measurable (f n) := (measurable_const.mul hg).min measurable_const
  have hfb (n : ℕ) (x : Ω) : f n x ≤ 1 := inf_le_right
  have hff (n : ℕ) : (∫⁻ x, f n x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ∞ by simp) (by simpa using lintegral_mono (μ := μ) (hfb n))
  choose A hAm hAc hAi using fun n => exists_nonnegativeOrbitAverage_limit hT (hfm n) (hff n)
  have hconv : ∀ᵐ x ∂μ, ∀ n, Tendsto
      (fun k => nonnegativeOrbitAverage T (f n) k x) atTop (𝓝 (A n x)) := ae_all_iff.mpr hAc
  have hAb : ∀ᵐ x ∂μ, ∀ n, A n x ≤ 1 := by
    filter_upwards [hconv] with x hx
    intro n
    exact le_of_tendsto (hx n) (Eventually.of_forall fun k => nonnegativeOrbitAverage_le_bound T (hfb n) k x)
  have hfsup : ∀ᵐ x ∂μ, (⨆ n, f n x) = 1 := by
    filter_upwards [hpos] with x hx
    dsimp only [f]
    rw [← iSup_inf_eq, ← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hx.ne', top_inf_eq]
  have hfi : (⨆ n, ∫⁻ x, f n x ∂μ) = 1 := by
    rw [← lintegral_iSup hfm (fun n m hnm x => inf_le_inf_right _
      (mul_le_mul_left (Nat.cast_le.mpr hnm) _))]
    rw [lintegral_congr_ae hfsup]
    simp
  have hsupm : Measurable (fun x => ⨆ n, A n x) := Measurable.iSup hAm
  have hsupi : (1 : ℝ≥0∞) ≤ ∫⁻ x, ⨆ n, A n x ∂μ := by
    rw [← hfi]
    apply iSup_le
    intro n
    rw [← hAi n]
    exact lintegral_mono (fun x => le_iSup (fun n => A n x) n)
  have hsupfin : (∫⁻ x, ⨆ n, A n x ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ∞ by simp)
    simpa using lintegral_mono_ae (μ := μ) (hAb.mono fun x hx => iSup_le hx)
  have hsupeq : (fun x => ⨆ n, A n x) =ᵐ[μ] (fun _ => (1 : ℝ≥0∞)) := by
    apply ae_eq_of_ae_le_of_lintegral_le
      (hAb.mono fun x hx => iSup_le hx) hsupfin measurable_const.aemeasurable
    simpa using hsupi
  refine ⟨L,hLm,?_⟩
  filter_upwards [hLc,hconv,hAb,hsupeq] with x hx hc hb hs
  refine ⟨hx,?_,le_of_tendsto hx (Eventually.of_forall fun k => nonnegativeOrbitAverage_le_bound T hbound k x)⟩
  by_contra hn
  have hz : L x = 0 := le_antisymm (not_lt.mp hn) bot_le
  have hAz (n : ℕ) : A n x = 0 := by
    have hlim := ENNReal.Tendsto.const_mul hx (Or.inr (ENNReal.natCast_ne_top n))
    rw [hz, mul_zero] at hlim
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' (hc n) hlim
    intro k
    rw [← nonnegativeOrbitAverage_const_mul]
    unfold nonnegativeOrbitAverage birkhoffSum
    exact ENNReal.div_le_div_right (Finset.sum_le_sum (fun j _ => inf_le_left)) _
  simp only [hAz, iSup_const] at hs
  exact zero_ne_one hs

end InfiniteDyson
