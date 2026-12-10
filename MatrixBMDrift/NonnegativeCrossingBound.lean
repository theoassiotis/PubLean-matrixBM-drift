module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace MatrixBMDrift

/-- A nonnegative supermartingale reaches a positive level on a finite grid
with probability at most its initial expectation divided by that level. -/
theorem nonnegative_supermartingale_crossing_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ P) (hnonneg : ∀ i, 0 ≤ᵐ[P] Y i)
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    P {ω | ∃ i ≤ N, c ≤ Y i ω} ≤ ENNReal.ofReal ((∫ ω, Y 0 ω ∂P) / c) := by
  let A : Set Ω := {ω | ∃ i ≤ N, c ≤ Y i ω}
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn Y (Ici c) (0 : ℕ) N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ (N : WithTop ℕ) := by
    intro ω
    exact WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hi : Integrable (stoppedValue Y τ) P :=
    integrable_stoppedValue ℕ hτ hY.integrable hb
  have hstop0 : 0 ≤ᵐ[P] stoppedValue Y τ := by
    filter_upwards [ae_all_iff.mpr hnonneg] with ω hω
    exact hω ((τ ω).untopA)
  have hstop : (∫ ω, stoppedValue Y τ ω ∂P) ≤ ∫ ω, Y 0 ω ∂P := by
    have h := hY.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun ω => bot_le) hb
    simpa only [stoppedValue_neg, stoppedValue_const, Pi.neg_apply, integral_neg, neg_le_neg_iff] using h
  have hA : MeasurableSet A := by
    have he : A = ⋃ i : ℕ, ⋃ (_ : i ≤ N), {ω | c ≤ Y i ω} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const ((hY.stronglyAdapted i).measurable.mono (ℱ.le i) le_rfl)
  have hge : ∀ ω ∈ A, c ≤ stoppedValue Y τ ω := by
    intro ω hω
    obtain ⟨i, hiN, hci⟩ := hω
    exact stoppedValue_hittingBtwn_mem ⟨i, ⟨Nat.zero_le _, hiN⟩, hci⟩
  have hmul : c * P.real A ≤ ∫ ω, Y 0 ω ∂P :=
    (setIntegral_ge_of_const_le_real hA (measure_ne_top P A) hge hi.integrableOn).trans
      ((setIntegral_le_integral hi hstop0).trans hstop)
  have hreal : P.real A ≤ (∫ ω, Y 0 ω ∂P) / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hmul)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Set-integral monotonicity on the observed filtration is sufficient for
the finite-grid nonnegative crossing estimate. -/
theorem nonnegative_crossing_bound_of_setIntegral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (Y : ℕ → Ω → ℝ)
    (hYm : ∀ i, Measurable[ℱ i] (Y i)) (hYi : ∀ i, Integrable (Y i) P)
    (hY0 : ∀ i, 0 ≤ᵐ[P] Y i)
    (hmono : ∀ i j, i ≤ j → ∀ A : Set Ω, MeasurableSet[ℱ i] A →
      (∫ ω in A, Y j ω ∂P) ≤ ∫ ω in A, Y i ω ∂P)
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    P {ω | ∃ i ≤ N, c ≤ Y i ω} ≤ ENNReal.ofReal ((∫ ω, Y 0 ω ∂P) / c) := by
  have hm : StronglyAdapted ℱ Y := fun i => (hYm i).stronglyMeasurable
  exact nonnegative_supermartingale_crossing_bound
    (supermartingale_of_setIntegral_succ_le hm hYi (fun i => hmono i (i+1) (Nat.le_succ i))) hY0 hc N

/-- The same estimate along any nondecreasing deterministic observation grid.
The first grid time is the time whose expectation controls the crossing. -/
theorem deterministic_grid_crossing_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (Y : ι → Ω → ℝ)
    (t : ℕ → ι) (ht : Monotone t)
    (hYm : ∀ i, Measurable[ℱ (t i)] (Y (t i)))
    (hYi : ∀ i, Integrable (Y (t i)) P) (hY0 : ∀ i, 0 ≤ᵐ[P] Y (t i))
    (hmono : ∀ s u, s ≤ u → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, Y u ω ∂P) ≤ ∫ ω in A, Y s ω ∂P)
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    P {ω | ∃ i ≤ N, c ≤ Y (t i) ω} ≤ ENNReal.ofReal ((∫ ω, Y (t 0) ω ∂P) / c) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun i => ℱ (t i), fun _ _ h => ℱ.mono (ht h), fun i => ℱ.le (t i)⟩
  exact nonnegative_crossing_bound_of_setIntegral_le 𝒢 (fun i => Y (t i)) hYm hYi hY0
    (fun i j hij => hmono (t i) (t j) (ht hij)) hc N

/-- A literal finite ordered grid, with no assumptions on unobserved times
other than the stated set-integral supermartingale inequality. -/
theorem finite_deterministic_grid_crossing_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (Y : ι → Ω → ℝ)
    {N : ℕ} (t : Fin (N + 1) → ι) (ht : Monotone t)
    (hYm : ∀ i, Measurable[ℱ (t i)] (Y (t i)))
    (hYi : ∀ i, Integrable (Y (t i)) P) (hY0 : ∀ i, 0 ≤ᵐ[P] Y (t i))
    (hmono : ∀ s u, s ≤ u → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, Y u ω ∂P) ≤ ∫ ω in A, Y s ω ∂P)
    {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ i : Fin (N + 1), c ≤ Y (t i) ω} ≤
      ENNReal.ofReal ((∫ ω, Y (t 0) ω ∂P) / c) := by
  let e : ℕ → Fin (N + 1) := fun i => ⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have he : Monotone e := fun i j hij => min_le_min_right N hij
  have h := deterministic_grid_crossing_bound ℱ Y (fun i => t (e i)) (ht.comp he)
    (fun i => hYm (e i)) (fun i => hYi (e i)) (fun i => hY0 (e i)) hmono hc N
  have hA : {ω | ∃ i ≤ N, c ≤ Y (t (e i)) ω} =
      {ω | ∃ i : Fin (N + 1), c ≤ Y (t i) ω} := by
    ext ω
    constructor
    · rintro ⟨i, hi, hv⟩
      refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
      simpa only [e, min_eq_left hi] using hv
    · rintro ⟨i, hv⟩
      have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
      refine ⟨i.val, hi, ?_⟩
      simpa only [e, min_eq_left hi] using hv
  have he0 : e 0 = 0 := by apply Fin.ext; simp [e]
  simpa only [hA, he0] using h

/-- Countably many arbitrarily ordered observation times after a fixed baseline
obey the same crossing bound. Finite prefixes are sorted before optional sampling. -/
theorem countable_deterministic_crossing_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (Y : ι → Ω → ℝ)
    (s : ι) (q : ℕ → ι) (hq : ∀ i, s ≤ q i)
    (hYm : ∀ t, Measurable[ℱ t] (Y t)) (hYi : ∀ t, Integrable (Y t) P)
    (hY0 : ∀ t, 0 ≤ᵐ[P] Y t)
    (hmono : ∀ t u, t ≤ u → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      (∫ ω in A, Y u ω ∂P) ≤ ∫ ω in A, Y t ω ∂P)
    {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ i : ℕ, c ≤ Y (q i) ω} ≤ ENNReal.ofReal ((∫ ω, Y s ω ∂P) / c) := by
  classical
  let A : ℕ → Set Ω := fun n => {ω | ∃ i < n, c ≤ Y (q i) ω}
  have hm : Monotone A := by
    intro n m hnm ω hω
    obtain ⟨i, hi, hv⟩ := hω
    exact ⟨i, hi.trans_le hnm, hv⟩
  have hb (n : ℕ) : P (A n) ≤ ENNReal.ofReal ((∫ ω, Y s ω ∂P) / c) := by
    let J : Finset ι := insert s ((Finset.range n).image q)
    have hJ : J.Nonempty := ⟨s, Finset.mem_insert_self _ _⟩
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
    let t : Fin (N + 1) → ι := J.orderEmbOfFin hN
    have hlo : ∀ u ∈ J, s ≤ u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact le_rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact hq i
    have ht0 : t 0 = s := by
      change J.orderEmbOfFin hN ⟨0, Nat.zero_lt_succ N⟩ = s
      rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (hlo _ (Finset.min'_mem _ _))
    have hgrid := finite_deterministic_grid_crossing_bound ℱ Y t (J.orderEmbOfFin hN).monotone
      (fun i => hYm (t i)) (fun i => hYi (t i)) (fun i => hY0 (t i)) hmono hc
    rw [ht0] at hgrid
    apply (measure_mono ?_).trans hgrid
    intro ω hω
    obtain ⟨i, hi, hv⟩ := hω
    have hqi : q i ∈ J := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    obtain ⟨j, hj⟩ := (J.orderIsoOfFin hN).surjective ⟨q i, hqi⟩
    refine ⟨j, ?_⟩
    have htj : t j = q i := congrArg Subtype.val hj
    simpa only [htj] using hv
  have hA : {ω | ∃ i : ℕ, c ≤ Y (q i) ω} = ⋃ n, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨i, hv⟩ => ⟨i+1, i, Nat.lt_succ_self i, hv⟩,
      fun ⟨_, i, _, hv⟩ => ⟨i, hv⟩⟩
  rw [hA, hm.measure_iUnion]
  exact iSup_le hb

/-- Baseline-local version: no supermartingale or integrability assumptions
are needed before the specified starting time. -/
theorem countable_crossing_bound_after
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (Y : ι → Ω → ℝ)
    (s : ι) (q : ℕ → ι) (hq : ∀ i, s ≤ q i)
    (hYm : ∀ t, s ≤ t → Measurable[ℱ t] (Y t))
    (hYi : ∀ t, s ≤ t → Integrable (Y t) P) (hY0 : ∀ t, s ≤ t → 0 ≤ᵐ[P] Y t)
    (hmono : ∀ t u, s ≤ t → t ≤ u → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      (∫ ω in A, Y u ω ∂P) ≤ ∫ ω in A, Y t ω ∂P)
    {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ i : ℕ, c ≤ Y (q i) ω} ≤ ENNReal.ofReal ((∫ ω, Y s ω ∂P) / c) := by
  let 𝒢 : Filtration (Ici s) (inferInstance : MeasurableSpace Ω) :=
    ⟨fun t => ℱ t.val, fun _ _ h => ℱ.mono h, fun t => ℱ.le t.val⟩
  exact countable_deterministic_crossing_bound 𝒢 (fun t => Y t.val)
    ⟨s, le_rfl⟩ (fun i => ⟨q i, hq i⟩) hq
    (fun t => hYm t.val t.property) (fun t => hYi t.val t.property)
    (fun t => hY0 t.val t.property)
    (fun t u htu => hmono t.val u.val t.property htu) hc

end MatrixBMDrift
