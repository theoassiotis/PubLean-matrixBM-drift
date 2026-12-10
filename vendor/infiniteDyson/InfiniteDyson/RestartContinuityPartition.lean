module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Finite continuity partitions for a finite measure on a separable metric space. -/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Classical ENNReal Topology

namespace InfiniteDyson

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A finite family of disjoint continuity sets of small diameter, whose omitted
set has small mass. The omitted set is itself a continuity set. -/
structure RestartContinuityPartition (μ : Measure E) (δ : ℝ) where
  n : ℕ
  cell : Fin n → Set E
  measurable_cell : ∀ i, MeasurableSet (cell i)
  null_frontier_cell : ∀ i, μ (frontier (cell i)) = 0
  disjoint_cell : Pairwise (fun i j => Disjoint (cell i) (cell j))
  dist_le : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ δ
  remainder_lt : μ (⋃ i, cell i)ᶜ < ENNReal.ofReal δ
  null_frontier_remainder : μ (frontier (⋃ i, cell i)ᶜ) = 0

private theorem null_frontier_finset_union (μ : Measure E) {ι : Type*}
    (s : Finset ι) (A : ι → Set E) (hA : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋃ i ∈ s, A i)) = 0 := by
  apply measure_mono_null (s.frontier_biUnion_subset A)
  exact (measure_biUnion_null_iff s.countable_toSet).mpr hA

private theorem null_frontier_finite_union (μ : Measure E) {ι : Type*} [Fintype ι]
    (A : ι → Set E) (hA : ∀ i, μ (frontier (A i)) = 0) :
    μ (frontier (⋃ i, A i)) = 0 := by
  simpa using null_frontier_finset_union μ Finset.univ A (fun i _ => hA i)

private theorem null_frontier_disjointed (μ : Measure E) {ι : Type*}
    [LinearOrder ι] [LocallyFiniteOrderBot ι] (A : ι → Set E)
    (hA : ∀ i, μ (frontier (A i)) = 0) (i : ι) :
    μ (frontier (disjointed A i)) = 0 := by
  rw [disjointed_apply, Finset.sup_set_eq_biUnion, sdiff_eq]
  apply null_frontier_inter (hA i)
  rw [frontier_compl]
  exact null_frontier_finset_union μ _ A (fun j _ => hA j)

/-- Finite continuity partitions exist for every positive scale. No completeness
or compactness assumption is needed. -/
theorem exists_restartContinuityPartition [OpensMeasurableSpace E] [SeparableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (RestartContinuityPartition μ δ) := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
      have hu : (univ : Set E) = ∅ := by ext x; exact isEmptyElim x
      refine ⟨⟨0, Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_, ?_, ?_, ?_⟩⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · simpa only [iUnion_of_empty, compl_empty,
          hu, measure_empty] using ENNReal.ofReal_pos.mpr hδ
      · simp
  | inr hE =>
      obtain ⟨xs, hxs⟩ := exists_dense_seq E
      have hr (k : ℕ) : ∃ r ∈ Ioo (δ / 4) (δ / 2),
          μ (frontier (ball (xs k) r)) = 0 := by
        simpa only [thickening_singleton] using
          exists_null_frontier_thickening μ {xs k} (show δ / 4 < δ / 2 by linarith)
      choose r hr hnull using hr
      let B (k : ℕ) := ball (xs k) (r k)
      have hcover : ⋃ k, B k = univ := by
        have hu : ⋃ k, ball (xs k) (δ / 4) = univ := by
          convert! DenseRange.iUnion_uniformity_ball hxs
            (Metric.dist_mem_uniformity (show 0 < δ / 4 by positivity))
          exact (ball_eq_ball' _ _).symm
        apply eq_univ_of_univ_subset
        rw [← hu]
        exact iUnion_mono fun k => ball_subset_ball (hr k).1.le
      obtain ⟨N, hN⟩ := exists_measure_iInter_lt
        (μ := μ) (s := fun k => (B k)ᶜ)
        (fun k => measurableSet_ball.compl.nullMeasurableSet)
        (ENNReal.ofReal_pos.mpr hδ) ⟨0, measure_ne_top μ _⟩
        (by rw [← compl_iUnion, hcover, compl_univ])
      let C : Fin (N + 1) → Set E := fun i => B i
      let A := disjointed C
      have hCnull (i : Fin (N + 1)) : μ (frontier (C i)) = 0 := hnull i
      have hAnull (i : Fin (N + 1)) : μ (frontier (A i)) = 0 :=
        null_frontier_disjointed μ C hCnull i
      have hUnion : (⋃ i, A i)ᶜ = ⋂ k ≤ N, (B k)ᶜ := by
        rw [show (⋃ i, A i) = ⋃ i, C i from iUnion_disjointed]
        ext x
        simp only [mem_compl_iff, mem_iUnion, not_exists, mem_iInter, C]
        constructor
        · intro hx k hk
          exact hx ⟨k, Nat.lt_succ_of_le hk⟩
        · intro hx i
          exact hx i (Nat.le_of_lt_succ i.isLt)
      have hAm (i : Fin (N + 1)) : MeasurableSet (A i) := by
        rw [show A i = C i \ (Finset.Iio i).sup C from disjointed_apply C i,
          Finset.sup_set_eq_biUnion]
        exact measurableSet_ball.diff ((Finset.Iio i).measurableSet_biUnion
          (fun j _ => measurableSet_ball))
      refine ⟨⟨N + 1, A, hAm,
        hAnull, disjoint_disjointed C, ?_, hUnion ▸ hN, ?_⟩⟩
      · intro i x hx y hy
        have hx' := disjointed_subset C i hx
        have hy' := disjointed_subset C i hy
        have hd := dist_triangle x (xs i) y
        have hxb : dist x (xs i) < r i := mem_ball.mp hx'
        have hyb : dist (xs i) y < r i := by
          simpa only [dist_comm] using (mem_ball.mp hy' : dist y (xs i) < r i)
        have hi := (hr i).2
        linarith
      · rw [frontier_compl]
        exact null_frontier_finite_union μ A hAnull

namespace RestartContinuityPartition

variable {μ : Measure E} {δ : ℝ} (p : RestartContinuityPartition μ δ)

/-- Portmanteau convergence of each good-cell mass. -/
theorem tendsto_cell_mass [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {ι : Type*} {L : Filter ι} {P : ProbabilityMeasure E} {PN : ι → ProbabilityMeasure E}
    (hμ : (P : Measure E) = μ) (hP : Tendsto PN L (𝓝 P)) (i : Fin p.n) :
    Tendsto (fun k => (PN k : Measure E) (p.cell i)) L (𝓝 (μ (p.cell i))) := by
  subst μ
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP
    (p.null_frontier_cell i)

/-- Portmanteau also controls the mass left outside the good cells. -/
theorem tendsto_remainder_mass [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {ι : Type*} {L : Filter ι} {P : ProbabilityMeasure E} {PN : ι → ProbabilityMeasure E}
    (hμ : (P : Measure E) = μ) (hP : Tendsto PN L (𝓝 P)) :
    Tendsto (fun k => (PN k : Measure E) (⋃ i, p.cell i)ᶜ) L
      (𝓝 (μ (⋃ i, p.cell i)ᶜ)) := by
  subst μ
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP
    p.null_frontier_remainder

/-- The unmatched mass at matching fraction `1 - δ` is at most `2δ`. -/
theorem missing_mass_le [IsProbabilityMeasure μ] (hδ : δ ≤ 1) :
    1 - (1 - ENNReal.ofReal δ) * μ (⋃ i, p.cell i) ≤ 2 * ENNReal.ofReal δ := by
  have hδ0 : 0 ≤ δ :=
    (ENNReal.ofReal_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ μ (⋃ i, p.cell i)ᶜ).trans_lt p.remainder_lt)).le
  have hd : ENNReal.ofReal δ ≤ 1 := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hδ
  have hm : MeasurableSet (⋃ i, p.cell i) := MeasurableSet.iUnion p.measurable_cell
  have hu : μ (⋃ i, p.cell i) ≤ 1 := by
    simpa only [measure_univ] using measure_mono (μ := μ) (subset_univ (⋃ i, p.cell i))
  have hprod : (1 - ENNReal.ofReal δ) * μ (⋃ i, p.cell i) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul' tsub_le_self hu
      _ = 1 := one_mul 1
  have hsum := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hm)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_one] at hsum
  have hr := (ENNReal.toReal_lt_toReal (measure_ne_top μ _)
    ENNReal.ofReal_ne_top).mpr p.remainder_lt
  rw [ENNReal.toReal_ofReal hδ0] at hr
  have hur : (μ (⋃ i, p.cell i)).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hu
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le hprod ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hd ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ0,
    ENNReal.toReal_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hur hδ0]

/-- Every fixed fraction of all limiting cell masses is eventually present
simultaneously in the approximating law. Zero-mass cells need no exception. -/
theorem eventually_cell_mass_lower [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {ι : Type*} {L : Filter ι} {P : ProbabilityMeasure E} {PN : ι → ProbabilityMeasure E}
    (hμ : (P : Measure E) = μ) (hP : Tendsto PN L (𝓝 P))
    {a : ℝ≥0∞} (ha : a < 1) :
    ∀ᶠ k in L, ∀ i, a * μ (p.cell i) ≤ (PN k : Measure E) (p.cell i) := by
  subst μ
  apply Filter.eventually_all.mpr
  intro i
  by_cases hz : (P : Measure E) (p.cell i) = 0
  · exact Filter.Eventually.of_forall fun k => by simp [hz]
  · have hlt : a * (P : Measure E) (p.cell i) < (P : Measure E) (p.cell i) := by
      simpa only [one_mul] using ENNReal.mul_lt_mul_left hz (measure_ne_top _ _) ha
    exact ((p.tendsto_cell_mass rfl hP i).eventually (eventually_gt_nhds hlt)).mono
      fun _ h => h.le

end RestartContinuityPartition

/-- A diagonal extraction for changing finite continuity partitions and changing
matching fractions. This permits summably small matching errors at successive scales. -/
theorem exists_strictMono_restartContinuityPartition_mass_lower
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {P : ProbabilityMeasure E} {PN : ℕ → ProbabilityMeasure E}
    (hP : Tendsto PN atTop (𝓝 P)) {δ : ℕ → ℝ}
    (p : ∀ k, RestartContinuityPartition (P : Measure E) (δ k))
    (a : ℕ → ℝ≥0∞) (ha : ∀ k, a k < 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k i,
      a k * (P : Measure E) ((p k).cell i) ≤ (PN (φ k) : Measure E) ((p k).cell i) := by
  exact Filter.extraction_forall_of_eventually fun k =>
    (p k).eventually_cell_mass_lower rfl hP (ha k)

end InfiniteDyson
