module

public import InfiniteDyson.DenseSaddleResolvent





@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace InfiniteDyson

/-- Counting measure of the first `N` positive roots and their reflections. -/
noncomputable def densePairRoots (a : ℕ → ℝ) (N : ℕ) : Measure ℝ :=
  ∑ j ∈ Finset.range N, (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1)))

theorem densePairRoots_le_symmetricRootMeasure (a : ℕ → ℝ) (origin : Bool) (N : ℕ) :
    densePairRoots a N ≤ symmetricRootMeasure origin a := by
  apply Measure.le_iff.mpr
  intro A hA
  simp only [densePairRoots, symmetricRootMeasure, Measure.finsetSum_apply, Measure.add_apply,
    Measure.sum_apply _ hA]
  exact (ENNReal.sum_le_tsum (Finset.range N)).trans (le_add_of_nonneg_left bot_le)

/-- No root counted in a positive interval below `a_N` is lost by the
first `N` pair truncation. This also covers a boundary atom at `a_N`. -/
theorem densePairRoots_apply_eq_symmetric_of_positive_window
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {N : ℕ} (hN : 1 ≤ N) {A : Set ℝ} (hA : MeasurableSet A) (hinterval : A ⊆ Ioc 0 (a N)) :
    densePairRoots a N A = symmetricRootMeasure origin a A := by
  have hZero : 0 ∉ A := fun h => (lt_irrefl 0) (hinterval h).1
  have hTail {j : ℕ} (hj : j ∉ Finset.range N) :
      (Measure.dirac (a (j + 1)) + Measure.dirac (-a (j + 1))) A = 0 := by
    have hjN : N < j + 1 := Nat.lt_succ_of_le (by
      simpa only [Finset.mem_range, not_lt] using hj)
    have hjPos : 0 < a (j + 1) := ha.1 _ (Nat.succ_pos _)
    have hjLt : a N < a (j + 1) := ha.2.1 hN (Nat.succ_pos _) hjN
    have h₁ : a (j + 1) ∉ A := fun hx => (not_le_of_gt hjLt) (hinterval hx).2
    have h₂ : -a (j + 1) ∉ A := fun hx => (not_lt_of_ge (neg_nonpos.mpr hjPos.le)) (hinterval hx).1
    simp [Measure.add_apply, Measure.dirac_apply, h₁, h₂]
  simp only [densePairRoots, symmetricRootMeasure, Measure.finsetSum_apply, Measure.add_apply,
    Measure.sum_apply _ hA]
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
    simpa only [Measure.add_apply] using hTail hj)]
  cases origin <;> simp [Measure.dirac_apply, hZero]

/-- Positive lower counts in the source saddle range are literal counts
of the finite pair truncation. -/
theorem densePairRoots_apply_eq_source_of_saddle_window
    {a : ℕ → ℝ} (ha : PositiveRootSequence a) (origin : Bool)
    {N : ℕ} (hN : 1 ≤ N) {u r : ℝ} (hu : 0 < u) (huN : u ≤ a N / 4)
    (hr : r ≤ u / 4) :
    densePairRoots a N (Icc (u - r) (u + r)) =
      symmetricRootMeasure origin a (Icc (u - r) (u + r) ∩ Ioi 0) := by
  have hsub : Icc (u - r) (u + r) ⊆ Ioc 0 (a N) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heq : Icc (u - r) (u + r) ∩ Ioi 0 = Icc (u - r) (u + r) :=
    inter_eq_left.mpr (fun x hx => (hsub hx).1)
  rw [heq]
  exact densePairRoots_apply_eq_symmetric_of_positive_window ha origin hN measurableSet_Icc hsub

/-- The finite sum `σ_{N,k}` of (5.8)–(5.9), with the paired signs
present as two terms for every included root. -/
noncomputable def denseSaddleResolvent (a : ℕ → ℝ) (N : ℕ) (k u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (denseRadialResolvent k v (u - a (j + 1)) +
    denseRadialResolvent k v (u + a (j + 1)))

theorem lintegral_densePairRoots_radial (a : ℕ → ℝ) (N : ℕ) (k u v : ℝ) :
    (∫⁻ r in Ici 0, ENNReal.ofReal (denseRadialResolvent k v r)
      ∂(densePairRoots a N).map (fun x => |u - x|)) = ENNReal.ofReal (denseSaddleResolvent a N k u v) := by
  have hMeas : Measurable (fun t : ℝ => ENNReal.ofReal (denseRadialResolvent k v t)) := by
    unfold denseRadialResolvent
    fun_prop
  have hMap : Measurable (fun x : ℝ => |u - x|) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ici,
    lintegral_map (hMeas.indicator measurableSet_Ici) hMap]
  have he (x : ℝ) : (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (denseRadialResolvent k v t))
      |u - x| = ENNReal.ofReal (denseRadialResolvent k v (u - x)) := by
    rw [Set.indicator_of_mem (show |u - x| ∈ Ici 0 from abs_nonneg _)]
    simp only [denseRadialResolvent, sq_abs]
  simp_rw [he]
  unfold densePairRoots denseSaddleResolvent
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac, ← ENNReal.ofReal_add]
    · simp only [sub_neg_eq_add]
    · exact Real.rpow_nonneg (by positivity) _
    · exact Real.rpow_nonneg (by positivity) _
  · intro j _
    unfold denseRadialResolvent
    positivity



theorem exists_denseSaddleResolvent_bound
    {ξ : Configuration} {a : ℕ → ℝ} {origin : Bool} {q k C : ℝ}
    (hξ : ξ.mass = symmetricRootMeasure origin a)
    (hq : 1 < q) (hk : q < k) (hC : 0 < C)
    (hUpper : ∀ u r : ℝ, 0 ≤ u → 0 < r → (ξ.mass (Icc (u - r) (u + r))).toReal ≤
      C * (1 + r * (1 + u) ^ (q - 1) + r ^ q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N u v, 0 ≤ u → 0 < v →
      denseSaddleResolvent a N k u v ≤
        K * (v ^ (-k) + (1 + u) ^ (q - 1) * v ^ (1 - k) + v ^ (q - k)) := by
  obtain ⟨K, hK, hBound⟩ := exists_dense_radialResolvent_bound hq hk hC
  refine ⟨K, hK, fun N u v hu hv => ?_⟩
  let ν := (densePairRoots a N).map (fun x => |u - x|)
  let P := (1 + u) ^ (q - 1)
  have hP : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  have hCount (r : ℝ) (hr : 0 < r) : ν (Icc 0 r) ≤ ENNReal.ofReal (C * (1 + r * P + r ^ q)) := by
    have hset : (fun x : ℝ => |u - x|) ⁻¹' Icc (0 : ℝ) r = Icc (u - r) (u + r) := by
      ext x
      simp only [mem_preimage, mem_Icc, abs_nonneg, true_and, abs_le]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hMap : Measurable (fun x : ℝ => |u - x|) := by fun_prop
    dsimp only [ν]
    rw [Measure.map_apply hMap measurableSet_Icc, hset]
    have hFin : ξ.mass (Icc (u - r) (u + r)) ≠ ⊤ := by
      letI : IsLocallyFiniteMeasure ξ.mass := ξ.locallyFinite
      exact ne_of_lt isCompact_Icc.measure_lt_top
    calc
      _ ≤ ξ.mass (Icc (u - r) (u + r)) := by
        rw [hξ]
        exact densePairRoots_le_symmetricRootMeasure a origin N _
      _ = ENNReal.ofReal ((ξ.mass (Icc (u - r) (u + r))).toReal) := (ENNReal.ofReal_toReal hFin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hUpper u r hu hr)
  have h' := hBound ν P v hP hv hCount
  rw [lintegral_densePairRoots_radial] at h'
  have hNonneg : 0 ≤ K * (v ^ (-k) + P * v ^ (1 - k) + v ^ (q - k)) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hNonneg).mp h'

end InfiniteDyson
